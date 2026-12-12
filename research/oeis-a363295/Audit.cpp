// LDJAI, A363295. Finite external computation, not a Lean certificate.
// Compile with g++ -O3 -std=c++17 Audit.cpp -o audit (leave assertions on).
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = long long;
using Big = __int128_t;
using Runs = vector<pair<I,I>>;
constexpr int limit = 545000000;
vector<int> blocks;
I count6, count7, gaps, unresolved, small, large, maxQ;
int a[10];

// Include powers of two as well as all odd prime powers.
void sieve() {
    vector<bool> marked(limit/2+1);
    for (I p=3;p*p<=limit;p+=2)
        if (!marked[p/2])
            for (I k=p*p;k<=limit;k+=2*p) marked[k/2]=true;
    for (int p=3;p<=limit;p+=2)
        if (!marked[p/2]) blocks.push_back(p);
    vector<int> more;
    for (I x=2;x<=limit;x*=2) more.push_back(x);
    for (I p:blocks) {
        if (p*p>limit) break;
        for (I x=p*p;x<=limit;x*=p) more.push_back(x);
    }
    blocks.insert(blocks.end(),more.begin(),more.end());
    sort(blocks.begin(),blocks.end());
    assert(adjacent_find(blocks.begin(),blocks.end())==blocks.end());
}

// Merge reachable sums with their translate by v, retaining closed integer intervals.
void extend(Runs &s,I v) {
    static thread_local Runs t;
    t.clear();
    size_t j=0;
    auto emit = [&](I lo,I hi) {
        if (!t.empty() && lo<=t.back().second+1)
            t.back().second=max(t.back().second,hi);
        else t.emplace_back(lo,hi);
    };
    for (auto [l,h]:s) {
        while(j<s.size() && s[j].first+v<l) {
            emit(s[j].first+v,s[j].second+v);
            ++j;
        }
        emit(l,h);
    }
    while(j<s.size()) {
        emit(s[j].first+v,s[j].second+v);
        ++j;
    }
    s.swap(t);
}

// Is there x=q*(D+z) in U, z reachable without the largest divisor M?
// The reachable set below M is exactly the proper-divisor subset sums.
bool represent(I M,I D,I q,const Runs &s) {
    for (auto [l,h]:s) {
        if (l>=M) break;
        assert(h<=M-D);
        for (auto [b,e]:s) {
            I t=max(D+l,b/q+(b%q!=0));
            if (t>D+h) break;
            if (t<=e/q) return true;
        }
    }
    return false;
}

void check(I m,I S,int r) {
    ++count6;
    I D=2*m-S;
    assert(D>0);
    I bot=max(r ? I(a[r-1])+1 : 2LL, S/D+1);
    // p<q implies 2m*p^2 < S*(p+1)^2. This implies p <= 2 floor(S/D)+2.
    I top=2*(S/D)+2;
    assert(top<=limit);
    if (bot>top) return;
    vector<I> ds={1};
    for (int i=0;i<r;i++) {
        int n=ds.size();
        for (int j=0;j<n;j++) ds.push_back(ds[j]*a[i]);
    }
    sort(ds.begin(),ds.end());
    assert(ds.back()==m && accumulate(ds.begin(),ds.end(),I(0))==S);
    Runs base={{0,0}};
    for (auto x:ds) extend(base,x);
    // Deliberately use a different item order from the first implementation.
    if (ds.size()>=4) swap(ds[2],ds[3]);
    Runs w;
    assert(Big(S)*(top+1)<(Big(1)<<63)-1 && Big(2)*m*top<(Big(1)<<63)-1);
    int first=lower_bound(blocks.begin(),blocks.end(),bot)-blocks.begin();
    int last=upper_bound(blocks.begin()+first,blocks.end(),top)-blocks.begin();
    #pragma omp parallel for if(last-first>3000) schedule(static) private(w) reduction(+:count7,small,large,gaps,unresolved) reduction(max:maxQ)
    for (int j0=first;j0<last;j0++) {
        I p=blocks[j0];
        if (Big(S)*(p+1)*(p+1)<=Big(2)*m*p*p) continue;
        if (gcd(m,p)!=1 || m*p%20==10) continue;
        I M=m*p,T=S*(p+1),d=2*M-T;
        assert(d>0);
        I Q=(T-1)/d;
        if (Q<=p) continue;
        ++count7;
        if(p<=8000000) ++small; else ++large;
        maxQ=max(maxQ,Q);
        w=base;
        for (auto x:ds) extend(w,x*p);
        assert(w.front().first==0 && w.back().second==T);
        // Outside gaps, z=0 works. No primality or prime-power test on q.
        for (size_t j=1;j<w.size();j++) {
            I lo=max(p+1,w[j-1].second/d+1);
            I hi=min(Q,(w[j].first-1)/d);
            if (lo>hi) continue;
            gaps+=hi-lo+1;
            for (I q=lo;q<=hi;q++) {
                if (M%20*(q%20)%20==10 || gcd(M,q)!=1) continue;
                if (represent(M,d,q,w)) continue;
                if (unresolved++<10) cerr<<"unresolved "<<m<<" "<<p<<" "<<q<<endl;
            }
        }
    }
}

// Stop once even k repetitions of the current block would not give abundance.
void visit(I m,I S,int k,int r,size_t start) {
    if (k==2) {check(m,S,r);return;}
    for(size_t j=start;j<blocks.size();j++) {
        I p=blocks[j];
        Big x=S,y=2*m;
        for (int i=0;i<k;i++) {
            assert(max(x,y)<(Big(1)<<126)/(p+1));
            x*=p+1; y*=p;
        }
        if (x<=y) return;
        assert(2*Big(m)*p < (Big(1)<<62) && Big(S)*(p+1)<(Big(1)<<62));
        if (S*(p+1)>=2*m*p || m*p%20==10 || gcd(m,p)!=1) continue;
        a[r]=p;
        visit(m*p,S*(p+1),k-1,r+1,j+1);
    }
    assert(false);
}

int main() {
    sieve();
    cout<<"rank,prefixes,penultimate,small,large,gap_pairs,unresolved,max_q"<<endl;
    for (int k=2;k<=8;k++) {
        count6=count7=small=large=gaps=unresolved=maxQ=0;
        visit(1,1,k,0,0);
        cout<<k<<","<<count6<<","<<count7<<","<<small<<","<<large<<","<<gaps<<","<<unresolved<<","<<maxQ<<endl;
    }
}
