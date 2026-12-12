// Greedy prime XOR walk, independent of the Lean development.
// Compile: c++ -std=c++20 -O3 -march=native escape.cpp -o escape
// Usage: ./escape [steps [prime|odd|wheel|3|5|7|11|13|17|19|23|29|31]]
// Non-prime modes deliberately replace the odd primes with other odd sets.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using U = uint32_t;
using Word = uint64_t;
static constexpr U hub = UINT32_MAX;

// In normalized coordinates, odd numbers p map to ((p XOR 2) >> 1).
// Edges u-v have raw label 2*(u XOR v); edges u-2 have raw
// label 2*u+1 and can therefore only be used once in either direction.
struct Walk {
    U cap=64, head=0, hnext=0, u=hub;
    string mode;
    vector<uint8_t> allowed, spent;
    vector<Word> freeBits;
    explicit Walk(string set): mode(set) {
        build();
        freeBits[0] &= ~Word(3); // forbid zero and the already used first label 2
    }
    static U odd(U v) { return 2*(v^1)+1; }
    U raw() const { return u==hub? 2 : odd(u); }
    void build() {
        allowed.resize(cap); spent.resize(cap); freeBits.resize(cap/64,~Word(0));
        if (mode=="prime") {
            vector<bool> prime(cap,true); prime[0]=false;
            for(U x=3;uint64_t(x)*x<2*cap;x+=2)
                if(prime[x/2]) for(U z=x*x/2;z<cap;z+=x) prime[z]=false;
            for(U v=0;v<cap;++v) allowed[v]=prime[v^1];
        } else {
            U modulus=(mode=="wheel" || mode=="odd")?0:stoul(mode);
            for(U v=0;v<cap;++v) {
                U x=odd(v);
                bool good=x>=3;
                if(mode=="wheel") for(U p:{3,5,7,11,13}) if(x!=p && x%p==0) good=false;
                if(modulus && x!=3 && x%modulus!=1) good=false;
                allowed[v]=good;
            }
        }
    }
    void grow() {
        if(cap >= (1u<<27)) throw runtime_error("capacity reached");
        cap*=2; build();
    }
    U step() {
        if(u==hub) {
            for(;;) {
                if(hnext==cap) grow();
                if(allowed[hnext] && !spent[hnext]) break;
                ++hnext;
            }
            spent[hnext]=1; u=hnext++;
            return 2*u+1;
        }
        while(!freeBits[head]) { ++head; if(head==cap/64) grow(); }
        U lim=spent[u]?UINT32_MAX:u;
        for(U w=head;;++w) {
            if((w<<6)>lim) break;
            if(w==cap/64) grow();
            Word todo=freeBits[w];
            while(todo) {
                U t=64*w+countr_zero(todo);
                if(t>lim) break;
                if(allowed[u^t]) {
                    freeBits[w]^=Word(1)<<(t%64);
                    u^=t; return 2*t;
                }
                todo&=todo-1;
            }
        }
        spent[u]=1;
        U ans=2*u+1; u=hub; return ans;
    }
};
// Literal formulation with trial division, independent of the sieve and
// compressed state. It verifies a prefix before the long prime run.
static bool trial_prime(U p) {
    if(p<2) return false;
    for(U d=2;uint64_t(d)*d<=p;++d) if(p%d==0) return false;
    return true;
}
static void check(U n) {
    Walk w("prime");
    vector<bool> used(3,false);
    U x=0;
    for(U i=1;i<=n;++i) {
        U y=1;
        while((y<used.size() && used[y]) || !trial_prime(x^y)) ++y;
        if(y>=used.size()) used.resize(y+1,false);
        used[y]=true;
        x^=y;
        U m=i==1 ? 2 : w.step();
        if(m!=y || w.raw()!=x) throw logic_error("literal comparison failed");
    }
    cout<<"literal prefix matched: "<<n<<" steps\n";
}
int main(int argc,char**argv) {
    U steps=argc>1?stoul(argv[1]):100000;
    string mode=argc>2?argv[2]:"prime";
    if(!steps || steps>100000000) throw invalid_argument("steps must be in 1..100000000");
    if(mode=="prime") check(min(steps,10000u));
    Walk s(mode);
    U count=1,last=1,gap=0,next=4,visit3=0,peak=0;
    cout<<"mode="<<mode<<" steps="<<steps<<"\n";
    cout<<"first crossing threshold, step, origin, destination, label, unspent positive even labels below threshold\n";
    for(U n=2;n<=steps;++n) {
        U prev=s.raw(),m=s.step(),p=s.raw();
        if((prev^m)!=p) throw logic_error("xor");
        if(p==2){ ++count;gap=max(gap,n-last);last=n;}
        if(p==3) ++visit3;
        peak=max(peak,p);
        if(p>=next) {
            U holes=0;
            for(U t=1;t<next/2;++t) holes+=(s.freeBits[t/64]>>(t%64))&1;
            cout<<next<<","<<n<<","<<prev<<","<<p<<","<<m<<","<<holes<<"\n";
            next=bit_ceil(p+1);
        }
        if(n==100000 || n==1000000 || n==10000000 || n==steps)
            cout<<"n="<<n<<" visits2="<<count<<" visits3="<<visit3<<" last2="<<last
                <<" maxCompletedGap="<<gap<<" peak="<<peak<<" current="<<p<<endl;
    }
}
