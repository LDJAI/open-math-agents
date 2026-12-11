// Independent sieve search for counterexamples to surjectivity of OEIS A258076.
// g++ -std=c++17 -O3 simulate.cpp -o simulate && ./simulate
#include <numeric>
#include <cassert>
#include <cstdio>
#include <algorithm>
using namespace std;
constexpr int n=3000000, M=4*n;
int sp[M], nextMult[M], oddNext[M], evenNext[M];
bool seen[M];

// Path compression over used terms of the same parity.
int findr(int *f, int k){
    assert(k<M);
    int t=k;
    while(f[t]){t=f[t]; assert(t<M);}
    while(k<t){int y=f[k]; f[k]=t; k=y;}
    return t;
}
// Look in each disjoint block for a composite change term whose
// factors can be supplied jointly by two earlier repeat terms.
// Only successes are evidence. A failed search would be inconclusive.
int term[n+1];
// Latest repeat position plus one for each divisor. A single record per
// divisor suffices to exhibit witnesses, without attempting an exhaustive count.
int latest[M];
void splits(int width){
    fill(latest,latest+M,0);
    int hits=0;
    int xw=0,yw=0,zw=0;
    int divs[4096];
    // width=0 selects [4t^2, 4(t+1)^2), growing with the square root.
    int blocks=0;
    for(int b=0,t=0; ;t++){
        int end=width ? b+width : 4*(t+1)*(t+1);
        if(end>n) break;
        ++blocks;
        for(int i=b+1;i<end;i+=2){
            int x=term[i];
            bool repeat=__builtin_ctz(i+1)%2;
            if(!repeat && (sp[x]==x || x<4 || !(x%2))) continue;
            int cnt=1;
            divs[0]=1;
            for(int r=x;r>1;){
                int p=sp[r], c=cnt, q=1;
                do {
                    r/=p; q*=p;
                    for(int t=0;t<c;t++){
                        assert(cnt<4096);
                        divs[cnt++]=divs[t]*q;
                    }
                }while(r%p==0);
            }
            if(repeat){
                for(int t=1;t<cnt;t++) latest[divs[t]]=i+1;
                continue;
            }
            bool found=false;
            for(int t=1;t<cnt;t++){
                int d=divs[t];
                int j=latest[d]-1, k=latest[x/d]-1;
                if(j<b || k<b || j==k || term[k]%x==0 || term[j]%x==0) continue;
                assert(1LL*term[j]*term[k]%x==0);
                found=true; ++hits;
                xw=i; yw=j; zw=k;
                break;
            }
            if(found) break;
        }
        b=end;
    }
    printf("Width %d, disjoint blocks with split witnesses %d/%d. Last: a[%d]=%d divides a[%d]=%d times a[%d]=%d.\n",
        width,hits,blocks,xw,term[xw],yw,term[yw],zw,term[zw]);
}
int main(){
    FILE *prefix=fopen("prefix.txt", "w");
    assert(prefix);
    for(int p=2;p<M;p++) if(!sp[p])
        for(int j=p;j<M;j+=p) if(!sp[j]) sp[j]=p;
    for(int j=1;j<M;j++) nextMult[j]=j;
    int prev=1, bad=0, lomax=0, h=0, changes=0;
    int certified=0, witness=0, first=0, second=0, gap=0, last=0;
    for(int i=0;i<=n;i++){
        // The popcount change from i-1 to i is 1-v2(i).
        bool share=i>=2 && __builtin_ctz(i)%2==1;
        int x=1;
        if(i>0 && !share){
            int o=findr(oddNext,1), e=prev%2?findr(evenNext,2):M;
            while(gcd(o,prev)>1) o=findr(oddNext,o+2);
            while(e<M && gcd(e,prev)>1) e=findr(evenNext,e+2);
            x=min(o,e);
        }else if(share){
            x=M;
            for(int r=prev;r>1;){
                int p=sp[r];
                int &y=nextMult[p];
                while(y<M && seen[y]) y+=p;
                x=min(x,y);
                do r/=p; while(r%p==0);
            }
        }
        assert(x<M-4 && !seen[x]);
        term[i]=x;
        if(i<20000) fprintf(prefix,"%d\n",x);
        seen[x]=true;
        (x%2?oddNext:evenNext)[x]=x+2;
        if(i>=6 && x%2!=i%2) ++bad;
        if(i>=7 && sp[prev]==prev && !share){
            ++changes;
            if(last) gap=max(gap,i-1-last);
            last=i-1;
            if(min(prev,x)-1>certified){
                certified=min(prev,x)-1;
                witness=i-1;
                first=prev; second=x;
            }
        }
        int lo=min(findr(oddNext,1),findr(evenNext,2));
        assert(certified<lo);
        lomax=max(lomax,i+2-lo); h=max(h,x);
        if(i==100 || i==1000 || i==10000 || i==100000 || i==1000000 || i==n)
            printf("index %d least missing %d greatest %d max lag %d parity deviations %d primes before coprime %d\n",i,lo,h,lomax,bad,changes);
        prev=x;
    }
    printf("Best prime pair at i=%d: %d then %d, implies coverage through %d. Largest completed witness gap %d.\n",witness,first,second,certified,gap);
    fclose(prefix);
    for(int w: {128, 500, 1000, 5000, 0}) splits(w);
}
