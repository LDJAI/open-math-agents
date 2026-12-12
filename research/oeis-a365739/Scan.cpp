// Exact totient-chain comparison. Compile with g++ -O3 -std=c++17 Scan.cpp -o scan
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <unordered_map>
using namespace std;
using U=uint32_t; using W=uint64_t;
struct Tails {
  // Sorted multiset of least possible tails. Occupancy bitmaps index nonempty words.
  vector<vector<W>> levels;
  vector<unsigned char> mult;
  unordered_map<U,U> excess;
  U length=0;
  explicit Tails(U n):mult(n/2+1){
    for(U k=mult.size();;){k=(k+63)/64;levels.emplace_back(k,0); if(k==1)break;}
  }
  U successor(U x) const {
    U i=x+1;
    for(U d=0;d<levels.size();++d){
      if(i/64>=levels[d].size())return UINT32_MAX;
      W bits=levels[d][i/64] & (~W(0)<<(i%64));
      if(bits){
        U j=i/64*64+__builtin_ctzll(bits);
        while(d>0){--d;j=j*64+__builtin_ctzll(levels[d][j]);}
        return j;
      }
      i=i/64+1;
    }
    return UINT32_MAX;
  }
  void add(U v){
    // phi=1 maps to zero, all higher totients are even.
    U x=v/2,y=successor(x);
    if(y==UINT32_MAX)++length;
    else if(mult[y]==255 && excess.count(y)){
      if(--excess[y]==0)excess.erase(y);
    }else if(--mult[y]==0){
      for(auto &l:levels){
        l[y/64]&=~(W(1)<<(y%64));if(l[y/64])break;y/=64;
      }
    }
    if(mult[x]==255)++excess[x];
    else if(++mult[x]==1){
      for(auto &l:levels){
        W old=l[x/64];l[x/64]|=W(1)<<(x%64);if(old)break;x/=64;
      }
    }
  }
};
int main(int argc,char**argv){
  U N=argc>1?stoul(argv[1]):1000000000U;
  if(N>1000000000U||!N)return 2;
  vector<U> primes;
  for(U p=2;p*p<=N;p++){bool ok=true;for(U q:primes){if(q*q>p)break;if(p%q==0){ok=false;break;}}if(ok)primes.push_back(p);}
  Tails a(N),b(N); U last=0,next=1,lo=UINT32_MAX,where=0;
  constexpr U block=65536;
  vector<U> rest(block),phi(block);
  cout<<"N,A,B,gap,lastGapAtMostTwo,minGapFrom100000,firstMinimum"<<endl;
  for(U l=1;l<=N;l+=block){
    U h=min(l+block,N+1);
    iota(rest.begin(),rest.end(),l);copy(rest.begin(),rest.end(),phi.begin());
    for(U p:primes){
      if(p*p>=h)break;
      for(U j=(l+p-1)/p*p-l;j<h-l;j+=p){
        phi[j]-=phi[j]/p;do{rest[j]/=p;}while(rest[j]%p==0);
      }
    }
    for(U n=l;n<h;n++){
      U j=n-l,v=phi[j];if(rest[j]>1)v-=v/rest[j];
      a.add(v);if(n==1||v!=n-1)b.add(v);
      U gap=a.length-b.length;if(gap<=2)last=n;
      if(n>=100000 && gap<lo){lo=gap;where=n;}
      if(n==next||n==N||n%50000000==0){
        cout<<n<<','<<a.length<<','<<b.length<<','<<gap<<','<<last<<','<<(where?lo:0)<<','<<where<<endl;
        if(n==next)next*=10;
      }
    }
  }
}
