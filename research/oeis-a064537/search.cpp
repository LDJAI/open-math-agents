// A064537 scalar stopping search, independent of Lean. g++ -O3 -std=c++17
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <cassert>
using U = uint64_t;
using W = __uint128_t;
constexpr int depth=30;
U hist[201]{}, total=0, witness=0;
int longest=0;
void record(int t,U count,U n){
  hist[t]+=count; total+=count;
  if(t>longest || (t==longest && n<witness)) {longest=t; witness=n;}
}
// Node represents n + 3^j * k for 0 <= k < count.
// First j updates avoided zero. Current value is v + 5^j * k.
void visit(int j,U n,W v,U p3,W p5,U count){
  if(j==depth){
    W x=v;
    while(x%3){
      if(j>=200 || x>(~W(0)-3)/5) {std::cerr<<"unresolved "<<n<<"\n";std::exit(2);}
      x=5*(x/3)+(x%3==2?3:0); ++j;
    }
    record(j,1,n);return;
  }
  for(U r=0;r<3;r++){
    W x=v+r*p5; U a=n+r*p3;
    if(x%3==0) record(j,count/3,a);
    else visit(j+1,a,5*(x/3)+(x%3==2?3:0),3*p3,5*p5,count/3);
  }
}
int main(){
  U N=1;for(int i=0;i<depth;i++)N*=3;
  visit(0,0,0,1,1,N);
  assert(total==N);
  U left=N;
  for(int j=0;j<=longest;++j){
    if(j<depth)assert(hist[j]==left/3);
    left-=hist[j];
    std::cout<<j<<" "<<hist[j]<<" "<<left<<"\n";
  }
  assert(left==0);
  std::cout<<"total "<<total<<" max "<<longest<<" first "<<witness<<"\n";
}
