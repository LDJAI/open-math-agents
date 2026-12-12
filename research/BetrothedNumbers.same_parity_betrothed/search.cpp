// g++ -O3 -std=c++17 search.cpp -o search && ./search
#include <vector>
#include <iostream>
#include <cstdint>
#include <cmath>
#include <cassert>
using U=uint64_t;
using W=__uint128_t;
constexpr U R=1000000000, limit=R*R;
std::vector<uint16_t> factor(R/2+1);
U narrow(W x){assert(x<=UINT64_MAX);return U(x);}
// Sum of divisors of the square of odd x.
U sigsq(U x){
 W s=1;
 while(x>1){
  U p=factor[x/2]; if(!p)p=x;
  W z=1;
  do{z=(z*p+1)*p+1; x/=p;}while(x%p==0);
  s*=z;
 }
 return narrow(s);
}
bool square(U x){
 // Filter using residues, then correct any floating point roundoff.
 if((x&7)!=1)return false;
 U r=std::sqrt(double(x));
 while(W(r)*r>x)--r;
 while(W(r+1)*(r+1)<=x)++r;
 return r*r==x;
}
W slow(U x){
 W s=1;
 for(U p=2;p*p<=x;p+=(p==2?1:2)){
  W z=1;
  while(x%p==0){x/=p;z=z*p+1;}
  s*=z;
 }
 return x>1?s*(x+1):s;
}
int main(){
 for(U p=3;p*p<=R;p+=2)if(!factor[p/2])
  for(U j=p*p;j<=R;j+=2*p)if(!factor[j/2]) factor[j/2]=p;
 U total=0, kept=0,hits=0,high=0;
 for(U x=1;x<=R;x+=2){
  U s=sigsq(x);
  for(U m=x*x,d=s;m<=limit;m*=2,d=narrow(W(2)*d+s)){
   ++total;
   if(x<=201 && m<=1000000)assert(slow(m)==d);
   if(d<=2*m+1)continue;
   U n=d-m-1;
   if((n^m)&1)continue;
   if(!square(n>>__builtin_ctzll(n)))continue;
   ++kept;
   std::cout<<"candidate "<<m<<" "<<n<<" "<<d<<"\n";
   if(m>high)high=m;
   assert(slow(m)==d);
   if(slow(n)==d){++hits;std::cout<<"PAIR "<<m<<" "<<n<<"\n";}
  }
  if(x%100000000==99999999)std::cerr<<x<<"\n";
 }
 std::cout<<"limit "<<limit<<" enumerated "<<total<<" passed filters "<<kept
          <<" highest filtered m "<<high<<" pairs "<<hits<<"\n";
}
