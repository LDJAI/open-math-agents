// Independent reverse search, from the larger number n. GCC or Clang, -O3 -std=c++17.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cmath>
using U=uint64_t;
using W=__uint128_t;
constexpr U R=4000000000ULL, L=R*R, B=65536;
U countN=0, passed=0,hits=0;
std::vector<unsigned> primes;
U root(U z){
 U x=std::sqrt(double(z));
 while(W(x)*x>z)--x;
 while(W(x+1)*(x+1)<=z)++x;
 return x;
}
W direct(U z){
 W s=1;
 for(U p=2;p*p<=z;p+=(p==2?1:2)){
  W a=1;
  while(z%p==0){a=1+a*p;z/=p;}
  s*=a;
 }
 return z==1?s:s*(z+1);
}
void test(U n,W d,bool twice){
 ++countN;
 if(d<=W(n)+1||d>W(2)*n)return;
 U m=U(d-n-1);
 if((m^n)&1)return;
 U x=m;
 if(twice){
  if(m%18)return;
  x>>=__builtin_ctzll(x);
 }else if(!(n&1)&&m%3==0)return;
 if(x%4>1)return;
 U r=root(x);
 if(r*r!=x)return;
 ++passed;
 assert(direct(n)==d);
 if(direct(m)==d){++hits;std::cout<<"PAIR "<<m<<" "<<n<<std::endl;}
}
int main(){
 for(unsigned j=3;j*j<=R;j+=2){
  bool p=true;
  for(auto t:primes){if(t*t>j)break;if(j%t==0){p=false;break;}}
  if(p)primes.push_back(j);
 }
 std::vector<uint32_t> rem(B);
 std::vector<W> sig(B);
 for(U a=1;a<=R;a+=2*B){
  U len=std::min(B,(R-a)/2+1);
  for(U i=0;i<len;i++){rem[i]=a+2*i;sig[i]=1;}
  for(U p:primes){
   if(p*p>a+2*(len-1))break;
   U z=(a+p-1)/p*p;
   if(z%2==0)z+=p;
   for(U i=(z-a)/2;i<len;i+=p){
    W t=1;
    do{rem[i]/=p;t=t*p*p+p+1;}while(rem[i]%p==0);
    sig[i]*=t;
   }
  }
  for(U i=0;i<len;i++){
   U v=a+2*i,w=rem[i],n=v*v;
   W s=sig[i];
   if(w>1)s*=W(w)*w+w+1;
   if(v<=500)assert(direct(n)==s);
   test(n,s,false);
   if(v%3==0)continue;
   if(n<=L/2)test(n*2,3*s,true);
   W d=s;
   while(n<=L/4){n*=4;d=4*d+3*s;test(n,d,false);}
  }
  if(a%(2*B*2048)==1)std::cerr<<a<<std::endl;
 }
 std::cout<<"n <= "<<L<<" tested "<<countN<<" passed "<<passed<<" pairs "<<hits<<"\n";
}
