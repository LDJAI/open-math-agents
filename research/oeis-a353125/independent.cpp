// Independent exact integer replay. Divide each novel term by trial division.
// Compile with g++ -O3 -std=c++17. Read the OEIS b-file on stdin.
#include <iostream>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;
using U=unsigned __int128;
using L=uint64_t;
struct Hash {
 size_t operator()(U x)const{return (L)x^((L)(x>>64)*0x9e3779b97f4a7c15ULL);}
};
int main(){
 const int N=40000000;
 vector<int> small(10000000);
 unordered_map<U,int,Hash> high;
 vector<int> primes;
 for(int i=2;i<100000;i++){
  bool p=true;for(int j:primes){if(j*j>i)break;if(i%j==0){p=false;break;}}
  if(p)primes.push_back(i);
 }
 auto get=[&](U x)->int&{return x<small.size()?small[(L)x]:high[x];};
 long long idx,y; U x=2,mx=0;
 vector<int> first(128),second(128);
 int missing=4; int i=0;
 for(i=1;i<=N;++i){
  if(i<=10000){cin>>idx>>y;assert(i==idx&&x==(U)y);}
  if(i==N)assert((x&(x-1))!=0);
  int k=++get(x);mx=max(mx,x);
  while(get(missing))++missing;
  if(!(x&(x-1)) && k<=2){
   int j=0; for(U t=x;t>1;t>>=1)++j;
   (k==1?first:second)[j]=i;
   cout<<"power "<<j<<" visit "<<k<<" step "<<i<<endl;
  }
  if(k==1){
   U t=x;int s=0;
   for(int p:primes){if((U)p*p>t)break;while(t%p==0){t/=p;s+=p;}}
   assert(t<(U)99991*99991 && t<1000000000);
   x=s+(t==1?0:t);
  }else{assert(x<=U(-1)/k);x*=k;}
  if((i&(i-1))==0 || i==N)cout<<"prefix "<<i<<" first_missing_ge4 "<<missing<<" high "<<high.size()<<endl;
 }
 for(int j=1;j<128;j++)if(first[j])cout<<"summary "<<j<<" "<<first[j]<<" "<<second[j]<<" "<<get(U(1)<<j)<<endl;
 for(int j:{6,9,15,25,35,49,77,121,143,169})cout<<"exception "<<j<<" "<<get(j)<<endl;
}
