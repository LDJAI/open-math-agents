// Exhaust all scales permitted by Scale.short_list, without any cutoff on the scale.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cassert>
using namespace std;
using U=uint64_t;
const int N=1000;
int sp[N*N+1];
vector<int> primes;
vector<int> divs(int n){
 vector<int> a{1};
 while(n>1){
  int p=sp[n],q=1,s=a.size();
  do{n/=p;q*=p;for(int j=0;j<s;++j)a.push_back(a[j]*q);}while(n%p==0);
 }
 return a;
}
U num(int g,int u){
 auto d=divs(g),e=divs(u);vector<int> b;b.reserve(d.size()*e.size());
 for(int x:d)for(int y:e)b.push_back(x*y);
 sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());
 U r=0;for(int x:b)r=r*x+1;
 return r;
}
int main(){
 for(int i=2;i<=N*N;i++)if(!sp[i]){
  if(i<=N)primes.push_back(i);
  for(int j=i;j<=N*N;j+=i)if(!sp[j])sp[j]=i;
 }
 long long pairs=0,count=0,hits=0;int largest=0;
 for(int v=3;v<=N;++v)for(int u=2;u<v;u++)if(gcd(u,v)==1){
  ++pairs;
  auto test=[&](int g){
   ++count;largest=max(largest,g*v);
   if(num(g,u)==num(g,v)){++hits;cout<<g<<" "<<u<<" "<<v<<"\n";}
  };
  for(int h:divs(v-u)){
   test(h);
   for(int p:primes){
    if(p>max(sp[u],sp[v]) || (h>1 && p>sp[h]))break;
    if((v-u)%(p*h))test(p*h);
   }
  }
 }
 cerr<<"v<="<<N<<" ratios "<<pairs<<" scales checked "<<count<<" max input "<<largest<<" hits "<<hits<<"\n";
}
