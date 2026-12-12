#include <vector>
#include <unordered_map>
#include <iostream>
#include <algorithm>
using namespace std;
using V=vector<pair<int,int>>;
unordered_map<int,V> cache;
const V& factors(int a){
 auto r=cache.find(a); if(r!=cache.end())return r->second;
 auto &v=cache[a];
 for(int p=2;p<=a/p;p++){if(a%p==0){int e=0;do{a/=p;e++;}while(a%p==0);v.emplace_back(p,e);}}
 if(a>1)v.emplace_back(a,1);
 return v;
}
V step(const V& a){
 V b;
 for(auto [p,x]:a){
  if(x>1)b.emplace_back(p,x-1);
  for(auto z:factors(x))b.push_back(z);
 }
 sort(b.begin(),b.end());int k=0;
 for(auto [p,x]:b){if(k>0 && b[k-1].first==p)b[k-1].second+=x;else b[k++]={p,x};}
 b.resize(k);return b;
}
int main(){
 int n;
 while(cin>>n){
  V a(n);for(auto& [p,x]:a)cin>>p>>x;sort(a.begin(),a.end());
  V past[16];int M=0,jump=0,idx=0,period=0,t;
  for(t=0;t<=200000;t++){
   for(int h=1;h<=min(16,t);h++)if(a==past[(t-h)%16]){period=h;break;}
   if(period)break;
   past[t%16]=a;
   int m=0,p=0;
   for(auto [q,x]:a)if(x>m)m=x,p=q;
   if(m>M){if(t && m-M>jump)jump=m-M,idx=p;M=m;}
   a=step(a);
  }
  cout<<t<<" "<<period<<" "<<M<<" "<<jump<<" "<<idx<<endl;
 }
}
