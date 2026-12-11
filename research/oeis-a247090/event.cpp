#include <iostream>
#include <vector>
#include <numeric>
#include <cassert>
#include <algorithm>
using namespace std;
// At candidate index k use h = b(k-1)-k, unchanged at unit steps.
// For seeds >= 6, k starts at 3, after the first increment.
int main(){
 const int N=5000000, M=N*3;
 vector<int> spf(M);
 for(int p=2;p<M;p++) if(!spf[p])
    for(int x=p;x<M;x+=p) if(!spf[x]) spf[x]=p;
 int maxK=0,maxExtra=-1,seed=0,composite=0,last=0,ls=0,steps=0,ms=0,mj=0,jseed=0;
 long long jumps=0;
 for(int s=6;s<=N;s++){
  int c0=composite,lastrow=0;
  int h=s-2+(s%2==0),k=3,m=0;
  while(h>2*k){
   assert(h<M);
   int next=(h+1)/2;
   for(int d=h;d>1;){
     int p=spf[d];
     next=min(next,k+(p-k%p)%p);
     do d/=p;while(d%p==0);
   }
   k=next;
   if(h<2*k)break;
   int g=gcd(k,h);
   assert(g>1);
   if(g>mj){mj=g;jseed=s;}
   if(spf[g]!=g){lastrow=k;composite++;if(k>last){last=k;ls=s;}}
   h+=g-1; ++k; ++m;
  }
  assert(h==2*k-1 && gcd(k,h)==1); // unit step into b(k)=3k
  if(m>steps){steps=m;ms=s;}
  if(s<=3000) cerr<<s<<" "<<k<<" "<<composite-c0<<" "<<lastrow<<"\n";
  maxK=max(maxK,k);jumps+=m;
  if(2*k-s>maxExtra){maxExtra=2*k-s;seed=s;}
 }
 cout<<"seeds 6.."<<N<<" max first index with b(k)=3k "<<maxK<<" max 2k-s "<<maxExtra<<" at seed "<<seed<<"\n";
 cout<<"nonunit steps from index 3 before alignment "<<jumps<<", largest "<<mj<<" at seed "<<jseed<<", max count "<<steps<<" at seed "<<ms<<"\n";
 cout<<"composite increments "<<composite<<", latest at index "<<last<<" in seed "<<ls<<"\n";
}
