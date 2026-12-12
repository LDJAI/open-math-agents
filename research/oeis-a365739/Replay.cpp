// Separate numerical check with decreasing piles and a segmented factorization.
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U=uint32_t;
void place(vector<U>& a,U x) {
  // Pile tops are sorted. Use the rightmost equal top before starting the search.
  if(a.empty() || a.back()<=x) {a.push_back(x); return;}
  *upper_bound(a.begin(),a.end(),x)=x;
}
int main(int argc,char**argv){
 U n=argc>1?stoul(argv[1]):1000000000U;
 if(!n||n>1000000000U)return 2;
 vector<U> a,b;
 const U w=250000;
 vector<U> rem(w),v(w);vector<bool> mark(32000);
 vector<U> primes;
 for(U i=2;i*i<=n;++i)if(!mark[i]){
   primes.push_back(i);for(U j=i*i;j<mark.size();j+=i)mark[j]=true;
 }
 U last=0,step=1;
 for(U l=1;l<=n;l+=w){
   U r=min(n+1,l+w);
   iota(rem.begin(),rem.end(),l);fill(v.begin(),v.end(),1);
   for(U p:primes){
     for(U j=(p-l%p)%p;j<r-l;j+=p){
       rem[j]/=p;v[j]*=p-1;
       while(rem[j]%p==0){rem[j]/=p;v[j]*=p;}
     }
   }
   for(U k=l;k<r;k++){
     U f=v[k-l],t=rem[k-l];if(t>1)f*=t-1;
     place(a,f);if(k!=f+1)place(b,f);
     if(a.size()<=b.size()+2)last=k;
     if(k==step||k==n||k%100000000==0){
       cout<<k<<','<<a.size()<<','<<b.size()<<','<<a.size()-b.size()<<','<<last<<endl;
       if(k==step)step*=10;
     }
   }
 }
}
