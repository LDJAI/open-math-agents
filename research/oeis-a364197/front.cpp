#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
int main(){
 // Last 2^25 terms. Abort if a reference goes outside this interval.
 const int64_t W=1LL<<25;
 vector<uint16_t> a(W);
 int64_t high=0,first=0,jump=0,recd=0,next=10,ref=0,last=0, maxIndex=0;
 for(int64_t n=0;n<10000000000LL;n++){
    const int64_t x=a[n%W], p=abs(n-x*x);
    if(p>n || n-p>=W)throw runtime_error("out-of-range reference");
    if(n<x*x){ref++;last=n;}
    const int64_t y=1L+a[p%W];
    if(y>=65536)throw runtime_error("term overflow");
    a[(n+1)%W]=y;
    if(abs(y-x)>jump){jump=abs(y-x);maxIndex=n+1;}
    if(y>high){
      if(y!=high+1||p<first)throw runtime_error("record consistency");
      high=y;
      recd=max(recd,y-x);
      cout<<high<<" "<<n+1<<" "<<x<<" "<<p-first<<" "<<n+1-first<<"\n";
      first=n+1;
    }
    if(n+1==next){
       cerr<<next<<" "<<high<<" "<<jump<<" "<<maxIndex<<" "<<recd<<" "<<ref<<" "<<last<<"\n";
       jump=0;recd=0;next*=10;
    }
 }
}
