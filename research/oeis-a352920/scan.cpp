#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
// For each tentative prefix, the maximal legal completion is used iff every completion is used.
int main(int argc,char**argv){
 int K=argc>1?atoi(argv[1]):23;
 vector<U> seen(1,1);
 auto has=[&](U a){return a/64<seen.size() && (seen[a/64]>>(a%64)&1);};
 U x=0,prev=0,mex=1,hi=1;
 for(U t=0;;t++){
  U y=(hi*2-1)&~x;
  if(has(y)){hi*=2;y=hi;}else{
   for(U b=hi;b;b>>=1)if((y&b)&&!has(y^b))y^=b;
  }
  if(x<100000 && t<3000){
   U v=mex;while((v&x)||has(v))v++;
   assert(v==y);
  }
  if(x&&!(x&(x+1))){
   int k=__builtin_ctzll(x+1);
   cout<<k<<" "<<t<<" "<<prev/(x+1)<<" "<<y/(x+1)<<" "<<hi/(x+1)<<endl;
   if(k>=K)return 0;
  }
  if(y/64>=seen.size())seen.resize(2*seen.size());
  assert(!has(y)&&!(x&y));
  seen[y/64]|=1ULL<<(y%64);
  while(has(mex))mex++;
  prev=x;x=y;
 }
}
