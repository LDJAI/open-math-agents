#include <algorithm>
#include <iostream>
#include <vector>
#include <fstream>
using namespace std;
int main(int argc,char** argv){
 ifstream ref; if(argc>1)ref.open(argv[1]);
 constexpr int N=2000000;
 vector<int> sums;for(int i=1;i<=8*N;i++)if(__builtin_popcount(i)<=4)sums.push_back(i);
 vector<int> pos(8*N+1);int x=1,mex=1,mx=0;
 for(int n=1;n<=N;n++){
  if(argc>1 && n<=16384){int i,v; if(!(ref>>i>>v)||i!=n||v!=x)return 3;}
  if(x<=0||pos[x])return 1;
  pos[x]=n;mx=max(mx,x);while(pos[mex])++mex;
  if(!(n&(n-1))||n==N)cout<<n<<" "<<mex<<" "<<mx<<" "<<x<<endl;
  if(n==N)break;
  auto it=upper_bound(sums.begin(),sums.end(),x+mex-1);
  while(it!=sums.end()&&pos[*it-x])++it;
  if(it==sums.end())return 2;
  x=*it-x;
 }
}
