#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;
struct Pair{uint64_t h;int n;bool operator<(Pair b)const{return h<b.h;}};
int main(int argc,char**argv){
 int n=atoi(argv[1]);vector<uint64_t>a(n+1);
 for(int d=1;d<=n;d++)for(int i=d;i<=n;i+=d)a[i]=a[i]*d+1;
 vector<Pair> b(n);
 for(int i=1;i<=n;i++)b[i-1]={a[i],i};
 sort(b.begin(),b.end());long hits=0;
 for(int i=1;i<n;i++)if(b[i].h==b[i-1].h){if(hits++<1000)printf("%d %d\n",b[i-1].n,b[i].n);}
 fprintf(stderr,"n=%d hits=%ld\n",n,hits);
}
