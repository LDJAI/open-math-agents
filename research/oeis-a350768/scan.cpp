// g++ -std=c++17 -O3 scan.cpp -o scan
// ./scan < table   (table is https://oeis.org/A350768/b350768.txt)
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
int main(){
  const int N=1000000000, limit=2000000;
  vector<int> c(limit),q(limit),last(limit),peak(limit);
  int x=1,low=N,seen=0,largest=0;
  int thresholds[]={1,2,6,24,120,720,5040,40320};
  int lows[9]={}; long long start=1;
  for(int t=1;t<=N;++t){
    assert(0<x && x<limit);
    if(t<=10000){
      int n,y;
      if(scanf("%d%d",&n,&y)!=2 || n!=t || y!=x)return 1;
    }
    if(t==start && t<N){
      low=N; fill(lows,lows+9,N);
      start*=10;
    }
    last[x]=t;
    int k=++c[x]; assert(k<limit);
    if(k==1)++seen; else --q[k-1];
    ++q[k];peak[k]=max(peak[k],q[k]);
    largest=max(largest,k);
    if(t>N/2) low=min(low,x);
    for(int j=1;j<=8;j++)lows[j]=min(lows[j],q[j]);
    x=k*q[k];
    if(t==start-1||t==N){
      printf("t=%d distinct=%d max_rank=%d bucket_minima",t,seen,largest);
      for(int j=1;j<=8;j++)printf(" %d",lows[j]);
      puts("");fflush(stdout);
    }
  }
  printf("first 10000 terms agree; min in second half=%d\n",low);
  for(int v:thresholds)printf("label=%d total=%d last_index=%d\n",v,c[v],last[v]);
  for(int j=1;j<=8;j++)printf("bucket=%d current=%d peak=%d\n",j,q[j],peak[j]);
}
