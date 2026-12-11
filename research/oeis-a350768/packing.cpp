#include <vector>
#include <cstdio>
#include <algorithm>
using namespace std;
int main(){
 const int N=100000000;
 vector<int> c(N+2),q(2000000);
 vector<vector<int>> next(9,vector<int>(2000000));
 int x=1,prev=0,lim=10,h=0;
 for(int t=1;t<=N;t++){
   int k=++c[x]; if(k>1)--q[k-1]; ++q[k];h=max(h,k);
   if(prev<=8)next[prev][k]++;
   prev=k; x=k*q[k];
   if(t==lim){
     printf("%d max packing ratios:",t);
     for(int i=1;i<=8;i++){
       double best=0;int a=0;
       for(int m=1;m<=h;m++){a+=next[i][m];best=max(best,(double)a/m);}
       printf(" %.2f",best);
     }
     puts("");lim*=10;
   }
 }
}
