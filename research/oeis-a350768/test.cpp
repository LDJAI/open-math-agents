#include <vector>
#include <cstdio>
#include <algorithm>
#include <cassert>
using namespace std;
int main(){
 const int N=100000000;
 vector<int> c(N+2),q(2000000),last(q.size()),fact(13),count(13);
 vector<int> given={1,1,2,1,3,2,2,6,2,4,3,2,5,3,6,2,6,9,3,4,2,7,3,5,4,9,4,4,10,2,8,3,6,4,12,4,7,6,5,6,12,6,14,3,21,4,16,5,4,9,6,16,6,18,5,5,6,10,8,10,9,4,20,4,11,5,14,10,8,6,22,5,16,9,5,9,6,12,12,8,12};
 int x=1,prev=0,lim=10;
 for(int t=1;t<=N;t++){
   if(t<=int(given.size()))assert(given[t-1]==x);
   int k=++c[x]; if(k>1)--q[k-1]; ++q[k];
   if(k==prev){last[k]=t;if(k<=12)count[k]++;}
   prev=k; x=k*q[k];
   if(t==lim){
     printf("%d same-rank pairs counts:",t);
     for(int i=1;i<=12;i++)printf(" %d",count[i]);
     int j=1;while(last[j]>t/2)j++;
     printf(" first rank lacking late pair: %d\n",j);
     lim*=10;
   }
 }
}
