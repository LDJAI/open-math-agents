#include <vector>
#include <algorithm>
#include <cstdio>
using namespace std;
int main(){
 const int N=100000000;
 vector<int> c(N+2),q(2000000),waves(q.size()),hi(q.size()),lo(q.size()),crossed(q.size());
 vector<bool> prime(q.size(),true);
 prime[0]=prime[1]=false;
 for(int i=2;i*i<(int)prime.size();i++) if(prime[i])for(int m=i*i;m<(int)prime.size();m+=i)prime[m]=false;
 int x=1,h=0,H=0; int w[9]={};int lowest[9]={};
 for(int t=1;t<=N;t++){
  int k=++c[x]; if(k>1)--q[k-1]; ++q[k];
  int old=H; H=max(H,q[1]);h=max(h,k);
  if(H>old && prime[H] && waves[H]<=8)w[waves[H]]--;
  if(prime[k] && k>H && q[k]==1){
   if(waves[k]<=8)w[waves[k]]--;
   if(++waves[k]<=8) w[waves[k]]++;
  }
  if((t==1)||(t==10)||(t==100)||(t==1000)||(t==10000)||(t==100000)||(t==1000000)||(t==10000000)){
   fill(lowest,lowest+9,N);
  }
  for(int j=1;j<=8;j++)lowest[j]=min(lowest[j],w[j]);
  if(t==9999||t==99999||t==999999||t==9999999||t==N){
   printf("%d H=%d M=%d minima",t,H,h);for(int j=1;j<=8;j++)printf(" %d:%d",lowest[j],w[j]);printf("\n");
   for(int p=H+1;p<=h;p++)if(prime[p] && c[p]+(k*q[k]==p)!=waves[p])return 1;
  }
  x=k*q[k];
 }
}
