#include <bits/stdc++.h>
using namespace std;
struct bit{vector<int>a;bit(int n):a(n+1){} int qry(int i){int m=0;for(;i;i&=i-1)m=max(m,a[i]);return m;} void upd(int i,int v){while(i<a.size()){a[i]=max(v,a[i]);i+=i&-i;}}};
int main(int argc,char**argv){
 int N=atoi(argv[1]); vector<int> phi(N+1);iota(phi.begin(),phi.end(),0);
 for(int n=2;n<=N;n++)if(phi[n]==n)for(int j=n;j<=N;j+=n)phi[j]-=phi[j]/n;
 bit a(N),b(N);int A=0,B=0,last=0,c=0,prime=0,first=0;double maxratio=0;int bad=0;
 for(int n=1;n<=N;n++){
 int x=phi[n];bool p=n>1&&x==n-1;
 int f=a.qry(x)+1,g=b.qry(x)+1;a.upd(x,f); A=max(A,f);
 if(!p){b.upd(x,g);B=max(B,g);
 if(f-g<=2){last=n;bad++;maxratio=max(maxratio,1.*x/n);if(n>31957&&g>=B&&c++<8)cout<<"bad opt "<<n<<" "<<x<<" "<<A<<" "<<B<<"\n";}}
 if(n==31979)cout<<"N="<<n<<" cap="<<x<<" A_cap="<<f<<" B_cap="<<g<<" A="<<A<<" B="<<B<<endl;
 if(A-B<=2)first=n;
 if(n==10000||n==31957||n==50000||n==100000||n%1000000==0){cout<<n<<" gap="<<A-B<<" A="<<A<<" B="<<B<<" lastgap2="<<first<<" bad="<<bad<<" last="<<last<<" maxratio="<<maxratio<<endl;bad=0;maxratio=0;}
 }
}
