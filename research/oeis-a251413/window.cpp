#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int n=argc>1?atoi(argv[1]):1000000,B=16*n+300;
 vector<int> sp(B),cur(B,1),first(B);vector<bool> used(B);
 for(int i=3;i<B;i+=2)if(!sp[i]){sp[i]=i;if(1LL*i*i<B) for(int j=i*i;j<B;j+=2*i)if(!sp[j])sp[j]=i;}
 vector<int>a{0,1,3,5};used[1]=used[3]=used[5]=1;first[3]=2;first[5]=3;
 unordered_map<int,vector<int>> op;
 long long nodes=0;
 int maxlen=0, maxback=0; int worst=0,fail=0;
 auto window=[&](int q,int p,int i,int& c)->bool{
   for(auto it=op[q].rbegin();it!=op[q].rend();++it){
     long long b=q;int start=*it;
     vector<int> fac{q};
     for(int j=start;j<=i&&a[j]>=p;++j){
       ++c;int y=a[j-1];
       bool use=true;
       for(int u:fac)if(gcd(u,y)!=1){use=false;break;}
       if(use){fac.push_back(y);b*=sp[y];}
       if(b>=p){maxlen=max(maxlen,j-start+1);maxback=max(maxback,i-start);return true;}
     }
   }
   return false;
 };
 int last=5,high=5,events=0;double ratio=100;map<int,int>count;
 for(int i=4;i<=n;i++){
  int x=a[i-2],y=a[i-1],m=B;
  while(x>1){
   int p=sp[x];op[p].push_back(i);while(x%p==0)x/=p;
   int &r=cur[p];while(1LL*r*p<B&&used[p*r])r+=2;
   for(int k=r;1LL*k*p<m;k+=2)if(!used[p*k]&&gcd(k,y)==1){m=p*k;break;}
  }
  if(m>=B){cerr<<"increase bound "<<i<<endl;return 1;}
  a.push_back(m);high=max(high,m);
  for(int t=m;t>1;){
   int p=sp[t];while(t%p==0)t/=p;
   if(!first[p]){
    first[p]=i;int q=m/p;
    int c=0;
    if(!window(q,p,i,c)){fail++;if(fail<5)cout<<"no certificate "<<i<<" "<<p<<endl;}
    nodes+=c;worst=max(worst,c);
    count[q]++;int r=cur[q];while(1LL*r*q<B&&used[q*r])r+=2;
    if(r<p){events++;if(events<6)cout<<"blocked at "<<i<<" p="<<p<<" q="<<q<<" r="<<r<<" y="<<y<<endl;}
    if((double)q*r/p<ratio){ratio=(double)q*r/p;cout<<"record "<<i<<" p="<<p<<" q="<<q<<" r="<<r<<" ratio="<<ratio<<endl;}
   }
  }
  if(sp[m]==m){if(m<last||first[m]+2!=i){cout<<"exception "<<i<<" "<<m<<" "<<last<<" "<<first[m]<<endl;return 2;}last=m;}
  used[m]=1;
 }
 cout<<"longest="<<maxlen<<" farthest="<<maxback<<" visits="<<nodes<<" worst="<<worst<<" failed="<<fail<<endl;cout<<"n="<<n<<" high="<<high<<" lastprime="<<last<<" blocked="<<events<<" counts:";for(auto [q,c]:count)cout<<" "<<q<<"="<<c;cout<<endl;
 if(n<=1000000)for(int j=1;j<=n;j++)cerr<<a[j]<<" ";
}
