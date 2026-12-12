#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
using U=unsigned long;
bool test(U n){mpz_class x=n;return mpz_probab_prime_p(x.get_mpz_t(),15)>0;}
bool testM(mpz_class n){return mpz_probab_prime_p(n.get_mpz_t(),15)>0;}
int main(int argc,char**argv){
 U mx=stoul(argv[1]),block=2000000;
 vector<int> ps;
 for(int i=7;i<20000;i+=2)if(test(i))ps.push_back(i);
 vector<vector<int>> bad(ps.size());
 for(int j=0;j<ps.size();++j){
   long p=ps[j];
   for(long s=0;s<p;s++){
    long q=(60*s+1)%p;
    if(!q||q==p-1||(q*q-q+1)%p==0||(q*q*q+p-2)%p==0||(20*s+1)%p==0||(1200*s*s+1)%p==0)bad[j].push_back(s);
   }
 }
 for(U start=1001;start<=mx;start+=block){
  vector<char> ok(block,1);
  for(int j=0;j<ps.size();++j)for(int r:bad[j]){
    int p=ps[j]; for(int h=(r+p-start%p)%p;h<block;h+=p)ok[h]=0;
  }
  for(U h=0;h<block&&start+h<=mx;h++)if(ok[h]){
   U s=start+h,q=60*s+1;
   mpz_class x=q;
   if(test(q)&&test(q/2+1)&&testM(x*x-x+1)&&testM((x-1)*(x-1)/3+1)&&testM(x*x*x-2))
    cout<<s<<" "<<q<<" "<<x*x*x-2<<endl;
  }
 }
}
