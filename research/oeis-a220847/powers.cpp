// Look for a prime-power partner of any size. No probabilistic primality test.
#include <gmpxx.h>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int N=atoi(argv[1]);vector<vector<int>> ds(N+1);
 for(int d=1;d<=N;d++) for(int i=d;i<=N;i+=d) ds[i].push_back(d);
 long tests=0,hits=0;
 for(int m=2;m<=N;m++){
  mpz_class A=0;
  for(int d:ds[m]) A=A*d+1;
  // For prime p, A(p^k) has leading p^(k(k+1)/2), each coefficient is 0 or 1.
  // Strictly below (p+1)^T for T>=3. Hence the floor T-th root is exactly p.
  for(int k=2;;k++){
   int T=k*(k+1)/2;
   if(T>=int(mpz_sizeinbase(A.get_mpz_t(),2)))break;
   mpz_class p;
   mpz_root(p.get_mpz_t(),A.get_mpz_t(),T);
   mpz_class n;mpz_pow_ui(n.get_mpz_t(),p.get_mpz_t(),k);
   if(n==m)continue;
   ++tests;
   if((A-1)%n!=0)continue;
   mpz_class b=1,t=1;
   for(int j=1;j<=k;j++){t*=p;b=b*t+1;}
   if(A==b){++hits;cout<<m<<" "<<p<<" "<<k<<"\n";}
  }
 }
 cerr<<"m<= "<<N<<" candidate checks "<<tests<<" extra equalities "<<hits<<"\n";
}
