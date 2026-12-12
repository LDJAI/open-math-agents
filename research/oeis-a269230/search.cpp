// Search for an obstruction with leading digit 1. GMP's probable primes are leads only.
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <tuple>
using namespace std;
const int units[]={1,3,7,9};
bool test(const mpz_class& z){return mpz_probab_prime_p(z.get_mpz_t(),15)>0;}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 int lo=stoi(argv[1]),hi=stoi(argv[2]);
 #pragma omp parallel for schedule(dynamic,1) num_threads(5) ordered
 for(int n=lo;n<=hi;n++){
  mpz_class base;mpz_ui_pow_ui(base.get_mpz_t(),10,n+1);
  int bad=0,mid=-1,tail=0;
  for(int b=1;b<10&&!bad;b++)for(int c:units)
    if(test((10+b)*base+c)){bad=10*b+c;break;}
  if(bad){
   for(int a=1;a<10&&!tail;a++)for(int c:units)
     if(test(a*base+c)){mid=0;tail=10*a+c;break;}
   mpz_class d=10;
   for(int k=1;k<=n&&!tail;k++,d*=10)
     for(int b=1;b<10&&!tail;b++)for(int c:units)
       if(test(10*base+b*d+c)){mid=k;tail=10*b+c;break;}
  }
  #pragma omp ordered
  {cout<<n<<" "<<bad<<" "<<mid<<" "<<tail<<endl;}
 }
}
