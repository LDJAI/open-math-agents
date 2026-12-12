#include <cassert>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
// Generate directly by scanning the least nonnegative residue class.
// Independently update the next residue by subtracting the chosen level.
int main() {
  const uint64_t N=50000000;
  vector<bool> used(7*N+1,false);
  uint64_t term=0, least=1, check=0, maxq=0, wraps=0, crossed=0, first=0, last=0;
  used[0]=true;
  for(uint64_t i=1;i<=N;i++){
    uint64_t r=term%i, n=i-1, q=0;
    assert(r==check);
    while(r+i*q<used.size()&&used[r+i*q]) q++;
    term=r+i*q;
    if(term>=used.size())used.resize(term+10000,false);
    assert(2*q<=n+2 && !used[term]);
    used[term]=true;
    if(q>r) wraps++;
    check=(r+i+1-q)%(i+1);
    if(q>maxq) {maxq=q;printf("record q=%llu at n=%llu\n",(unsigned long long)q,(unsigned long long)n);}
    if(least<=r && r<least+q){
      uint64_t k=r-least;
      if(k>0){
        assert(used[least+(i+1)*k]);
        if(2*least<=n) {
          if(last>=2*least)assert(n<=9*(last+1)+7);
          if(!crossed)first=n;
          last=n;crossed++;
        }
      }
    }
    if(least==term) {
      uint64_t old=least;
      while(least<used.size()&&used[least])least++;
      if(crossed>=3 || i>=5000000) printf("value %llu first appears at %llu, observed skips %llu, new minimum %llu\n",(unsigned long long)old,(unsigned long long)i,(unsigned long long)crossed,(unsigned long long)least);
      first=last=crossed=0;
    }
  }
  printf("terms 0..%llu, least unused %llu, max level %llu, wraps %llu, current minimum skipped %llu times since becoming minimum (first %llu, last %llu)\n",(unsigned long long)N,(unsigned long long)least,(unsigned long long)maxq,(unsigned long long)wraps,(unsigned long long)crossed,(unsigned long long)first,(unsigned long long)last);
}
