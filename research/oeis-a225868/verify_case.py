"""Check certificate.json using Python 3.8+ integer arithmetic, with assertions enabled."""
import json
from math import prod
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Run without -O")
q, shifts, cert = json.load(open('certificate.json'))
@lru_cache(None)
def prime(n):
    if n==2:
        return True
    assert n>2
    a, f = cert[str(n)]
    check_factors(n-1, f)
    # Thus ord_n(a) = n-1, so phi(n) >= n-1, forcing primality.
    assert pow(a,n-1,n)==1
    assert all(pow(a,(n-1)//int(r),n)!=1 for r in f)
    return True

def check_factors(n, f):
    assert prod(int(p)**e for p,e in f.items())==n
    for r,e in f.items():
        assert str(int(r))==r and 2<=int(r)<=n and type(e)==int and e>0
        assert prime(int(r))

assert q == 18879466321 and q%60==1
m = q**3-2
for p in (q,m,(q+1)//2,q*q-q+1,(q+2)//3,(q-1)**2//3+1):
    assert prime(p)
print('Prime quartet and two extra primes verified. q =',q,'m =',m)
for k,c in enumerate([3,3,3,2,3,2,3,2,3,7], start=2):
    f = shifts[str(k)]
    check_factors(m+k, f)
    d = [1]
    for p,e in f.items():
        d = [a*int(p)**j for a in d for j in range(e+1)]
    good=sorted(t for t in d if t>1 and (m+t)%k==0)
    assert len(good)==c
    print('k =',k,'count =',c,'divisors =',good)
