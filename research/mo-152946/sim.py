import math,random
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def fac(n):
 out=Counter();p=2
 while p*p<=n:
  while n%p==0:out[p]+=1;n//=p
  p+=1
 if n>1:out[n]+=1
 return out
def step(s):
 a=Counter({p:e-1 for p,e in s.items() if e>1})
 for e in s.values():a.update(fac(e))
 return dict(a)
def check(s):
 seen={}
 for t in range(1501):
  k=tuple(sorted(s.items()))
  if k in seen:return (seen[k],t-seen[k])
  seen[k]=t;s=step(s)
 return None
if __name__=='__main__':
 import itertools
 for n in range(1,5001):
  x=fac(n)
  assert step(x)==fac(math.prod(e*p**(e-1) for p,e in x.items()))
 def census(states):
  stats=Counter();best=(-1,None)
  for x in states:
   r=check(x);stats[None if r is None else r[1]]+=1
   if r and r[0]>best[0]:best=(r[0],x)
  print(sum(stats.values()),stats,best,flush=True)
 census(dict(zip([2,3,5,7,11],v)) for v in itertools.product(range(9),repeat=5))
 rng=random.Random(152946)
 primes=[p for p in range(3,300) if fac(p)=={p:1}]
 def stress():
  for j in range(1500):
   p=rng.choice([3,5,7,11,13,17])
   s={q:p*rng.choice([1,1,1,3,5,7,9,11,p,p*p]) for q in rng.sample(primes,rng.randint(4,26))}
   s[2]=rng.choice([2,6,10,14]);yield s
 census(stress())
