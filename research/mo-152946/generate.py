from sim import *
rng=random.Random(152946)
primes=[p for p in range(3,300) if fac(p)=={p:1}]
def stress():
 for j in range(1500):
  p=rng.choice([3,5,7,11,13,17])
  s={q:p*rng.choice([1,1,1,3,5,7,9,11,p,p*p]) for q in rng.sample(primes,rng.randint(4,26))}
  s[2]=rng.choice([2,6,10,14]);yield s
for s in stress():print(len(s),*(v for z in s.items() for v in z))
