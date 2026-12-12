from math import gcd
from sympy import factorint, isprime, primerange
def run(a,n):
 used=set(a)
 while len(a)<n:
  x,y=a[-2:]
  v=next(t for t in range(3,100000,2) if t not in used and gcd(x,t)>1 and gcd(y,t)==1)
  used.add(v)
  a.append(v)
 return a
def find():
 for b in range(7,150,2):
  if max(factorint(b))>5 or gcd(b,5)>1:continue
  a=run([1,3,5,b],1500)
  seen={3,5}
  for j,x in enumerate(a[:-2]):
   for p in factorint(x):
    if p in seen: continue
    seen.add(p)
    if a[j+2]!=p:
     print("changed fourth term",b,"delayed",p,"position",j+1,"later",a[j+2],a[:j+3])
     print([t for t in a if isprime(t)][:25]);return
find()
