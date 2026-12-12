from math import gcd
from sympy import factorint,isprime
def valid(a,x):
 return x not in a and gcd(a[-2],x)>1 and gcd(a[-1],x)==1
def choices(a):
 return (t for t in range(3,100000,2) if valid(a,t))
def run(j,k,n):
 a=[1,3,5]
 while len(a)<n:
  ch=choices(a)
  x=next(ch)
  if len(a)+1==j:
   for _ in range(k):x=next(ch)
   if any(all(u%p for u in a) for p in factorint(x)):return
  a.append(x)
 return a
for j in range(4,51):
 for k in range(1,31):
  a=run(j,k,130)
  if a is None:continue
  last=5
  for t,x in enumerate(a[3:],4):
   if isprime(x):
    if x<last and next(i for i,u in enumerate(a,1) if u%x==0)>j:
     print(j,k,x,last,t,a[:t]);quit()
    last=x
