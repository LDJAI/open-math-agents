from sympy import factorint,isprime
from math import gcd
from collections import defaultdict,Counter
a=[0]+list(map(int,open('terms').read().split()))
op=defaultdict(list);seen=set();cnt=Counter();bad=[]
for j in range(4,len(a)):
 for q in factorint(a[j-2]):
  op[q].append(j)
 for p in factorint(a[j]):
  if p>5 and p not in seen:
   q=a[j]//p
   h=1;bound=q;w=[]
   for t in reversed(op[q]):
    if a[t]<=p or gcd(a[t-1],h)>1:continue
    bound*=min(factorint(a[t-1]));h*=a[t-1];w.append(t)
    if bound>=p:break
   cnt[len(w)]+=1
   if bound<p:bad.append((j,p,bound))
  seen.add(p)
print(cnt,len(bad),bad[:8],bad[-4:])
