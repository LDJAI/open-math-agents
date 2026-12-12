from math import prod,gcd
from itertools import combinations
N=3000
d=[[] for i in range(N+1)]
for x in range(1,N+1):
 for m in range(x,N+1,x):d[m].append(x)
def F(m):
 r=0
 for x in d[m]:r=x*r+1
 return r
a=list(map(F,range(N+1))); D=list(map(prod,d))
z=[]
for m,n in combinations(range(4,N+1),2):
 if len(d[m])!=len(d[n]) or len(d[m])<6 or D[n]>=2*D[m]:continue
 g=gcd(m,n)
 if (n-m)*max(d[m][1],d[n][1])%(g*g):continue
 if min(set(d[m])-set(d[n]))>min(set(d[n])-set(d[m])):continue
 if not (a[m]-1)%n:
  z.append((m,n,g,a[m],a[n]))
print(len(z),z[:3])
