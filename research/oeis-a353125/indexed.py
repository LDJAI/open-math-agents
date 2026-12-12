from collections import Counter
import sys,math
N=int(sys.argv[1])
f=list(range(1000000))
for p in range(2,1001):
 if f[p]==p:
  for j in range(p*p,len(f),p):f[j]=p
for n in range(2,len(f)):f[n]=f[n]+f[n//f[n]] if f[n]!=n else n
def sm(n):
 if n<len(f):return f[n]
 for p in range(2,math.isqrt(n)+1):
  if not n%p:return sm(p)+sm(n//p)
 return n
a=Counter();x=s=2; missing=twice=4;mx=0
bfile=[int(line.split()[1]) for line in open('b353125.txt') if line.strip()]
for n in range(1,N+1):
 if n<=len(bfile):assert x==bfile[n-1]
 a[x]+=1;k=a[x];mx=max(mx,x)
 if n&(n-1)==0 or n==N:
  while a[missing]:missing+=1
  while a[twice]>=2:twice+=1
  print(n,missing,twice,mx.bit_length(),len(a),max(a.values()),flush=True)
 if k==1:x=s;s=sm(x)
 else:x*=k;s+=sm(k)
open('counts','w').write(''.join(f'{i} {a[i]}\n' for i in range(2,10001)))
