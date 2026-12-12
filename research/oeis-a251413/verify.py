from math import gcd
v=[1,3,5]
used=set(v)
for j in range(3,5000):
 x,y=v[-2:]
 m=next(i for i in range(3,1000000,2) if i not in used and gcd(i,x)>1 and gcd(i,y)==1)
 used.add(m);v.append(m)
assert v==list(map(int,open('terms').read().split()))[:len(v)]
print("direct verified",len(v))
