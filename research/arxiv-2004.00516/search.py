"""Reset machines. Exhaust all four-letter output tables and keep inverse-synchronizing ones."""
import itertools as it, collections
n=4
X=range(n); P=list(it.permutations(X))
def invsync(t):
    # t[q] is inverse output permutation. Pair graph has no nontrivial cycle.
    a=set(it.combinations(X,2))
    while a:
        b={tuple(sorted((t[i][x],t[j][x]))) for i,j in a for x in X if t[i][x]!=t[j][x]}
        if a==b:return False
        a=b
    return True
def power_step(A,old,m):
    def act(pair,x):
        i,j=pair
        y=A[i][x]
        k,z=old[j][y]
        return (x,k),z
    r=(0,0)
    for _ in range(m):r=act(r,0)[0]
    num={r:0};todo=[r];T=[]
    for pair in todo:
        row=[]
        for x in X:
            u,z=act(pair,x)
            if u not in num:num[u]=len(todo);todo.append(u)
            row.append((num[u],z))
        T.append(row)
    lab=[0]*len(T)
    while True:
        d={};b=[]
        for row in T:
            key=tuple((lab[u],z) for u,z in row)
            b.append(d.setdefault(key,len(d)))
        if b==lab:return list(d)
        lab=b
def test(inv):
    A=[tuple(p.index(x) for x in X) for p in inv]
    old=[tuple((0,x) for x in X)]
    sizes=[]
    for m in range(1,13):
        old=power_step(A,old,m)
        k=len(old);sizes.append(k)
        if old==[tuple((0,x) for x in X)]:return 'finite',m
        if k<m:return 'dip',m
        if k>128:return 'cutoff',m
    return 'tested',12
counts=collections.Counter();dips=[];c=0
for T in it.product(P,repeat=4):
    if not invsync(T):continue
    c+=1
    typ,m=test(T)
    counts[typ,m]+=1
    if typ=='dip': dips.append(T)
print(c,sorted(counts.items()),len(dips))
out=collections.Counter()
for inv in dips:
    A=[tuple(p.index(x) for x in X) for p in inv]
    old=[tuple((0,x) for x in X)]
    sizes=[]
    for m in range(1,101):
        old=power_step(A,old,m);sizes.append(len(old))
        if old==[tuple((0,x) for x in X)]:break
        if len(old)>2048:break
    assert old==[tuple((0,x) for x in X)]
    out[tuple(sizes)]+=1
print(sorted(out.items()))

import random
random.seed(12122026)
stats=collections.Counter()
unchecked=[]
for n in range(5,11):
 X=range(n)
 for _ in range(1200):
  # construct inverse rows by swapping within already collapsed blocks
  p=random.sample(X,n)
  T=[p,p]
  for j in range(2,n):
   t=random.choice(T)[:]
   a,b=random.sample(range(j),2)
   u,v=t.index(a),t.index(b)
   t[u],t[v]=b,a
   T.append(t)
  assert invsync(T)
  A=[tuple(p.index(x) for x in X) for p in T]
  old=[tuple((0,x) for x in X)]
  dip=False
  for m in range(1,28):
   old=power_step(A,old,m);k=len(old)
   if old==[tuple((0,x) for x in X)]:
    stats['finite after dip' if dip else 'finite']+=1;break
   if k<m:dip=True
   if k>80 or m==27:
    stats['open dip' if dip else 'cutoff']+=1
    if dip:unchecked.append((n,T))
    break
 print(n,stats,flush=True)

for n,T in unchecked:
 X=range(n)
 A=[tuple(p.index(x) for x in X) for p in T]
 old=[tuple((0,x) for x in X)];ss=[]
 for m in range(1,2001):
  old=power_step(A,old,m);ss.append(len(old))
  if old==[tuple((0,x) for x in X)]:break
  if len(old)>500:break
 assert old==[tuple((0,x) for x in X)]
 print(n,m,max(ss),ss[-1],ss[:12],flush=True)

# Previous letter is the state. High bit = clock, low bit = data.
X=range(4)
A=[tuple((x^2)^((q&1) if x<2 and q<2 else 0) for x in X) for q in X]
assert not invsync([[p.index(x) for x in X] for p in A])
old=[tuple((0,x) for x in X)]
for m in range(1,15):
    old=power_step(A,old,m)
    predicted=2**((m+1)//2)+2**(m//2)-1
    print("clock example", m, len(old), predicted)
    assert len(old)==predicted

for period in range(3,9):
    X=range(2*period)
    A=[tuple(((x+2)%(2*period))^((q&1) if x<2 and q<2 else 0) for x in X) for q in X]
    old=[tuple((0,x) for x in X)]
    sizes=[]
    for m in range(1,15):
        old=power_step(A,old,m)
        t,r=divmod(m,period)
        assert len(old)==1+(period-r)*(2**t-1)+r*(2**(t+1)-1)
        sizes.append(len(old))
    print("clock period",period,sizes)
