from itertools import product
def neighbors(c):
 x,y=c
 return ((x+1,y),(x-1,y),(x,y-1),(x,y+1))
def order(c):return (c[1],c[0])
def norm(s):
 x,y=min(s,key=order)
 return tuple(sorted(((a-x,b-y) for a,b in s),key=order))
def extend(l):
 return sorted({norm(s+(v,)) for s in l for c in s for v in neighbors(c) if v not in s})
def conn(s):
 todo=[s[0]];vs=set(s[1:])
 while todo:
  for v in neighbors(todo.pop()):
   if v in vs:vs.remove(v);todo.append(v)
 return not vs
def cuts(s):
 return {i for i in range(len(s)) if conn(s[:i+1]) and conn(s[i:])}
def orient(s):
 return [norm(tuple((a*t[j],b*t[1-j]) for t in s)) for j,a,b in product(range(2),(1,-1),(1,-1))]
def possible(s):return frozenset.union(*(frozenset(cuts(t)) for t in orient(s)))
def witness(l):
 d={possible(s):s for s in l}
 for k,s in d.items():
  for h,t in d.items():
   if not any(i-1 in h for i in k):return s,k,t,h
# Values from https://oeis.org/A001168/b001168.txt through n=70 inclusive.
p=[None, 1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446, 135268, 505861, 1903890, 7204874, 27394666, 104592937, 400795844, 1540820542, 5940738676, 22964779660, 88983512783, 345532572678, 1344372335524, 5239988770268, 20457802016011, 79992676367108, 313224032098244, 1228088671826973, 4820975409710116, 18946775782611174, 74541651404935148, 293560133910477776, 1157186142148293638, 4565553929115769162, 18027932215016128134, 71242712815411950635, 281746550485032531911, 1115021869572604692100, 4415695134978868448596, 17498111172838312982542, 69381900728932743048483, 275265412856343074274146, 1092687308874612006972082, 4339784013643393384603906, 17244800728846724289191074, 68557762666345165410168738, 272680844424943840614538634, 1085035285182087705685323738, 4319331509344565487555270660, 17201460881287871798942420736, 68530413174845561618160604928, 273126660016519143293320026256, 1088933685559350300820095990030, 4342997469623933155942753899000, 17326987021737904384935434351490, 69150714562532896936574425480218, 276061302869769053815091348274853, 1102414654388614817828362087885194, 4403627610727810528935609181494038, 17595360125786076902429902468975094, 70324022977839757717649768794923974, 281140509936541236506957176030736610, 1124226206002101486403009097923067462, 4496670726609716846990603851802851046, 17990046482672581050565325516788100067, 71990329116147598315672557624308271186, 288146737936083547752609866746184117544, 1153580914959613979832549218358894513290, 4619282047583828929546825973053580643926, 18500792645885711270652890811942343400814]
a=p[1:]
c=[]
for n in range(len(a)-1):
 c.append(a[n+1]-sum(c[i]*a[n-i] for i in range(n)))
def fail(x):
 return [k for k in range(1,len(x)-1) if x[k]**2>=x[k-1]*x[k+1]]
print('OEIS input n=1..70; indices failing strict log-convexity (zero-based)')
print('A:',fail(a),'C:',fail(c),'min C:',min(c))
print('C prefix:',c[:12])
for n in range(1,len(c)-1):
 w=[a[n+1]*a[n-1-i]-a[n]*a[n-i] for i in range(n)]
 assert min(w)>0
 assert c[n]*(a[n]*a[n+2]-a[n+1]**2)==sum(
    (c[n+1]*c[i]-c[n]*c[i+1])*w[i] for i in range(n))
print('Transport identity tested for gaps 1..67')
def det(m):
 return 1 if not m else sum((-1)**i*x*det([r[:i]+r[i+1:] for r in m[1:]])
                           for i,x in enumerate(m[0]))
print('Hankel det for P(i+j+2), 0<=i,j<=2:',det([[p[i+j+2] for i in range(3)] for j in range(3)]))
def glue(s,t):
 x,y=s[-1]
 return s+tuple((u+x,v+y) for u,v in t[1:])
l={1:[((0,0),)]}
for n in range(2,12):
 l[n]=extend(l[n-1])
 assert len(l[n])==p[n]
print('Independent enumeration through 11:',[len(x) for x in l.values()])
print('First failure of pairwise cut transfer, allowing all 8 symmetries independently:')
for n in range(2,6):
 w=witness(l[n])
 if w:print(n,w);break
print('n, center-only, neighboring-only, example with excess center cuts in its orbit')
for n in range(2,7):
 s={glue(x,y) for x in l[n] for y in l[n]}
 t={glue(x,y) for x in l[n-1] for y in l[n+1]}
 assert len(s)==p[n]**2 and len(t)==p[n-1]*p[n+1]
 assert s=={x for x in l[2*n-1] if n-1 in cuts(x)}
 assert t=={x for x in l[2*n-1] if n-2 in cuts(x)}
 bad=None
 for x in sorted(s-t):
  o=set(orient(x))
  if len(o&s)>len(o&t):bad=(x,len(o&s),len(o&t));break
 print(n,len(s-t),len(t-s),bad)
e=[a[i+1]-2*a[i] for i in range(len(a)-1)]
assert e[0]==0 and min(e[1:])>0
print('Excess E from j=1:',e[1:11])
print('Strict log-convexity failures at centers j=2..67:',[i+1 for i in fail(e[1:])])
for n in range(3,12):
 assert e[n-2]==sum(n-2 not in cuts(x) for x in l[n])
d=[e[i+1]-2*e[i] for i in range(1,len(e)-1)]
print('Second application of the same subtraction:',d[:3], 'failure at center index', fail(d))
assert d[1]**2>d[0]*d[2]
