import random,itertools,networkx as nx
from pysat.solvers import Solver
from collections import Counter
rng=random.Random(330734)
def test(G):
 n=len(G); m=(n+1)//2
 edges=[(1<<u)|(1<<v) for u,v in G.edges()]; red=[];blue=[]
 if len(edges)<2*m-1:return True,0
 with Solver(name='g4',bootstrap_with=[[1]]) as s:
  rounds=0
  while s.solve():
   model=s.get_model()
   if len(model)<len(edges):model+=[-i for i in range(len(model)+1,len(edges)+1)]
   cnt=0
   for S in range(1,1<<n):
    p=0;q=0
    if S.bit_count()*(S.bit_count()-1)<2*m:continue
    for i,e in enumerate(edges):
     if S&e==e:
      if model[i]>0:p+=1
      else:q+=1
      if p and q:break
    if not (p and q) and p+q>=m:
     s.add_clause([-model[i] for i,e in enumerate(edges) if S&e==e]);cnt+=1
   if cnt==0:return True,rounds
   rounds+=1
  return False,rounds
def samples(n):
 for d in [4,6,8]:
  for _ in range(7):yield nx.random_regular_graph(d,n,seed=rng)
 for k in range(1,n//2+1):
  yield nx.complete_bipartite_graph(k,n-k)
  for j in range(2):
   g=nx.complete_bipartite_graph(k,n-k)
   g.remove_edges_from([e for e in g.edges if rng.random()<.12*(j+1)])
   yield g
 for p in [0.2,0.3,0.4,0.6,0.8]:
  for _ in range(7):yield nx.gnp_random_graph(n,p,seed=rng)
 for p in [0.3,0.6,0.8]:
  for _ in range(5):
   s=[n//3,n//3,n-2*(n//3)]
   yield nx.stochastic_block_model(s,[[p,0.13,0.13],[0.13,p,0.13],[0.13,0.13,p]],seed=rng)
for n in [11,13,15]:
 tests=0;mx=0
 for g in samples(n):
  yes,t=test(g)
  if not yes:print('candidate',n,list(g.edges()),flush=True);break
  tests+=1;mx=max(mx,t)
 print(n,tests,mx,flush=True)
