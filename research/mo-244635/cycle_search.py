"""Exact bounded counterexample search for MO 244635, with no height-parity assumption."""
from math import gcd
from functools import cmp_to_key

def det(a,b): return a[0]*b[1]-a[1]*b[0]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]

def hull(P):
    pts=sorted(P)
    def side(seq):
        out=[]
        for p in seq:
            while len(out)>1 and det(sub(out[-1],out[-2]),sub(p,out[-1]))<=0:
                out.pop()
            out.append(p)
        return out[:-1]
    return side(pts)+side(reversed(pts))

def direction_order(u,v):
    # Start at the positive x-axis. Within either half-plane, the determinant
    # gives the order exactly, including the horizontal directions.
    def half(w):
        return 0 if w[1]>0 or (w[1]==0 and w[0]>0) else 1
    if half(u)!=half(v): return half(u)-half(v)
    cross=det(u,v)
    return (cross<0)-(cross>0)

def search(R,S):
    dirs=sorted(((a,b) for a in range(-S,S+1) for b in range(-S,S+1)
                        if gcd(a,b)==1),key=cmp_to_key(direction_order))
    follow=[[j for j in range(i+1,len(dirs)) if det(u,dirs[j])==1] for i,u in enumerate(dirs)]
    hidden={(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if gcd(x,y)>1}
    cycles=matches=0
    # Translate the observer to the origin. The edited parity hypothesis
    # holds precisely when all vertices of the interior hull are even.
    def verify(V):
        nonlocal cycles,matches
        cycles+=1
        pairs=list(zip(V,V[1:]+V[:1]))
        interior=[(a,b) for a in range(min(x for x,y in V)+1,max(x for x,y in V)) for b in range(min(y for x,y in V)+1,max(y for x,y in V)) if all(det(sub(y,x),sub((a,b),x))>0 for x,y in pairs)]
        Q=hull(interior)
        if len(Q)>=3 and all(x%2==y%2==0 for x,y in Q):
            matches+=1
            print('MATCH',V,Q,flush=True)
    # A convex boundary turns once. Start at its least direction and admit
    # only positive unimodular turns to later directions. Take every length
    # for which all intervening lattice points are invisible.
    def extend(V,i):
        x=V[-1]
        u=dirs[i]
        if det(x,u)<=0:return
        while (x:=add(x,u)) in hidden:
            if x==V[0] and det(u,dirs[start])==1 and len(V)>=3:
                verify(V)
            for j in follow[i]:
                extend(V+[x],j)
    for start in range(len(dirs)):
        for x in hidden:
            if add(x,dirs[start]) in hidden: extend([x],start)
    return R,S,cycles,matches

if __name__=='__main__':
    for rs in [(10,3),(20,4),(35,5),(50,6)]:
        print(*search(*rs),flush=True)
