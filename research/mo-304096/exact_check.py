"""Reconstruct six geometric joins over Q using determinants and a second-root formula."""
from functools import reduce
from math import gcd
from random import Random
from sympy import Matrix

rng = Random(304096)
def canonical(p):
    g = reduce(gcd, p, 0)
    if not g:
        raise ValueError("zero projective vector")
    if next(x for x in p if x) < 0:
        g = -g
    return tuple(x // g for x in p)

def join(p, q, r):
    matrix = Matrix([p,q,r])
    return canonical(tuple((-1)**i * matrix[:,[j for j in range(4) if j != i]].det() for i in range(4)))

def run(trial):
    coeff = lambda: rng.randint(-6, 6)
    a,b,c,k,l,m,n = [coeff() for _ in range(7)]
    if trial % 3 == 0:
        m,n = 2*k,2*l
    def quad(x,y):
        return a*x*x+b*x*y+c*y*y
    if not quad(l,-k) or not quad(n,-m):
        raise ValueError("singular conic")
    def point(side, ray):
        x,y = ray
        lin = m*x+n*y if side else k*x+l*y
        z = -quad(x,y)
        return canonical((x*lin,y*lin,0,z) if side else (x*lin,y*lin,z,0))
    pool = [(1,s) for s in range(-11,12)] + [(0,1)]
    rays = rng.sample(pool,6)
    if trial % 2 == 0 and (0,1) not in rays:
        rays[0] = (0,1)
    av = [point(False,r) for r in rays]
    start = rng.choice(pool)
    ray = start
    planes = []
    for i in range(6):
        plane = join(av[i],av[(i+1)%6],point(True,ray))
        p,q,_,v = plane
        u0,u1,u2 = p*m-v*a,p*n+q*m-v*b,q*n-v*c
        def f(x,y):
            return u0*x*x+u1*x*y+u2*y*y
        x,y = ray
        assert f(x,y)==0
        j,h = (0,1) if x else (1,0)
        polar = 2*u0*x*j+u1*(x*h+y*j)+2*u2*y*h
        other = canonical((f(j,h)*x-polar*j, f(j,h)*y-polar*h))
        if other==canonical(ray):
            raise ValueError("tangent")
        assert f(*other)==0
        planes.append(plane)
        ray=other
    assert canonical(ray)==canonical(start)
    rows=[]
    for i in range(3):
        line = Matrix([planes[i],planes[i+3]]).nullspace()
        if len(line)!=2:
            raise ValueError("coincident planes")
        rows.extend(v.T.tolist()[0] for v in line)
    assert Matrix(rows).rank()<=3
    return int(k*n-l*m==0),int((0,1) in rays)

if __name__=="__main__":
    passed=parallel=infinite=trials=0
    while passed<240 and trials<3000:
        trials+=1
        try:
            p,i=run(trials)
        except ValueError:
            continue
        passed+=1
        parallel+=p
        infinite+=i
    assert passed==240
    print(f"{passed} nondegenerate constructions passed both checks in {trials} samples; "
          f"{parallel} with proportional linear forms; {infinite} with an infinite A parameter.")
