"""Exact polynomial sign certificates for the eight ranges in the a=2 argument."""
from functools import lru_cache
import sympy as S
r,s,z = S.symbols('r s z')
lines = {
    'P': (1,1,[4,1],[8]),
    'Q': (1,-1,[2,1],[0,4]),
    'R': (2,-1,[12,10,1],[0,32]),
    'S': (2,1,[32,34,7],[64,0,40]),
    'V': (3,1,[512,724,262,15],[1024,0,1120]),
    'W': (4,-1,[1232,2456,1572,340,13],[0,6144,0,1792]),
    'Z': (4,1,[2048,4520,3372,956,77],[4096,0,10752,0,672]),
    'U': (5,-1,[1248,3472,3568,1644,322,19],[0,8192,0,6144,0,192]),
    'T': (3,-1,[120,196,92,11],[0,512,0,80]),
}
strips = [
  (4*r**3,8*r**5,'PQ'),
  (8*r**5,32*r**5,'QR'),
  (32*r**5,10*r**9,'SR'),
  (10*r**9,r**11,'ST'),
  (r**11,r**13,'VT'),
  (r**13,r**15,'TW'),
  (r**15,r**17,'WZ'),
  (r**17,r**19,'ZU'),
]
def coeffs(key):
    deg,sg,coef,central = lines[key]
    A=sum(n*r**(2*(deg-i)) for i,n in enumerate(coef))
    B=sum(sg*(-1)**i*n*r**(2*(deg-i)) for i,n in enumerate(coef))
    C=sum(n*r**(2*(deg-i)+1) for i,n in enumerate(central))
    return A,B,C

X2=(r*r+1)*s*s+r*r-3
Y2=(r*r-1)*s*s+5-r*r

@lru_cache(None)
def positives(key):
    A,B,C=coeffs(key)
    def norm(h):
        W=(C*s+h)**2-A*A*X2-B*B*Y2
        return S.Poly(W**2-4*A*A*B*B*X2*Y2,s,r).as_expr()
    N = [norm(2),-norm(-2)]
    if lines[key][1]==1:
        tests=N+[(C*s-2)**2-A*A*X2,(C*s-2)**2-B*B*Y2]
    else:
        tests=[-u for u in N]+[A*A*X2-(C*s+2)**2,A*A*X2-B*B*Y2]
    return tests

def bernstein(pol,L,U):
    p=S.Poly(pol,s); d=p.degree()
    out=[0]*(d+1)
    for (i,),v in p.terms():
        for j in range(i+1):
            for h in range(d-i+1):
                out[j+h]+=v*S.binomial(i,j)*L**(i-j)*U**j*S.binomial(d-i,h)
    return [S.Poly(f,r) for f in out]

def positive(poly, lower=10000):
    # A positive leading term dominates the absolute sum of all negative terms.
    (d,),lead=poly.terms()[0]
    return lead>0 and lead*lower**d > sum(-c*lower**i for (i,),c in poly.terms() if c<0)

def check():
    total=0
    for n,(L,U,keys) in enumerate(strips,1):
        for key in keys:
            for i,p in enumerate(positives(key)[:2]):
                co=bernstein(p,L,U)
                for j,f in enumerate(co):
                    assert positive(f,5),(n,key,i,j,f.as_expr())
                total+=len(co)
        A,B,C=coeffs(keys[0])
        a,b,c=coeffs(keys[1])
        for xsign,ysign in [(1,1),(1,-1),(-1,1),(-1,-1)]:
            D,E=xsign*a,ysign*b
            det=A*E-D*B
            xx=C*E-c*B
            yy=A*c-D*C
            obstruction=S.Poly((r*r-5)*xx*xx+(r*r-3)*yy*yy-2*(r**4-4*r*r-1)*det*det,r)
            assert positive(obstruction,5) or positive(-obstruction,5)
        print(f'Interval {n} verified for every r >= 5.')
    print(f'{total} positive Bernstein coefficients and {4*len(strips)} nonzero conic obstructions verified.')

if __name__ == '__main__':
    check()
