from sympy import primerange,isprime
from functools import lru_cache
from time import monotonic
from search import cubes
@lru_cache(maxsize=100000)
def is_inert(q):
    return q>=2 and q%3==2 and isprime(q)
def exact_exponent(q,v):
    a=0
    while v>1 and v%q==0:
        v//=q; a+=1
    return a if v==1 else -1
def complete(A,B):
    if A<=B or A<=2:return
    t=A//(A-B)
    for q in (t,t-1):
        if not is_inert(q) or B%q==0:continue
        D=q*q+q+1
        coef=A*q*q-B*D
        assert coef!=0
        for i,c in enumerate((q+1,q*q+q,q*q+1)):
            rhs=2*D-A*c
            if rhs%coef:continue
            v=rhs//coef
            if v<q*q:continue
            a=exact_exponent(q,v)
            if a>=2 and a%3==i:
                assert A*cubes(q,a)==B*q**a+2
                yield q,a
def run(bound,maxf,exps,even=False,split=True):
    P=[p for p in primerange(2 if even else 5,bound) if p%3==2]
    powers={p:[(a,p**a,cubes(p,a)) for a in ([4,7,10,13] if p==2 else exps)] for p in P}
    S=[p for p in primerange(7,2*bound+10) if p%6==1]
    count=0; t=monotonic()
    def rec(start,R,C,fs):
        nonlocal count
        if fs:
            count+=1
            for q,a in complete(3*C,R):
                print('FOUND inert',fs,q,a,R*q**a,flush=True)
            if split and R%2 and R>C:
                upper=(2*C-1)//(R-C)
                for p in S:
                    if p>upper:break
                    if R%p==0:continue
                    for q,a in complete((p+2)*C,p*R):
                        print('FOUND split',p,fs,q,a,p*R*q**a,flush=True)
        if len(fs)==maxf:return
        for i in range(start,len(P)):
            p=P[i]
            for a,v,c in powers[p]:
                rec(i+1,R*v,C*c,fs+[(p,a)])
    rec(0,1,1,[])
    print('DONE',bound,maxf,exps,even,split,count,round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    for spec in [(5000,1,[2,3,5,6,8,9],False,True),(1000,2,[2,3,5,6],False,True),(200,3,[2,3,5,6],True,True),(100,4,[2,3,5,6],True,True),(500,4,[2],True,True),(200,5,[2],True,True)]:
        run(*spec)
