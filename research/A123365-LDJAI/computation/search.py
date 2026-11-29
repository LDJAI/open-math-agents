from sympy import primerange,isprime
from itertools import combinations,product
from math import gcd
from time import monotonic
def cubes(p,a):
    return 1+sum((p-1)*p**(j-1) for j in range(a,0,-3))
def find(R,C):
    if (R+2)%3==0 and 3*C==R+2:
        return ('inert',R)
    if (R-C)>0 and (2*(C-1))%(R-C)==0:
        p=2*(C-1)//(R-C)
        if p%6==1 and gcd(p,R)==1 and isprime(p):
            return ('split',p,R,p*R)
    return None
def run(bound,maxf,exps):
    P=[p for p in primerange(5,bound) if p%3==2]
    powers={p:[(a,p**a,cubes(p,a)) for a in exps] for p in P}
    count=0; t=monotonic()
    def rec(start,R,C,fs):
        nonlocal count
        if len(fs)>=2:
            count+=1
            if (z:=find(R,C)):
                print('FOUND',z,fs,flush=True)
        if len(fs)==maxf:return
        for i in range(start,len(P)):
            p=P[i]
            for a,v,c in powers[p]:
                rec(i+1,R*v,C*c,fs+[(p,a)])
    rec(0,1,1,[])
    print('DONE',bound,maxf,exps,count,round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    for spec in [(5000,2,[2,3,5,6,8,9]),(600,3,[2,3,5,6]),(160,4,[2,3,5,6]),(100,5,[2,3,5,6]),(300,5,[2]),(1000,4,[2]),(200,6,[2])]:
        run(*spec)
