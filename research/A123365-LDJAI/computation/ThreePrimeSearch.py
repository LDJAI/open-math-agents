"""Exact search A123365 for 1 split and 2 inert primes, with two unbounded exponents."""
from sympy import primerange, isprime
from functools import lru_cache
from bisect import bisect_right
from collections import Counter
from argparse import ArgumentParser
from time import monotonic

def local(q,a):
    D=q*q+q+1
    return (q**(a+2)+(q+1,q*q+q,q*q+1)[a%3])//D

def power_of(x,q,residue):
    if x<q*q:return False
    a=0
    while x%q==0:
        a+=1
        x//=q
    return x==1 and a>=2 and a%3==residue

@lru_cache(maxsize=100000)
def inert_prime(r):
    return r>2 and r%3==2 and bool(isprime(r))

def one_exponent(p,q,a,r,stats):
    X=q**a
    A=(p+2)*local(q,a); B=p*X
    D=r*r+r+1
    K=A*r*r-B*D
    assert K and r>q
    for j,d in enumerate((r+1,r*r+r,r*r+1)):
        Y,rem=divmod(2*D-A*d,K)
        if rem==0 and power_of(Y,r,j):
            b=0; z=Y
            while z%r==0: z//=r; b+=1
            assert (p+2)*local(q,a)*local(r,b)==p*X*Y+2
            print("SOLUTION",p,q,a,r,b,p*X*Y,flush=True)
            stats['solutions']+=1

def exhaustive_pair(p,q,stats):
    P=p+2; D=q*q+q+1; K=P*q*q-p*D
    assert K>0
    limit=(P*q*q-1)//K # floor of the limit approached strictly from below
    X=q*q
    a=2
    cmax=q*q+q
    while K*X<=P*p*D*cmax: # above this point distance to limit is <1/K
        if a%3!=1:
            A=P*local(q,a); B=p*X
            assert A>B
            t=A//(A-B)
            for r in (t,t-1):
                if r>q and inert_prime(r):one_exponent(p,q,a,r,stats)
        X*=q; a+=1
    assert a>=3
    # The last exponent is b, so both adjacent bases must be tested for every a.
    for r in (limit, limit-1):
        if r<=q or not inert_prime(r):
            continue
        stats['unbounded_tails']+=1
        E=r*r+r+1
        K2=P*q*q*r*r-p*D*E
        assert K2%q!=0 and K2%r!=0
        for i,c in [(0,q+1),(2,q*q+1)]:
            for j,d in [(0,r+1),(2,r*r+1)]:
                L=P*q*q*d; M=P*r*r*c; H=P*c*d-2*D*E
                W=L*M-K2*H
                if W==0:continue # neither factor on LHS can vanish, modulo r and q respectively
                maxX=(abs(W)+M)//abs(K2)
                ex=a+(i-a)%3; x=q**ex
                while x<=maxX:
                    kx=K2*x+M
                    assert kx%r!=0
                    y,rem=divmod(-L*x-H,kx)
                    if rem==0 and power_of(y,r,j):
                        one_exponent(p,q,ex,r,stats)
                    x*=q**3; ex+=3

def run(bound):
    inert=list(p for p in primerange(5,bound+1) if p%3==2)
    split=list(p for p in primerange(7,2*bound+1) if p%3==1)
    stats=Counter(); t=monotonic()
    for q in inert:
        for p in split[bisect_right(split,q-2):bisect_right(split,2*q-3)]:
            stats['prime_pairs']+=1
            exhaustive_pair(p,q,stats)
    print('q <=',bound,'eligible q count',len(inert),'pairs',stats['prime_pairs'],'large-exponent tails with prime r',stats['unbounded_tails'],'solutions',stats['solutions'],'seconds',round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    parser=ArgumentParser(); parser.add_argument('bound',type=int); run(parser.parse_args().bound)
