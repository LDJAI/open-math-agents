"""Independent instance of the prescribed-jump construction."""
from math import gcd, isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def next_prime_in_class(r,m,lo):
    x=lo+1+(r-lo-1)%m
    while not prime(x):
        x+=m
    return x

def witness(m,lower):
    t=next_prime_in_class(m-1,m*(m-2),lower+2)
    u=next_prime_in_class(m-2,t+1,t)
    seed=t*u+2
    x=seed
    for k in range(2,t+2):
        g=gcd(k,x)
        assert g==(1 if k<t else t if k==t else m)
        x+=g
    print('m',m,'t',t,'u',u,'seed',seed,'A(seed,t)',g)
for m in (9,15,21,105):
    witness(m,1000000)
