"""Independent implementation using original row values, no sieve or skipping."""
from math import gcd, isqrt

def replay(s, limit):
    x = s
    composite = []
    for k in range(2,limit+1):
        g = gcd(k,x)
        x += g
        if g > 1 and any(g%d == 0 for d in range(2,isqrt(g)+1)):
            composite.append((k,g))
        if x == 3*k:
            return k,composite
    raise AssertionError((s,x))

if __name__=='__main__':
    assert (18,9) in replay(532,10000)[1]
    assert (21,21) in replay(801,10000)[1]
    for s in (2469548,2469549,2789018,5000000):
        k, pairs = replay(s,3000000)
        print('direct',s,'aligned',k,'last three composite events',pairs[-3:])
    for s in range(6,3001):
        k,pairs = replay(s,10000)
        print(s,k,len(pairs),pairs[-1][0] if pairs else 0,file=__import__('sys').stderr)
