"""Verify mixed triples using the proven global exponent bounds and the five-pair theorem.

This check evaluates local cube counts by the step-three recurrence. It uses no
bilinear factorization, limiting-prime formula, or primality test on the final base.
"""
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from time import monotonic
from sympy import primerange

LARGE_PAIRS = {2: (2,), 3: (3, 5), 5: (3, 5)}
SMALL_PAIRS = {a: tuple(range(2, 13)) for a in range(2, 19)}


@lru_cache(maxsize=65536)
def count(prime, exponent):
    return 1 + sum((prime-1)*prime**(j-1) for j in range(exponent, 0, -3))


def run(bound):
    started = monotonic()
    split = list(p for p in primerange(7, 2*bound) if p % 3 == 1)
    stats = Counter()
    for q in primerange(5, bound+1):
        if q % 3 != 2:
            continue
        allowed = SMALL_PAIRS if q <= 1344 else LARGE_PAIRS
        powers = [(q**a, count(q,a), a, bs) for a,bs in allowed.items()]
        for p in split[bisect_right(split,q-2):bisect_right(split,2*q-3)]:
            stats['pairs'] += 1
            for X, cq, a, bs in powers:
                A, B = (p+2)*cq, p*X
                if A <= B:
                    continue
                floor = A//(A-B)
                for r in (floor, floor-1):
                    if r <= q or r % 3 != 2:
                        continue
                    for b in bs:
                        # C(r^b) is 0 mod r if b=1 mod 3 and is 1 mod r otherwise.
                        # Thus A*C(r^b)=B*r^b+2 forces the following residue.
                        if b%3==1 or A%r!=2:
                            continue
                        stats['direct_comparisons'] += 1
                        if A*count(r,b)==B*r**b+2:
                            print('EQUALITY',p,q,r,a,b,flush=True)
                            stats['equalities'] += 1
    print('q <=',bound,'prime pairs',stats['pairs'],'direct comparisons',stats['direct_comparisons'],
          'equalities',stats['equalities'],'seconds',round(monotonic()-started,2),flush=True)


if __name__ == '__main__':
    run(100000)
