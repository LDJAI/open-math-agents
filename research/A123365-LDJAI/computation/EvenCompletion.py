"""Exact last-prime completion for even nonsquare candidates of large support."""
from math import gcd
from time import monotonic
from collections import Counter
from sympy import primerange
from exact_missing_prime import complete
from search import cubes


def run(prime_bound, exponents, two_exponents):
    primes = [p for p in primerange(5, prime_bound + 1) if p % 3 == 2]
    powers = {p: [(e, p**e, cubes(p, e)) for e in exponents] for p in primes}
    stats = Counter()
    start = monotonic()

    def visit(i, count, radical, A, B):
        if count >= 8:
            stats['cofactors'] += 1
            for q, a in complete(A, B):
                if q > 2 and (B * q**a) % 3 == 1:
                    stats['solutions'] += 1
                    print('SOLUTION', q, a, B * q**a, flush=True)
        # A failed gcd test persists under every extension. After the density
        # drops to or below the target, further coprime factors cannot raise it.
        for j in range(i, len(primes)):
            p = primes[j]
            if A % p == 0:
                continue
            for _, power, local in powers[p]:
                if gcd(local, radical) != 1:
                    continue
                next_A, next_B = A * local, B * power
                if next_A <= next_B:
                    continue
                visit(j + 1, count + 1, radical * p, next_A, next_B)

    for a in two_exponents:
        visit(0, 0, 2, 3 * cubes(2, a), 2**a)
    print('prime_bound', prime_bound, 'exponents', exponents, 'two_exponents', two_exponents,
          'eligible cofactor configurations', stats['cofactors'], 'solutions', stats['solutions'],
          'seconds', round(monotonic() - start, 2), flush=True)


if __name__ == '__main__':
    run(83, [2, 3, 5, 6], [4, 7, 10, 13, 16, 19])
    run(113, [2, 3], [4, 7, 10, 13, 16, 19])
