"""Structured inverse-totient search for OEIS A297475. Python 3.12."""
from functools import lru_cache
from random import Random


@lru_cache(250000)
def prime(n):
    """Deterministic Miller-Rabin bases for 64-bit positive integers."""
    assert 1 <= n < 2**64
    if n == 1:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    while d % 2 == 0:
        d //= 2
    for base in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if base % n == 0:
            continue
        y = pow(base, d, n)
        power = d
        while power < n - 1 and y not in (1, n - 1):
            y = y * y % n
            power *= 2
        if y != n - 1 and power != d:
            return False
    return True


@lru_cache(150000)
def inverses(k, primes):
    if k == 1:
        return (1, 2)
    if not primes:
        return (2*k,) if k & (k-1) == 0 else ()
    p, *rest = primes
    rest = tuple(q for q in rest if k % (q-1) == 0)
    values = list(inverses(k, rest))
    factor = p
    cost = p - 1
    while k % cost == 0:
        rem = k // cost
        possible = tuple(q for q in rest if rem % (q-1) == 0)
        values.extend(factor*x for x in inverses(rem, possible))
        factor *= p
        cost *= p
    return tuple(values)


def fiber(a, b, c, q):
    assert q > 5 and prime(q)
    k = 2**a * 3**b * 5**c * q
    assert k+1 < 2**64
    divisors = (2**i * 3**j * 5**l * m for i in range(1, a+1)
                for j in range(b+1) for l in range(c+1) for m in (1, q))
    primes = tuple(sorted((d+1 for d in divisors if prime(d+1)), reverse=True))
    return k, inverses(k, primes)


def compare_sieve():
    limit = 5000
    phi = list(range(6*limit + 1))
    for p in range(2, len(phi)):
        if phi[p] == p:
            for j in range(p, len(phi), p):
                phi[j] -= phi[j] // p
    expected = [set() for _ in range(limit+1)]
    for x, k in enumerate(phi):
        if 1 <= k <= limit:
            expected[k].add(x)
    for k in range(1, limit+1):
        primes = tuple(d+1 for d in range(k, 1, -1)
                       if d % 2 == 0 and k % d == 0 and prime(d+1))
        xs = inverses(k, primes)
        assert len(xs) == len(set(xs)) and set(xs) == expected[k]
    print('Inverse enumeration matched the sieve for k = 1 through 5000.')


def experiment(mode):
    rng = Random(297475)
    shapes = [(4,1,0), (5,1,0), (4,0,1), (4,2,0), (5,0,1), (6,0,0),
              (4,0,0), (7,0,0), (5,0,0), (8,0,0), (9,0,0), (10,0,0)]
    tested = set()
    hits = set()
    gap = set()
    for _ in range(12000):
        if mode == 'targeted':
            a, b, c = rng.choice(shapes)
            q = rng.randrange(1000000007, 1000000000000) | 1
            # Favors the odd preimage 15*(k/8 + 1).
            while not (prime(q) and prime(2**(a-3)*3**b*5**c*q+1)):
                q += 2
        elif mode == 'obstruction':
            # Force 36*q or 100*q into the fiber by taking q prime with
            # q-1 twice a prime. The final argument to fiber is (q-1)/2.
            a, b, c = rng.choice([(3,1,0), (4,0,1)])
            q = rng.randrange(1000000007, 1000000000000) | 1
            while not (prime(q) and prime(2*q+1)):
                q += 2
        else:
            a, b, c = rng.randrange(3,14), rng.randrange(8), rng.randrange(4)
            q = rng.randrange(10007,1200000) | 1
            while not prime(q):
                q += 2
        k, xs = fiber(a,b,c,q)
        tested.add(k)
        if mode == 'obstruction':
            assert (36 if b else 100) * (2*q+1) in xs
        if not xs or max(xs) != 2*min(xs):
            continue
        hits.add(k)
        u = min(xs)
        if len(xs) > 2 and (len(xs)%2 == 0 or (u%5 == 0 and len(xs)%4 != 1)):
            raise ValueError((k, sorted(xs)))
        def has(d):
            return any(x%d == 0 for x in xs)
        if has(36) or (has(30) and (u%3 or u%9 == 0 or (u%5 == 0 and has(100) and has(330)))):
            gap.add(k)
    print(mode, 'distinct', len(tested), 'qualifying', len(hits),
          'largest qualifying', max(hits, default=None), 'residual', len(gap), flush=True)


if __name__ == '__main__':
    compare_sieve()
    for mode in ('targeted', 'obstruction', 'mixed'):
        experiment(mode)
