"""Small counterexample to restricting the exchange test to optimal chains."""
from math import gcd
from itertools import chain

def optima(nums, phi):
    # For every endpoint, keep ALL longest paths to that endpoint.
    rows = {0: [()]}
    for n in nums:
        prev = [m for m in rows if phi[m] <= phi[n]]
        k = max(len(rows[m][0]) for m in prev)
        rows[n] = [t + (n,) for m in prev if len(rows[m][0]) == k for t in rows[m]]
    best = max(len(row[0]) for row in rows.values())
    return list(chain.from_iterable(row for row in rows.values() if len(row[0]) == best))

N = 75
phi = [sum(gcd(i, n) == 1 for i in range(1, n + 1)) for n in range(N + 1)]
nums = range(1, N + 1)
primes = [p for p in nums if p > 3 and phi[p] == p - 1]
C = optima(nums, phi)
S = optima([n for n in nums if phi[n] != n - 1], phi)
positions = [3, 4, 6, 7, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
assert len(C[0]) == 29 and len(S[0]) == 26 and len(S) == 30
assert len(set(positions)) == len(positions) == len(primes)
for p, j in zip(primes, positions):
    possible = sorted(set(s[j-1] for s in S))
    assert all(p < m and phi[m] < p-1 for m in possible)
    print(p, j, possible)
print("All 30 nonprime optima admit a full matching, yet the gap is 3.")
