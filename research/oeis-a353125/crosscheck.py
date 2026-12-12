"""Compare the independently computed sparse prefix counts with the proposed envelope."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
limit = 10000
part = [1]+[0]*limit
for p in range(2,limit+1):
    if all(p%d for d in range(2,isqrt(p)+1)):
        for n in range(p,limit+1):
            part[n] += part[n-p]

@lru_cache(None)
def capacity(n):
    if n == 3:
        return 0
    return part[n] + int(n == 2) + sum(
        capacity(d) >= n//d for d in range(2,n//2+1) if n%d == 0)

matches = []
for line in Path('counts').read_text().splitlines():
    n,seen = map(int,line.split())
    assert seen <= capacity(n)
    if n >= 4 and any(n%d == 0 for d in range(2,isqrt(n)+1)) and capacity(n) == part[n]:
        matches.append(n)
assert matches == [6,9,15,25,35,49,77,121,143,169]
print('All prefix counts through 10000 respect the bounds. The ten predicted exceptions agree.')
