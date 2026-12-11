"""Independent small-prefix check, starting from the literal definition.
Run ./simulate first, then python3 naive.py A258076-b.txt prefix.txt.
"""
from math import gcd
from pathlib import Path
import sys

def generate(n):
    a = [1, 2]
    used = {1, 2}
    lo = 3
    for i in range(2, n):
        j = lo
        change = i.bit_count() % 2 != (i-1).bit_count() % 2
        while j in used or (gcd(j, a[-1]) == 1) != change:
            j += 1
        a.append(j)
        used.add(j)
        while lo in used:
            lo += 1
    return a[:n]

if __name__ == '__main__':
    expected = [tuple(map(int, row.split())) for row in
                Path(sys.argv[1]).read_text().splitlines()
                if row.strip() and not row.startswith('#')]
    assert len(expected) == 5000
    fast = list(map(int, Path(sys.argv[2]).read_text().split()))
    assert len(fast) == 20000
    slow = generate(len(fast))
    assert list(enumerate(slow[:5000])) == expected
    assert fast == slow
    print("Direct gcd search matches all 5,000 b-file values and the first 20,000 sieve outputs.")
