"""Compare the direct definition with OEIS independently of bucket updates."""
from collections import Counter
from pathlib import Path

terms = []
counts = Counter()
for line in Path("table").read_text().splitlines():
    if not line or line.startswith("#"):
        continue
    t, y = map(int, line.split())
    assert t == len(terms)+1
    if not terms:
        x = 1
    else:
        k = counts[terms[-1]]
        x = sum(1 for z in terms if counts[z] == k)
    assert x == y, (t, x, y)
    terms.append(x)
    counts[x] += 1
assert len(terms) == 10000
print("Direct term-count comparison passed at all 10000 indices.")
