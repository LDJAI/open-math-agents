"""Finite search for A291712. Python 3. Does not prove the conjecture."""
from collections import defaultdict

used = defaultdict(set)
last = {}
a = []
first = {}
prev = 0
for i in range(150000):
    j = 1
    while j in used[prev] or last.get(j, -1) == i % 2:
        j += 1
    if i:
        assert (prev, j) not in first
        used[prev].add(j)
        first[prev, j] = i  # one-based pair start
    last[j] = i % 2
    a.append(j)
    prev = j

print("distinct pairs", len(first))
for d in [40, 100, 200, 300]:
    square = [(x, y) for x in range(1,d+1) for y in range(1,d+1)]
    print(d, "missing", sum(p not in first for p in square),
          "latest seen", max((first[p], p) for p in square if p in first))

# Disjoint windows between consecutive x's. Greedily retain earliest end.
where = defaultdict(list)
for i, x in enumerate(a):
    where[x].append(i)
from bisect import bisect_right
for d in [40, 100, 200]:
    passed = total = 0
    for x in range(1, d+1):
        for y in range(2, d+1):
            if x == y:
                continue
            total += 1
            count, end = 0, -1
            for l, r in zip(where[x], where[x][1:]):
                if l <= end:
                    continue
                assert l % 2 != r % 2
                if bisect_right(where[y], l) == bisect_right(where[y], r):
                    count += 1
                    end = r
                    if count == y:
                        passed += 1
                        break
    print(d, "window certificates", passed, "of", total)
