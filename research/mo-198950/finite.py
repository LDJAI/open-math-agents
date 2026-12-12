"""Independent finite test. A line with k >= 2 consumes C(k,2) pair slots.
For n<=5 use a DP over bitmasks of consumed pairs. No heuristic search.
"""
from itertools import combinations
for n in range(1,6):
    pairs=list(combinations(range(n),2))
    dp={0:0}
    for mask in range(1<<n):
        resource=sum(1<<k for k,(i,j) in enumerate(pairs)
                     if (mask>>i)&1 and (mask>>j)&1)
        for used,v in list(dp.items()):
            if not used & resource:
                dp[used|resource]=max(v+1,dp.get(used|resource,0))
    m=max(dp.values())
    assert m==1+n+len(pairs)
    print(n,m,2**n)
