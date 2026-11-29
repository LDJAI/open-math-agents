"""Independent checks of the pair and extension enumeration on smaller bounds."""
from math import isqrt
from search import neighbors, extensions, is_square

adj = neighbors(400)
for a in range(1, 401):
    direct = {b for b in range(1, 401) if is_square(a*b-1)}
    assert adj[a] == direct
for a in range(2, 80):
    for b in adj[a]:
        if not a < b <= 80:
            continue
        generated = set(extensions(a, b, adj[a] & adj[b], 200000))
        direct = set()
        for s in range(isqrt(a*b-1), isqrt(a*200000-1)+1):
            c, remainder = divmod(s*s+1, a)
            if remainder == 0 and b < c <= 200000 and is_square(b*c-1):
                direct.add(c)
        assert generated == direct, (a,b,generated ^ direct)
print('All neighbor sets through 400 and all triples with b <= 80, c <= 200000 matched.')
