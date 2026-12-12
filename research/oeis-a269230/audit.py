"""Check the shape of published values and replay the 22 flagged pairs."""
from pathlib import Path
import sys
from collections import Counter
from sympy import isprime
here=Path(__file__).resolve().parent
rows={int(i):s for line in Path(sys.argv[1]).read_text().splitlines() if line.strip() and line.strip()[0].isdigit() for i,s in [line.split()]}
def allowed(s,n):
    return s.count('0')==n and s[-1]!='0' and (len(s)==n+2 or (len(s)==n+3 and s[1]=='0'))
assert all(allowed(rows[n],n) for n in range(1,1001))
print(Counter(len(rows[n])-n for n in range(1,1001)))
cases=[tuple(map(int,line.split())) for line in (here/'screen.txt').read_text().splitlines()]
assert [x[0] for x in cases]==list(range(1001,2001))
count=0
for n,u,k,v in cases:
    if not u:
        assert k==-1 and v==0
        continue
    count+=1
    b,c=divmod(u,10)
    r=(10+b)*10**(n+1)+c
    a,d=divmod(v,10)
    assert 0<=k<=n
    q=(10**(n+2)+a*10**k+d if k else a*10**(n+1)+d)
    assert allowed(str(q),n) and q<11*10**(n+1)<=r
    assert isprime(q) and isprime(r)
print('Probable-prime pairs replayed:',count)
