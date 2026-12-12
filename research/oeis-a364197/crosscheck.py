"""Compare with De Vlieger's table and verify the first 10 million updates independently."""
import sys
from array import array
from pathlib import Path
from hashlib import sha256
source=Path(sys.argv[1]).read_bytes()
assert sha256(source).hexdigest() == 'b91ea955ad7e7d6496e8064c767ea0835e9a39eb335338211efda51fe3965790'
seq = array('I',[0])
records=[]
last=peak=0
for n in range(10**7):
    k=seq[-1]
    address=abs(n-k*k)
    value=seq[address]+1
    if value>peak:
        assert value==peak+1
        records.append((value,n+1,k,address-last,n+1-last))
        last=n+1
        peak=value
    seq.append(value)
reference=[tuple(map(int,s.split())) for s in source.splitlines() if s.strip() and not s.startswith(b'#')]
assert len(reference)==10001
assert all(i==j and seq[j]==v for j,(i,v) in enumerate(reference))
front=[tuple(map(int,s.split())) for s in Path('front.txt').read_text().splitlines()]
assert records==[r for r in front if r[1]<=10**7]
assert all(k==i+1 and 0<k-x<=10 and g==1+x*x+lag for i,(k,n,x,lag,g) in enumerate(front))
print('All 10,001 published terms matched. Independent prefix matched',len(records),'records.')
print('Record count',len(front),'max record jump',max(k-x for k,_,x,_,_ in front))

# Stress test for an induction which forgets the initial conditions.
# This part is intentionally a different sequence, never a disproof of A364197.
other=array('I',seq[:11])
other[10]=2
peak=max(other)
for n in range(10,5000000):
    k=other[-1]
    address=abs(n-k*k)
    y=other[address]+1
    if y>peak and y-k>10:
        print('Changed seed only. First jump into a record larger than 10 at index',n+1,'from',k,'to',y)
        break
    peak=max(peak,y)
    other.append(y)
else:
    raise AssertionError('Expected a failed invariant for the changed seed')
