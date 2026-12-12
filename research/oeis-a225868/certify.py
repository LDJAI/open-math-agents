"""Generate a factored test case and recursive Lucas certificates. Use Python 3 + SymPy."""
import json
from sympy import factorint
q = 18879466321
m = q**3 - 2
cert = {}
def factor(n):
    ans = {int(p): int(e) for p,e in factorint(n).items()}
    for p in ans:
        prove(p)
    return ans
def prove(p):
    if p == 2 or p in cert:
        return
    f = factor(p-1)
    for a in range(2,100000):
        if pow(a,p-1,p)==1 and all(pow(a,(p-1)//r,p)!=1 for r in f):
            cert[p] = [a,f]
            return
    raise ValueError(p)
for p in [q,m,(q+1)//2,q*q-q+1,(q+2)//3,(q-1)**2//3+1]:
    prove(p)
shifts = {k:factor(m+k) for k in range(2,12)}
with open('certificate.json','w') as fp:
    json.dump([q,shifts,cert],fp,sort_keys=True,indent=1)
    fp.write('\n')
