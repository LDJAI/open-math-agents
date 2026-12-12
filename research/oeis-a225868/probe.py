from collections import Counter

def divisors(n):
    # Full trial division unnecessary. Every unsplit cofactor can be used whole.
    d = [1]
    for p in range(2,15001):
        if p*p > n:
            break
        if n % p:
            continue
        b = d[:]
        t = 1
        while n % p == 0:
            n //= p
            t *= p
            d.extend(a*t for a in b)
    if n > 1:
        d += [a*n for a in d]
    return sorted(set(d))

def witness(m):
    for k in range(4,101):
        ds = [d for d in divisors(m+k) if d>1 and (m+d)%k==0]
        if len(ds)>=4:
            return [k]+ds[:4]
    return [0]

if __name__=='__main__':
    count=Counter()
    with open('evidence','w') as f:
        for line in open('survive'):
            s,q,m=map(int,line.split())
            assert q==60*s+1 and q**3==m+2
            k,*ds=witness(m)
            if k:
                assert 2<=k<=(m-2)//2 and k**5<(m+k)**2 and len(set(ds))==4
                assert all(d>1 and (m+k)%d==0 and (m+d)%k==0 for d in ds)
            count[k]+=1
            print(s,q,m,k,*ds,file=f,flush=True)
    print('Rows:',sum(count.values()),'unresolved:',count[0])
    print('Witness frequencies by shift:',sorted(count.items()))
