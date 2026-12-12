"""Exhaustive check of all starts through the specified mask, with a separate successor relaxation."""
def direct(k):
    a=[0]
    seen={0}
    while a[-2:-1]!=[(1<<k)-1]:
        x=a[-1]
        y=1
        while y in seen or x&y:y+=1
        seen.add(y)
        a.append(y)
    return a

def relaxed(k):
    # An injective, disjoint assignment increasing along strict submask inclusions.
    # Its terminal quotient is only k-1. It need not be a greedy trajectory.
    N=1<<k
    R=[1]+[(x.bit_count()-1)*N + (N-1-x) for x in range(1,N)]
    assert len(set(R))==N and all(y>0 and not(x&y) for x,y in enumerate(R))
    assert all(R[x^(1<<i)]<R[x] for x in range(1,N) for i in range(k) if x>>i&1)
    assert R[-1]//N==k-1
    return R

if __name__=='__main__':
    a=direct(10)
    print('literal terminal triple',a[-3:])
    for k in range(3,19):relaxed(k)
    print('relaxation checked for k=3..18')
    for row in open('counts'):
        i,n,m,p,_=map(int,row.split())
        if i<=10:assert a[n-1:n+2]==[m<<i,(1<<i)-1,p<<i]
        assert i<=4 or max(m,p)>i
    print('prefix cross-check passed')
