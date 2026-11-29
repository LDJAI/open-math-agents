"""Enumerate ordered D(-1) triples by integral Pell recurrences. Python 3 + SymPy."""
import argparse
from math import isqrt
from sympy.ntheory.residue_ntheory import sqrt_mod

def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n

def neighbors(limit):
    adj = [set() for _ in range(limit + 1)]
    adj[1].add(1)
    for a in range(1, limit + 1):
        roots = [0] if a == 1 else sqrt_mod(-1, a, all_roots=True)
        stop = isqrt(a * limit - 1)
        for residue in roots:
            r = residue + ((a - residue + a - 1) // a) * a
            for root in range(r, stop + 1, a):
                b = (root * root + 1) // a
                if a < b:
                    adj[a].add(b)
                    adj[b].add(a)
    return adj

def extensions(a, b, seeds, cap):
    r = isqrt(a*b - 1)
    unit = 2*a*b - 1
    seen = set()
    for seed in seeds:
        if seed > b:
            continue
        s0, t0 = isqrt(a*seed - 1), isqrt(b*seed - 1)
        for sign in (-1, 1):
            s, t = s0, sign*t0
            while True:
                s, t = unit*s + 2*a*r*t, 2*b*r*s + unit*t
                c = (s*s + 1) // a
                if c > cap or c <= b or c in seen:
                    break
                seen.add(c)
                yield c

def run(limit, cap):
    adj = neighbors(limit)
    pairs = irregular = regular = four = five = six = 0
    for a in range(2, limit):
        for b in adj[a]:
            if b <= a:
                continue
            pairs += 1
            r = isqrt(a*b-1)
            for c in extensions(a, b, adj[a] & adj[b], cap):
                if c == a+b+2*r:
                    regular += 1
                    continue
                irregular += 1
                count = sum(is_square(n) for n in (a*b-a-b+c, b*c-b-c+a, c*a-c-a+b))
                four += count >= 1
                five += count >= 2
                if count == 3:
                    six += 1
                    print('Candidate:', a,b,c,flush=True)
    print(dict(b_max=limit,c_max=cap,pairs=pairs,regular=regular,irregular=irregular,
               irregular_at_least_four=four,irregular_at_least_five=five,irregular_all_six=six))
if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--b',type=int,default=10000)
    p.add_argument('--c',type=int,default=10**40)
    args = p.parse_args()
    run(args.b,args.c)
