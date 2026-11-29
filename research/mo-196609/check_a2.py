"""Independently sample the a=2 family through the stated exhaustive rectangular bounds using exact integer arithmetic."""
from math import isqrt
from search import extensions, is_square

def run():
    cap = 10**800
    seed_count = regular = irregular = 0
    for r in range(3, 10000, 2):
        b = (r*r+1)//2
        seeds = set()
        for s0 in range(1, r+1, 2):
            c0 = (s0*s0+1)//2
            if is_square(b*c0-1):
                seeds.add(c0)
        seed_count += len(seeds)
        for c in extensions(2, b, seeds, cap):
            if c == 2+b+2*r:
                regular += 1
                continue
            irregular += 1
            if is_square(b+c-2) and is_square(b*c-b-c+2):
                raise ArithmeticError(('counterexample',2,b,c))
    print(f'{seed_count} seeds, {regular} regular and {irregular} irregular extensions, zero counterexamples.')

if __name__ == '__main__':
    run()
