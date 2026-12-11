"""Independent small-prefix check using the original integer products."""
from math import factorial, isqrt, prod

def nonprime(x):
    return x == 1 or any(x % d == 0 for d in range(2, isqrt(x) + 1))

previous = []
numerator = denominator = 1
for x in range(1, 1000):
    if nonprime(x):
        denominator *= factorial(len(previous))
        numerator *= prod(y + x for y in previous)
        previous.append(x)
        assert numerator % denominator == 0, (len(previous), x)
        if len(previous) == 160:
            break
assert len(previous) == 160
print("Exact products divide for all 160 prefixes.")
