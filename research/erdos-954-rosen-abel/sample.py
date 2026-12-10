"""Rigorous dyadic bounds for the centered Abel sum. Python standard library."""
from array import array
from math import isqrt
from sys import argv

limit = int(argv[1]) if len(argv) > 1 else 2**25
unit = 2**96
digits = 10**8


def rosen_terms(bound):
    pending = array("I", [0]) * (bound + 1)
    terms = [0]
    count = 0
    for n in range(1, bound + 1):
        count += pending[n]
        if count < n:
            assert count == n - 1
            terms.append(n)
            count += 1  # The new pair (0,n) contributes immediately.
            for i in range(1, len(terms)):
                total = n + terms[i]
                if total > bound:
                    break
                pending[total] += 1
    return terms


def updiv(value, divisor):
    return -(-value // divisor)


def multiply(x, y):
    return x[0] * y[0] // unit, updiv(x[1] * y[1], unit)


def enclose(scale, terms):
    # Coefficients are nonnegative. Intervals encode integer multiples of 2^-96.
    q = unit * (scale - 1) // scale
    assert unit % scale == 0
    powers = [(q, q)]
    for _ in range((limit + 1).bit_length() - 1):
        powers.append(multiply(powers[-1], powers[-1]))

    def power(n):
        interval = unit, unit
        while n:
            bit = n & -n
            interval = multiply(interval, powers[bit.bit_length() - 1])
            n -= bit
        return interval

    lo = hi = 0
    for a in terms:
        lower, upper = power(a)
        lo += lower
        hi += upper
    # Distinct integer exponents bound the tail by q^(limit+1)/(1-q).
    hi += scale * power(limit + 1)[1]
    root = isqrt(2 * scale * unit**2)
    return (lo - root - 1) * digits // unit, updiv((hi - root) * digits, unit)


def decimal(n):
    sign = "-" if n < 0 else ""
    whole, part = divmod(abs(n), digits)
    return f"{sign}{whole}.{part:08d}"


if __name__ == "__main__":
    if len(argv) > 2:
        with open(argv[2]) as source:
            terms = [int(line) for line in source]
        check = min(limit, 2**25)
        assert [a for a in terms if a <= check] == rosen_terms(check)
    else:
        terms = rosen_terms(limit)
    assert terms[:12] == [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53]
    print("last integer scanned =", limit, "| number of Rosen terms including 0 =", len(terms))
    print("M | rigorous lower and upper bounds for F(1-1/M) - sqrt(2M)")
    scale = 32
    while 32 * scale <= limit:
        lo, hi = enclose(scale, terms)
        print(scale, decimal(lo), decimal(hi))
        scale *= 2
