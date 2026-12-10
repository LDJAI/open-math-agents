"""Check the necessary-condition table A353795 against the exact A353794 conjecture."""

from functools import cache
from math import prod
from pathlib import Path
import sys
from sympy import factorint, nextprime, prevprime


@cache
def transform(number):
    return prod(
        ((prime - 1) * (prevprime(prime) if prime > 2 else 1)) ** exponent
        for prime, exponent in factorint(number).items()
    )


def values(number):
    numerator = denominator = 1
    for prime, exponent in factorint(number).items():
        following = nextprime(prime)
        geometric_sum = (following ** (exponent + 1) - 1) // (following - 1)
        numerator *= transform(geometric_sum)
        denominator *= (prime * (following - 1)) ** exponent
    return numerator, denominator


def main(path):
    rows = [
        tuple(map(int, line.split()))
        for line in path.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]
    assert len(rows) == 2608
    for expected_index, (index, number) in enumerate(rows, 1):
        assert index == expected_index
        numerator, denominator = values(number)
        assert numerator % number == 0
        if number > 1 and numerator % denominator == 0:
            print(f"Counterexample at {number}")
            return
    print(f"Checked {len(rows)} listed inputs. Only 1 passes the full divisibility test.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
