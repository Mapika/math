"""Count cubic Pisot root patterns exactly, with no numerical root evaluations."""

import argparse
from fractions import Fraction


def count(height):
    total = 0
    for c in range(-height, height + 1):
        s = max(1, abs(c))
        for b in range(-height, height + 1):
            maximum_a = min(height, -2 - b - c, b - c,
                            (-s**3 - b*s - c - 1) // (s*s))
            total += max(0, maximum_a + height + 1)
    return total


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('heights', nargs='+', type=int)
    for h in parser.parse_args().heights:
        if h < 1:
            parser.error('heights must be positive')
        n = count(h)
        print(h, n, Fraction(n, (2*h + 1)**3))
