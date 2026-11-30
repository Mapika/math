"""Prepare a ranked multiplier-orbit certificate for four cyclic sign words.

Run with a word length and four integer masks in decimal or hexadecimal.
The output supports both the ranked and the orbit-list Lean certificates.
"""
import argparse
from math import gcd


def certificate(n, masks):
    """Choose a common multiplier with the fewest nonzero shift orbits."""
    if n <= 1 or len(masks) != 4 or any(m < 0 or m.bit_length() > n for m in masks):
        raise ValueError("Expected four nonnegative masks of the specified length, n > 1")
    labels = [tuple((m >> s) & 1 for m in masks) for s in range(n)]
    best = None
    for g in range(1, n):
        if gcd(g, n) != 1 or any(labels[g*s % n] != labels[s] for s in range(n)):
            continue
        ranks = [0] + [None] * (n-1)
        representatives = []
        for s in range(1, n):
            if ranks[s] is not None:
                continue
            representatives.append(s)
            cycle = [s]
            t = g*s % n
            while t != s:
                cycle.append(t)
                t = g*t % n
            ranks[s] = 0
            for distance, t in enumerate(reversed(cycle[1:]), start=1):
                ranks[t] = distance
        if best is None or len(representatives) < len(best[0]):
            best = representatives, g, ranks
    representatives, g, ranks = best
    assert all(ranks[g*s % n] < rank for s, rank in enumerate(ranks) if rank)
    width = max(1, max(ranks).bit_length())
    packed = sum(r << (width*s) for s, r in enumerate(ranks))
    return g, pow(g, -1, n), width, packed, representatives


def orbit_cover(n, multiplier, representatives):
    """Return the compact certificate for four_autocorr_of_cover."""
    result = []
    for representative in representatives:
        period = 1
        shift = multiplier * representative % n
        while shift != representative:
            period += 1
            shift = multiplier * shift % n
        result.append((representative, period))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("masks", nargs=4, type=lambda s: int(s, 0))
    args = parser.parse_args()
    gen, inv, width, ranks, reps = certificate(args.n, args.masks)
    print(f"{gen} {inv} {width} {ranks:#x}")
    print(f"{len(reps)} nonzero orbits: {orbit_cover(args.n, gen, reps)}")
