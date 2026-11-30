"""Finite certificate for the proposed all-parameter V(6,b) proof.

Run with Python 3. Integer bit r represents column r of a row of width b.
The manuscript explains why the boundary checks extend every large base
representative to all widths obtained by inserting 192 more columns.
"""
from math import gcd

PERIOD = 192
BASE = 2304
CUT = 1344
ROWS = 66
ANCHOR_ROWS = 64
ANCHOR_RADIUS = 24
LAST_SUM_ROW = 112
WINDOWS = ((0, 25), (25, 56))
MAX_ROUNDS = 200


def companion(b):
    bits = bytearray(ROWS * b)
    bits[0] = 1
    for i in range(1, len(bits)):
        total = (bits[i-3] if i >= 3 else 0) + (bits[i-b] if i >= b else 0)
        if i >= 2*b+3:
            total += bits[i-2*b-3]
        bits[i] = total == 1
    packed = bytearray((len(bits)+7)//8)
    for i, bit in enumerate(bits):
        packed[i//8] |= bit << (i%8)
    return int.from_bytes(packed, 'little')


def repeated_boundary(rows, margin):
    """The neighborhoods of both ends of the repeated block coincide."""
    mask = (1 << (2*margin+1))-1
    return all(((r ^ (r >> PERIOD)) >> (CUT-margin)) & mask == 0 for r in rows)


def split_rows(word, width, count):
    mask = (1 << width)-1
    return [(word >> (j*width)) & mask for j in range(count)]


def window(b, word, left, right, pump):
    width = (right-left)*b
    available = (1 << (width-(2*b+3))) - 1
    marks = (word >> (left*b)) & ((1 << width)-1)
    full = (1 << b)-1
    for round_number in range(MAX_ROUNDS+1):
        rows = split_rows(marks, b, right-left)
        if any(a == c == d == full for a,c,d in zip(rows,rows[1:],rows[2:])):
            return round_number
        if pump:
            assert repeated_boundary(rows, 3), ('closure seam', b, left, round_number)
        # Bring all four components of an edge to its base coordinate.
        a, c, d, e = marks, marks >> 3, marks >> b, marks >> (2*b+3)
        marks |= (available & c & d & e)
        marks |= (available & a & d & e) << 3
        marks |= (available & a & c & e) << b
        marks |= (available & a & c & d) << (2*b+3)
    raise AssertionError(('no fully forced triple of rows', b, left))


def bounded_sums(b, rows):
    rad = min(ANCHOR_RADIUS, (b-1)//2)
    anchors = [(k,c) for k in range(ANCHOR_ROWS) for c in range(-rad,rad+1)
               if 0 <= k*b+c < ANCHOR_ROWS*b and rows[(k*b+c)//b] >> ((k*b+c)%b) & 1]
    full = (1 << b)-1
    # Three distinct anchors give at least two unordered pairs. Away from
    # either row boundary, the sum of two permitted anchors cannot equal s.
    interior = ((1 << max(0,b-2*rad))-1) & ~((1 << (2*rad+1))-1)
    for t in range(2, LAST_SUM_ROW+1):
        once = twice = thrice = 0
        for k,c in anchors:
            j = t-k
            if not 0 <= j < ANCHOR_ROWS:
                continue
            if c > 0:
                previous = rows[j-1] if j else 0
                partners = ((rows[j] << b) | previous) >> (b-c)
            else:
                partners = ((rows[j+1] << b) | rows[j]) >> (-c)
            partners &= full
            thrice |= twice & partners
            twice |= once & partners
            once |= partners
            if thrice == full:
                break
        remaining = full ^ (thrice | (twice & interior))
        while remaining:
            lowest = remaining & -remaining
            r = lowest.bit_length()-1
            remaining ^= lowest
            s = t*b+r
            if s == 2*b+3:
                assert rows[0] >> 3 & 1 and rows[2] & 1
                continue
            witnesses = set()
            for k,c in anchors:
                i = k*b+c
                v = s-i
                if 0 <= v < ANCHOR_ROWS*b and rows[v//b] >> (v%b) & 1:
                    witnesses.add(min(i,v))
                if len(witnesses) >= 2:
                    break
            assert len(witnesses) >= 2, ('sum coverage',b,t,r)


def check(b):
    assert b > 12 and gcd(b,6) == 1
    word = companion(b)
    rows = split_rows(word,b,ROWS)
    pump = b >= BASE
    if pump:
        assert 2*ANCHOR_RADIUS < CUT and CUT+PERIOD+2*ANCHOR_RADIUS < b
        assert repeated_boundary(rows, ANCHOR_RADIUS), ('companion seam',b)
    bounded_sums(b,rows)
    return [window(b,word,l,r,pump) for l,r in WINDOWS]


if __name__ == '__main__':
    small = large = 0
    maximum = [0,0]
    for b in range(13,BASE+PERIOD):
        if gcd(b,6) != 1:
            continue
        ns = check(b)
        maximum = [max(x,y) for x,y in zip(maximum,ns)]
        small += b < BASE
        large += b >= BASE
    print(f'{small} small starters and {large} periodic representatives passed.')
    print('Maximum forcing rounds in the two windows:', *maximum)
