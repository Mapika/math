"""Check both cubic counts at every height up to 60 using two exact tests."""

from itertools import product


def three_signs(a, b, c):
    s = max(1, abs(c))
    return (1 + a + b + c < 0 and -1 + a - b + c < 0
            and ((s + a) * s + b) * s + c < 0)


def cayley_test(a, b, c):
    d0 = 1 + a + b + c
    d1 = 3 + a - b - 3 * c
    d2 = 3 - a - b + 3 * c
    d3 = 1 - a + b - c
    return d0 < 0 and d3 > 0 and (d2 >= 0 or d2 * d1 > d3 * d0)


def check(limit):
    shell = [0] * (limit + 1)
    irreducible_shell = [0] * (limit + 1)
    for a, b, c in product(range(-limit, limit + 1), repeat=3):
        accepted = cayley_test(a, b, c)
        assert accepted == three_signs(a, b, c), (a, b, c)
        if accepted:
            height = max(1, abs(a), abs(b), abs(c))
            shell[height] += 1
            if c:
                irreducible_shell[height] += 1

    total = irreducible = 0
    for h in range(1, limit + 1):
        total += shell[h]
        irreducible += irreducible_shell[h]
        assert 6 * total == 7*h**3 + 6*h**2 + 11*h, h
        assert 6 * irreducible == 7*h**3 + 11*h, h
    print(f"Checked heights 1 through {limit}: {total} accepted, {irreducible} irreducible at the largest height.")


if __name__ == "__main__":
    check(60)
