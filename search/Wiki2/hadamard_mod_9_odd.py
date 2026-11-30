"""Replay the cyclic design and the finite congruences in the modulus-nine proof."""

from collections import Counter


def main():
    size = 1333
    support = set()
    for start in (2, 3, 5, 29, 31):
        orbit = {start}
        point = 9 * start % size
        while point != start:
            assert point not in orbit
            orbit.add(point)
            point = 9 * point % size
        assert orbit.isdisjoint(support)
        support.update(orbit)

    intersections = Counter(
        sum((x + shift) % size in support for x in support)
        for shift in range(1, size)
    )
    assert len(support) == 441
    assert intersections == {140: 882, 149: 420, 266: 30}
    assert (size - 2 * len(support)) % 9 == 1
    assert all((size - 4 * (len(support) - n)) % 9 == 3 for n in intersections)

    # Both the residue modulo nine and the solved coefficient modulo thirteen
    # repeat after 117. The bound pays for all twelve subtractions.
    for n in range(15984, 15984 + 117):
        if n % 9 == 7:
            steps = 11 * n % 13
            base, rem = divmod(n - 1332 * steps, 13)
            assert not rem and base % 9 == 4 and base > 0
    print(f"{len(support)} negative positions; difference histogram {dict(sorted(intersections.items()))}")
    print("All 117 residue representatives pass the bounded descent.")


if __name__ == "__main__":
    main()
