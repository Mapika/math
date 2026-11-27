"""Exact two-basis certificates for the polar sign-hull test at depth two.

polar_certificate(Q) takes a square rational orthogonal matrix, of width >= 3.
A positive label i denotes row i of I+Q and a negative label -i denotes row i
of I-Q, with rows numbered from one. validate_certificate(Q, result) checks a
returned partition or obstruction without replaying matroid partition.

The decision algorithm requires SymPy. The small sign-hull comparison also uses
Z3. From the repository root run
uv run --no-project --python 3.12 --with sympy==1.14.0 --with z3-solver==5.4.1.0 python examples/thermal_polar_certificates.py
"""

from collections import deque
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import gcd, lcm
from random import Random

from sympy import Matrix, diag, eye, ones


@dataclass(frozen=True)
class BasisPartition:
    first: tuple[int, ...]
    second: tuple[int, ...]


@dataclass(frozen=True)
class RankObstruction:
    rows: tuple[int, ...]


def signed_rows(q):
    q = Matrix(q)
    d = q.rows
    if q.cols != d or d < 3:
        raise ValueError("expected a square matrix of width at least three")
    if any(entry.is_Rational is not True for entry in q):
        raise ValueError("entries must be exact rational numbers")
    identity = eye(d)
    if q.T * q != identity:
        raise ValueError("the matrix must be orthogonal")
    return (identity + q).col_join(identity - q)


def exchange_table(rows, independent):
    """For every row return None if it increases rank, else its circuit neighbors."""
    indices = sorted(independent)
    k = len(indices)
    if not k:
        return [None if any(row) else () for row in rows.tolist()]
    d = rows.cols
    basis = rows[indices, :]
    # Right-hand columns record the original-row coefficients of the reduced basis.
    reduced, pivots = basis.row_join(eye(k)).rref()
    assert all(p < d for p in pivots)
    expansion = rows[:, list(pivots)] * reduced
    table = []
    for i in range(rows.rows):
        if k < d and any(rows[i, j] != expansion[i, j] for j in range(d)):
            table.append(None)
        else:
            table.append(tuple(v for j, v in enumerate(indices) if expansion[i, d+j]))
    return table


def two_independent_sets(rows):
    """Edmonds augmentation on row indices, with a reachable-set dual certificate."""
    parts = [set(), set()]
    tables = [None, None]
    for new in range(rows.rows):
        parent = {new: None}
        queue = deque([new])
        finish = None
        while queue and finish is None:
            u = queue.popleft()
            for color, part in enumerate(parts):
                if u in part:
                    continue
                if tables[color] is None:
                    tables[color] = exchange_table(rows, part)
                circuit = tables[color][u]
                if circuit is None:
                    finish = (u, color)
                    break
                for v in circuit:
                    if v not in parent:
                        parent[v] = (u, color)
                        queue.append(v)
        if finish is None:
            # For each color, its reachable rows span all reachable rows.
            # Exactly one reachable row is still uncolored.
            return None, tuple(sorted(parent))

        u, color = finish
        while True:
            parts[color].add(u)
            tables[color] = None
            if parent[u] is None:
                break
            prev, old_color = parent[u]
            parts[old_color].remove(u)
            tables[old_color] = None
            u, color = prev, old_color
    return parts, None


def polar_certificate(q):
    rows = signed_rows(q)
    d = rows.cols

    def labels(indices):
        return tuple(i+1 if i < d else -(i-d+1) for i in sorted(indices))

    parts, failed = two_independent_sets(rows)
    if failed is not None:
        return RankObstruction(labels(failed))
    return BasisPartition(labels(parts[0]), labels(parts[1]))


def integer_rank(matrix):
    """Independent fraction-free Gaussian elimination with primitive integer rows."""
    data = []
    for row in matrix.tolist():
        denominator = lcm(*(int(x.q) for x in row))
        data.append([int(x*denominator) for x in row])
    rank = 0
    for j in range(matrix.cols):
        pivot = next((i for i in range(rank, len(data)) if data[i][j]), None)
        if pivot is None:
            continue
        data[rank], data[pivot] = data[pivot], data[rank]
        for i in range(rank+1, len(data)):
            a, b = data[rank][j], data[i][j]
            if b:
                divisor = gcd(a, b)
                data[i] = [(a//divisor)*x - (b//divisor)*y
                           for x, y in zip(data[i], data[rank])]
                content = gcd(*data[i])
                if content > 1:
                    data[i] = [x//content for x in data[i]]
        rank += 1
    return rank


def validate_certificate(q, certificate):
    rows = signed_rows(q)
    d = rows.cols
    valid_labels = set(range(1, d+1)) | set(range(-d, 0))

    def rank(labels):
        indices = [v-1 if v > 0 else d-v-1 for v in labels]
        return integer_rank(rows[indices, :])

    if isinstance(certificate, RankObstruction):
        labels = certificate.rows
        return (len(labels) == len(set(labels)) and set(labels) <= valid_labels
                and 2*rank(labels) < len(labels))
    if isinstance(certificate, BasisPartition):
        a, b = certificate.first, certificate.second
        return len(a) == len(b) == d and set(a+b) == valid_labels and rank(a) == rank(b) == d
    return False


def exact_sign_hull(q):
    """Exponential reference method: direct sign determinants, then exact rational LP."""
    from z3 import Real, SolverFor, Sum, sat, unsat

    d = q.rows
    signs = []
    for e in product((-1, 1), repeat=d):
        weight = (eye(d) + diag(*e)*q).det(method="bareiss")
        assert weight >= 0
        if weight:
            signs.append(e)
    weights = [Real(f"w{i}") for i in range(len(signs))]
    lp = SolverFor("QF_LRA")
    lp.add(*(w >= 0 for w in weights), Sum(weights) == 1)
    for j in range(d):
        lp.add(Sum([w*e[j] for e, w in zip(signs, weights)]) == 0)
    result = lp.check()
    assert result in (sat, unsat)
    return result == sat, signs


def check(q, expected=None, enumerate_signs=True):
    cert = polar_certificate(q)
    assert validate_certificate(q, cert), cert
    yes = isinstance(cert, BasisPartition)
    if expected is not None:
        assert yes == expected
    if enumerate_signs:
        direct, signs = exact_sign_hull(q)
        assert yes == direct, (q, cert)
        return signs
    return None


def fixed_cases():
    # For odd width a sign vector and its negative have opposite parity.
    cycle = eye(3)[[1, 2, 0], :]
    for q in (cycle, diag(-1, 1, 1)*cycle):
        positive = check(q, True)
        assert not any(tuple(-x for x in e) in positive for e in positive)
    triangle = 2*ones(3)/3-eye(3)
    for q in (triangle, diag(-1, 1, 1)*triangle):
        assert all(abs(q[i, i]) < 1 for i in range(3))
        check(q, False)
    check(eye(3), False)
    assert not validate_certificate(cycle, RankObstruction((1, 1, 1)))
    assert not validate_certificate(cycle, BasisPartition((1, 2, 3), (1, 2, 3)))

    # Six two-minus signs average to zero in a proper face. All-plus lies outside it.
    skew = Matrix(4, 4, lambda i, j: j-i)
    q = (eye(4)-skew)*(eye(4)+skew).inv()
    support = check(q, True)
    assert sorted(sum(e) for e in support) == [0]*6+[4]
    check(diag(-1, 1, 1, 1)*q, True)
    print("Both parities, odd width without antipodal signs, a proper face and mixed failures passed.")


def more_matrices():
    comparisons = 0
    for perm in permutations(range(3)):
        for e in product((-1, 1), repeat=3):
            check(diag(*e)*eye(3)[list(perm), :])
            comparisons += 1
    rng = Random(27092)
    for d in (3, 4, 5, 6):
        for count in (1, 2, 3, 4):
            q = eye(d)
            for _ in range(count):
                axis = Matrix([rng.choice((-2, -1, 1, 2)) for _ in range(d)])
                q = (eye(d)-2*axis*axis.T/axis.dot(axis))*q
            check(q)
            comparisons += 1
    print(f"Exact sign enumeration and LP agreed on {comparisons} additional rational matrices.")

    # A dense rational orthogonal matrix with 2^25 candidate sign vectors.
    d = 25
    shift = eye(d)[list(range(1, d))+[0], :]
    q = (eye(d)-2*ones(d)/d)*shift
    check(q, True, enumerate_signs=False)
    large_obstruction = polar_certificate(eye(d)-2*ones(d)/d)
    assert isinstance(large_obstruction, RankObstruction)
    assert validate_certificate(eye(d)-2*ones(d)/d, large_obstruction)
    print("Width 25 returned and verified positive and negative certificates without sign enumeration.")


def check_exchange_search():
    # Test the partition algorithm on unrelated vector matroids with parallel rows and loops.
    rng = Random(241)
    for d in (2, 3, 4):
        for _ in range(25):
            rows = Matrix(2*d, d, [rng.choice((0, 0, 0, 1, -1)) for _ in range(2*d*d)])
            parts, failed = two_independent_sets(rows)
            indices = set(range(2*d))
            possible = any(integer_rank(rows[list(a), :]) == d
                           and integer_rank(rows[sorted(indices.difference(a)), :]) == d
                           for a in combinations(range(2*d), d) if 0 in a)
            assert possible == (parts is not None)
            if failed is not None:
                assert 2*integer_rank(rows[list(failed), :]) < len(failed)
            else:
                assert all(integer_rank(rows[sorted(part), :]) == d for part in parts)
    print("Brute-force basis pairs agreed on 75 additional vector matroids.")


if __name__ == "__main__":
    fixed_cases()
    check_exchange_search()
    more_matrices()
