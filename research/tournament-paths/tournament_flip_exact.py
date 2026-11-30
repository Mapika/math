"""Exact polynomial certificate for the sharp Chen–Lin flip threshold.

Run with Python 3 and SymPy. All calculations use integer polynomial algebra.
"""

from functools import cache
from math import comb

import sympy as sp


a, d = sp.symbols("a d")
p = 2 / (1 + a)
q = 2 / (1 - a)
h = (1 - p*d) / a
g = (1 - d - d**2) / a
straight = 1 - p*d + (p*d)**2/2 - (p*d)**3/6
flip = 1 + q*d + (q*d)**2/2


def principal_minors(sign, lam):
    # Diagonals X,Y,V. The off-diagonals in order (12,13,23) are
    # J*sqrt(d*(a-d)), K*sqrt(d), L*sqrt(a-d).
    X = lam - 1 + (2*g - h)*d
    Y = lam - h*(a - d)
    V = lam*h - a
    J = g - h
    K = -lam*g - sign + sign*g*d
    L = sign*g*d
    det = (X*Y*V + 2*J*K*L*d*(a-d) - X*L**2*(a-d)
           - Y*K**2*d - V*J**2*d*(a-d))
    return V, Y*V-L**2*(a-d), det


@cache
def transformed_power(degree, exponent, lo, hi, denominator):
    """Coefficients of (lo+hi*x)^exponent * (denominator*(1+x))^(degree-exponent)."""
    coeff = []
    for k in range(degree+1):
        value = sum(comb(exponent, i) * lo**(exponent-i) * hi**i
                    * comb(degree-exponent, k-i)
                    for i in range(max(0, k-degree+exponent), min(k, exponent)+1))
        coeff.append(value * denominator**(degree-exponent))
    return coeff


def verify_positive(expr, denominator, d_power):
    # The prescribed positive denominator clears the rational function,
    # and the known zero at d=0 is removed exactly. Poly raises on a failure.
    poly = sp.Poly(sp.cancel(expr*denominator/d**d_power), a, d, domain=sp.ZZ)
    m, n = poly.degree(a), poly.degree(d)
    table = [[0]*(n+1) for _ in range(m+1)]
    for (i, j), weight in poly.terms():
        x = transformed_power(m, i, 4052, 4054, 10000)
        y = transformed_power(n, j, 0, 1, 3)
        for row, x_value in enumerate(x):
            for col, y_value in enumerate(y):
                table[row][col] += int(weight)*x_value*y_value
    if min(min(row) for row in table) <= 0:
        raise ArithmeticError("The polynomial has a nonpositive transformed coefficient.")
    print(f"positive rectangle certificate: bidegree ({m},{n}), removed d^{d_power}")


def verify():
    verify_positive(h-g**2*d, a**2*(1+a), 0)
    denominators = (
        (3*a*(1+a)**4, 9*a**2*(1+a)**7, 27*a**3*(1+a)**10),
        (a*(1-a)**2*(1+a), a**2*(1-a)**4*(1+a)**2, a**3*(1-a)**6*(1+a)**2),
    )
    for sign, lam, denom in zip((-1, 1), (straight, flip), denominators):
        for expr, factor, order in zip(principal_minors(sign, lam), denom, (0, 1, 3)):
            verify_positive(expr, factor, order)


if __name__ == "__main__":
    verify()
