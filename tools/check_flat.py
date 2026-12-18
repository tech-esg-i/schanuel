#!/usr/bin/env python3
"""Finite stress tests for the flat comparison. No proof evidence is generated."""
from fractions import Fraction
from itertools import product
from math import comb


def size(q, d):
    return comb(q + d, q)


def counts():
    cases = 0
    for N in range(1, 13):
        for q, L in product(range(N + 1), range(1, 33)):
            d = 2 * N * (2 * L + 1) ** (N - 1)
            m = 2 * L * d
            ambient, boundary = size(N, d), size(N - 1, m + d)
            rows, transverse = size(q, d), size(N - q, d)
            # Least integral codimension allowed by the count. Test at the
            # smallest admissible rate, including the equality case.
            C = (ambient - boundary + transverse - 1) // transverse
            delta = Fraction(2**N, L)
            assert 2 * boundary < ambient
            assert rows < 2 * C * comb(N, q) <= 2**N * C
            assert 2 * d * rows < delta * m * C
            # Independent half-degree inequalities at maximal loss.
            l = d // 2
            low = size(q, l)
            c0 = low - low // 2
            assert rows <= 2**(N + 1) * c0
            M = 4 * L + 1
            assert delta * M > 2**(N + 2)
            assert 2 * d * rows < delta * (M * d) * c0
            cases += 1
    return cases


def prices():
    cases = 0
    for d, b, m, r in product(range(1, 4), (0, 1, 4), range(1, 17), range(1, 6)):
        for C, delta in product(range(1, r + 1), (Fraction(1, 3), Fraction(3, 4), Fraction(1))):
            if 2 * d * r >= delta * m * C:
                continue
            for rest, rate in product((0, m), (
                    lambda t: delta * min(t, m),  # constant above m
                    lambda t: delta * t,
                    lambda t: delta * t + t // 3)):
                # Exactly C active rows above m, other rows at rest.
                active = C * rate(m + 1) + (r - C) * rate(rest)
                flat = r * (b + d) - active - r * (b - rate(b))
                lower = b - rate(0) - (b + d - rate(b + d))
                assert flat < r * lower
                cases += 1
    return cases


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization to enable assertions')
    print('Exact count checks:', counts())
    print('Flat profile comparisons:', prices())
