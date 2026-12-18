#!/usr/bin/env python3
"""Exact finite examples for the auxiliary simplex. This check does not run Lean."""
from fractions import Fraction
from math import comb


def size(q, degree):
    return comb(degree + q, q)


def columns(q, r, d, e):
    total = 0
    previous = 0
    for i in range(e + 1):
        current = size(r, i)
        total += (current - previous) * size(q, d - i)
        previous = current
    return total


def check_shells():
    # Pascal increments and their sum up to the last shell, including e=0.
    total = 0
    for q in range(16):
        for x in range(32):
            base = size(q+1, x)
            for e in range(65):
                outer = size(q, x+e)
                current = size(q+1, x+e)
                assert current <= base + e * outer
                assert current + size(q, x+e+1) == size(q+1, x+e+1)
                assert outer <= size(q, x+e+1)
                total += 1
    return total


def check_transverse():
    # Directly sum every shell. Include q = 0 and r = 0.
    total = 0
    for N in range(1, 8):
        for q in range(N + 1):
            r = N - q
            for d in range(1, 18):
                for e in range(d + 1):
                    current = columns(q, r, d, e)
                    assert columns(q, r, e, e) == size(N, e)
                    retained = size(q, d - e)
                    assert size(N, e) + (retained - 1) * size(r, e) <= current
                    # The maximal admissible boundary gives the weakest bound.
                    boundary = size(N, e) - 1
                    least = (current - boundary + size(r, e) - 1) // size(r, e)
                    assert retained <= least
                    if 2 * e * q <= d:
                        assert size(q, d) < 2 * retained
                    total += 1
    return total


def check_schedule():
    # Test the critical rate exactly and the smallest allowed retained count.
    # These degrees can be huge, so no individual monomials are enumerated.
    total = 0
    for N in range(1, 13):
        for q in range(N + 1):
            for M in range(1, 33):
                delta = Fraction(4, M)
                e = N * (2 * M * N + 1) ** (N - 1)
                d = 2 * e * N
                m = M * d
                assert size(N - 1, m + e) < size(N, e)
                C = size(q, d - e)
                assert size(q, d) < 2 * C
                assert 2 * d * size(q, d) < delta * m * C
                total += 1
    return total


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization to enable assertions')
    print('Shell bounds and Pascal increments:', check_shells())
    print('Exact transverse counts:', check_transverse())
    print('Auxiliary schedule checks:', check_schedule())
