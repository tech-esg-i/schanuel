#!/usr/bin/env python3
"""Reproduce the sufficient degree and order examples at rate 1/16 (integers)."""
from math import comb


def size(q, d):
    return comb(q + d, q)


def show(n, name, multiplier, d):
    print(n, name, multiplier, d, d * multiplier, sep="\t")


def half(n, multiplier, factor):
    assert multiplier > 2 * 16 * factor
    assert multiplier - 1 <= 2 * 16 * factor
    return 4 * (n + 1) * ((2 * multiplier + 2) * (n + 1)) ** (n - 1)


def examples(n):
    if n == 2:
        for name, factor in [("Original", 2 * (2*n+3)**n), ("Half", 2**(n+1))]:
            mlt = 32 * factor + 1
            show(n, name, mlt, half(n, mlt, factor))
    L = 16 * 2**n
    d = 2 * n * (2*L+1)**(n-1)
    m = 2 * L * d
    for q in range(1, n+1):
        s = size(n-q, d)
        c = (size(n,d) - size(n-1,m+d) + s - 1) // s
        assert 32*d*size(q,d) < m*c
    show(n, "Full", 2*L, d)
    M = 64
    e = n * (2*n*M+1)**(n-1)
    d = 2*n*e
    assert size(n,e) > size(n-1,M*d+e)
    assert all(size(q,d) < 2*size(q,d-e) for q in range(1, n+1))
    show(n, "Auxiliary", M, d)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    print("N\tMethod\tm/d\td\tm")
    for dim in (2, 6):
        examples(dim)
