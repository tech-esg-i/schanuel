#!/usr/bin/env python3
"""Exact numerical checks of TerminalCount. These examples do not run Lean."""
from fractions import Fraction
from math import ceil, comb


def size(q, d):
    return comb(q + d, q)


def check_pair(n, d, m, delta=None):
    N = n + 1
    ambient, boundary = size(N, d), size(n, m + d)
    assert 2 * boundary <= ambient, (n, d, m)
    for q in range(N + 1):
        plane, transverse = size(q, d), size(N - q, d)
        # The smallest integral C satisfying the count gives the hardest test.
        C = (ambient - boundary + transverse - 1) // transverse
        case = (n, q, d, m, C, delta)
        assert (C - 1) * transverse + boundary < ambient <= C * transverse + boundary, case
        assert 0 < C <= plane <= 2 * C * comb(N, q), case
        if delta is not None:
            assert d * plane < delta * (m + 1) * C, case
    return N + 1


def check_price():
    # Enumerate small profiles. The highest possible monomial weight in the
    # dormant frame is b+d, and the active threshold is m+1.
    from itertools import product
    passed = 0
    for q in (0, 1, 2):
        for d in (1, 2, 3):
            weights = [k for k in range(d + 1)
                       for _ in range(size(q, k) - (size(q, k-1) if k else 0))]
            rows = len(weights)
            for b, delta, m in product((1, 4), (Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)), range(1, 16)):
                for C in range(1, rows+1):
                    if d * rows >= delta * (m+1) * C:
                        continue
                    for bump in (0, 1):
                        def a(t):
                            return delta * t + bump * (t // 3) * (1 - delta)
                        one = b - a(0) - (b+d - a(b+d))
                        for rest in (0, m):
                            active = [m+1]*C + [rest]*(rows-C)
                            graded = sum((b+w) - a(j) - (b+w - a(b+w)) for j,w in zip(active,weights))
                            assert graded < rows*one, (q,d,b,delta,m,C,bump,rest)
                            passed += 1
    print(f"Profile price checks passed for {passed} finite profiles")


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable assertions")
    check_price()
    small = selected = pairs = 0
    for n in range(9):
        # Also test the fraction lemma independently of the prescribed degrees.
        for d in range(1, 13):
            for m in range(9):
                if 2 * size(n, m + d) <= size(n + 1, d):
                    small += check_pair(n, d, m)
        threshold = 2 ** (n + 1)
        rates = []
        for eta in (Fraction(1, 10**9), Fraction(1, 4), Fraction(3, 8), 1 - Fraction(1, 10**9)):
            a, beta, delta = 3 * eta / 8, 1 - eta / 4, eta / 8
            assert 0 < a < eta / 2 and 1 - a < beta < 1 and delta == (1 - beta) / 2
            rates.append(delta)
        # Force L to round at, just above and just below integer breakpoints.
        for k in (1, 2, 7, 8 * threshold + 1):
            for sign in (-1, 0, 1):
                delta = Fraction(threshold, k) * (1 + Fraction(sign, 10**20))
                assert ceil(threshold / delta) == k + (sign < 0)
                rates.append(delta)
        for delta in rates:
            least = ceil(max(1, threshold / delta))
            assert delta * (least - 1) < threshold <= delta * least
            for L in (least, least + 1):
                d = 2 * (n + 1) * (2 * L + 1) ** n
                selected += check_pair(n, d, 2 * L * d, delta)
                pairs += 1
    print(f"Terminal checks passed for {pairs} degree pairs and {selected} plane cases")
    print(f"Independent fraction checks passed for {small} small cases")


if __name__ == "__main__":
    main()
