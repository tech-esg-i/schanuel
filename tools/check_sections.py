"""Finite sanity tests for the one-sided integral matrix section. No Lean invocation."""

from itertools import product


def euclid(x, c):
    """Integer division with nonnegative remainder for both signs."""
    r = x % abs(c)
    return (x - r) // c, r


def check_sections():
    pairs = 0
    signed = 0
    matrices = 0
    vectors = 0
    for c in range(-17, 18):
        if not c:
            continue
        for x in range(-4096, 4097):
            q, r = euclid(x, c)
            assert x == c * q + r and 0 <= r < abs(c)
            assert euclid(c * x, c) == (x, 0)
            signed += 1
        for n in range(9):
            m = 1 << n
            qr = [euclid(x, c) for x in range(m)]
            errors = set()
            for x, y in product(range(m), repeat=2):
                z = (x + y) % m
                qx, rx = qr[x]
                qy, ry = qr[y]
                qz, rz = qr[z]
                defect = qz - qx - qy
                errors.add(defect % m)
                carry = z - x - y
                assert carry in (0, -m)
                assert c * defect == carry - rz + rx + ry
                pairs += 1
            assert len(errors) <= 2 * abs(c) ** 3
            # Also check the five-value bound for the sampled digit maps.
            assert len(errors) <= 5
    for a, b, d, e in product(range(-2, 3), repeat=4):
        c = a * e - b * d
        if not c:
            continue
        matrices += 1
        for n in range(6):
            m = 1 << n
            remainder_pairs = set()
            for x, y in product(range(m), repeat=2):
                qx, rx = euclid(x, c)
                qy, ry = euclid(y, c)
                # Numerator C = adj(M), applied after coordinate division.
                u = (e * qx - b * qy) % m
                v = (-d * qx + a * qy) % m
                error = ((x - (a * u + b * v)) % m, (y - (d * u + e * v)) % m)
                assert error == (rx % m, ry % m)
                remainder_pairs.add(error)
                vectors += 1
            assert len(remainder_pairs) <= abs(c) ** 2
    print(f"{signed} signed divisions, {pairs} digit sums, {matrices} matrices, {vectors} matrix-vector pairs passed")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable assertions")
    check_sections()
