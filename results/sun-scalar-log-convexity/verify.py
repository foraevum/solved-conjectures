"""Check finite instances of the weighted log-convexity proof in exact arithmetic."""

from fractions import Fraction
from math import comb


def row(n, exponent, weight):
    return sum(comb(n + k, k) ** exponent * weight**k for k in range(n + 1))


def check_geometric_bound():
    quarter = Fraction(1, 4)
    bound = Fraction(8, 27)
    assert 2 * quarter**2 / (1 - quarter) ** 3 == bound < Fraction(1, 3)
    partial_sum = 0
    for n in range(101):
        remainder = Fraction(4, 3) * n**2 - Fraction(4, 9) * n + bound
        assert partial_sum + quarter**n * remainder == bound
        partial_sum += quarter**n * n * (n - 1)


def check_ratios():
    for n in range(2, 101):
        curvature = Fraction(comb(2 * n - 2, n - 1) * comb(2 * n + 2, n + 1), comb(2 * n, n) ** 2)
        assert curvature == 1 + Fraction(1, (n + 1) * (2 * n - 1))
        for i in range(n):
            old = Fraction(n - 1 - i, 2 * n - 2 - i)
            new = Fraction(n - i, 2 * n - i)
            assert new - old == Fraction(i, (2 * n - i) * (2 * n - 2 - i))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_geometric_bound()
    check_ratios()
    checks = 0
    for m in range(2, 15):
        for q in {Fraction(1), Fraction(2), Fraction(1, 2 ** (m - 2))}:
            values = [row(n, m, q) for n in range(42)]
            normalized = [r / (q**n * comb(2 * n, n) ** m) for n, r in enumerate(values)]
            t = 1 / (2**m * q)
            for n in range(1, 41):
                assert values[n - 1] * values[n + 1] > values[n] ** 2
                assert normalized[n + 1] >= normalized[n] >= 1
                if n >= 2:
                    upper = 2 * m * t**2 / ((n**2 - 1) * (1 - t) ** 3)
                    assert 0 <= normalized[n] - normalized[n - 1] <= upper
                    assert upper < Fraction(m, (n + 1) * (2 * n - 1))
                checks += 1
    print(f"PASS: {checks} exact weighted determinants, normalized increments, and ratio identities.")


if __name__ == "__main__":
    main()
