"""Compute the magic index of the hypersimplex Delta(3,10) by lattice counting."""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial


DIMENSION = 9


@lru_cache(maxsize=None)
def lattice_count(t):
    """Count integer ten-tuples in [0,t]^10 whose coordinates sum to 3t."""
    target = 3 * t
    counts = [1] + [0] * target
    for _ in range(10):
        extended = []
        window = 0
        for total in range(target + 1):
            window += counts[total]
            if total > t:
                window -= counts[total - t - 1]
            extended.append(window)
        counts = extended
    return counts[target]


def monomial_coefficients(samples):
    """Interpolate integer samples at 0,1,... in the Newton binomial basis."""
    coefficients = [Fraction(0)] * len(samples)
    differences = list(samples)
    falling = [1]
    for order in range(len(samples)):
        weight = Fraction(differences[0], factorial(order))
        for j, value in enumerate(falling):
            coefficients[j] += weight * value
        differences = [b - a for a, b in zip(differences, differences[1:])]
        # Multiply the falling factorial by (x - order).
        next_falling = [0] * (len(falling) + 1)
        for j, value in enumerate(falling):
            next_falling[j] -= order * value
            next_falling[j + 1] += value
        falling = next_falling
    return coefficients


def magic_coefficients(monomials):
    """Invert the triangular expansion of x^i (1+x)^(d-i)."""
    degree = len(monomials) - 1
    magic = []
    for j, value in enumerate(monomials):
        accounted = sum(magic[i] * comb(degree - i, j - i) for i in range(j))
        magic.append(value - accounted)
    return magic


def verify():
    if lattice_count(0) != 1 or lattice_count(1) != comb(10, 3):
        raise ValueError("Unexpected counts at dilations zero and one")

    indices = []
    for dilation in (1, 2, 3):
        samples = [lattice_count(dilation * t) for t in range(DIMENSION + 1)]
        monomials = monomial_coefficients(samples)
        magic = magic_coefficients(monomials)
        if monomials[-1] <= 0:
            raise ValueError("Expected a degree-nine Ehrhart polynomial")
        for t in range(DIMENSION + 5):
            value = sum(a * t**i * (1 + t) ** (DIMENSION - i)
                        for i, a in enumerate(magic))
            if value != lattice_count(dilation * t):
                raise ValueError(f"Failed lattice-count check for {dilation=}, {t=}")
        scaled = [a * factorial(DIMENSION) for a in magic]
        if any(a.denominator != 1 for a in scaled):
            raise ValueError("Expected integral coefficients after scaling")
        print(f"Dilation {dilation}, 9! times magic coefficients: "
              f"{[a.numerator for a in scaled]}")
        if all(a >= 0 for a in magic):
            indices.append(dilation)
    if indices != [3]:
        raise ValueError(f"Unexpected magic-positive dilations: {indices}")
    print("Verified magic index 3. Question 5.9 predicts 4.")


if __name__ == "__main__":
    verify()
