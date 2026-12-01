"""Exact lattice counts and symbolic checks for the tropical coefficient bound."""

from fractions import Fraction
from itertools import product


MATRIX = ((1, 2, 2, 2), (0, 0, 1, 1), (1, 1, 1, 2))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def count_from_generators(base, scale):
    """Test membership in the max-times hull using the largest feasible weights."""
    rows = [[scale * base**entry for entry in row] for row in MATRIX]
    bounds = [range(min(row), max(row) + 1) for row in rows]
    count = 0
    for point in product(*bounds):
        weights = [min(Fraction(1), *(Fraction(x, a) for x, a in zip(point, col)))
                   for col in zip(*rows)]
        if max(weights) == 1 and all(
            x == max(w * a for w, a in zip(weights, row))
            for x, row in zip(point, rows)
        ):
            count += 1
    return count


def six_times_count(n, length):
    return n**2 * (length**3 - length) + 6 * (n * length + 1) * (length + 1)


def main():
    # Induction on L. The slice formula adds (nL+1) plus
    # n * sum_{j=0}^{L-1}(nj+1) when the upper height grows from L-1 to L.
    # The difference of the two sides is a polynomial of degree <=2 in
    # each of n and L. Testing a 3 by 3 grid proves the identity exactly.
    for n, length in product(range(1, 4), repeat=2):
        increment = 6 * (n * length + 1 + n * length)
        increment += 3 * n**2 * length * (length - 1)
        require(six_times_count(n, length) - six_times_count(n, length - 1)
                == increment, "slice recurrence")
    require(six_times_count(0, 0) == 6, "constant term")

    # Four values in s extract six times the linear coefficient of a cubic.
    # Its degree in b is <=3 by the term linear in L=(b-1)s above.
    for b in range(2, 6):
        values = [Fraction(six_times_count(b, (b - 1) * s), 6) for s in range(4)]
        linear_times_six = sum(c * v for c, v in zip((-11, 18, -9, 2), values))
        require(linear_times_six == -b**3 + 7 * b**2 - 6, "linear coefficient")
    for b, s in product((2, 3), range(1, 5)):
        actual = count_from_generators(b, s)
        require(6 * actual == six_times_count(b, (b - 1) * s),
                f"generator count at b={b}, s={s}")
    minor = max(map(max, MATRIX))
    require(minor == 2 and 3 > minor, "first-minor bound")
    print("8 exact generator counts; symbolic slice recurrence; "
          "6*c1 = -b^3 + 7*b^2 - 6; growth 3 > first minor 2.")


if __name__ == "__main__":
    main()
