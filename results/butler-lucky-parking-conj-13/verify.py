"""Exact checks for Conjecture 13 of Butler, Hadaway, Lenius, Martens and Moats.

Standard library only. The proof for unbounded n and j is in PROOF.md.
"""

import argparse
import csv
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def parking_total(n):
    return (n + 1) ** (n - 1) if n else 1


def correction(n, j):
    if not 1 <= j <= n:
        raise ValueError("the spot must belong to the occupied street")
    return Fraction(sum(
        h ** (h - 1) * (j - h) ** (j - h - 1)
        * comb(n, h - 1) * comb(n - h, j - h - 1)
        for h in range(1, j)
    ), 2 * j)


def leading(j):
    return sum((
        Fraction(h ** (h - 1) * (j - h) ** (j - h - 1),
                 2 * j * factorial(h - 1) * factorial(j - h - 1))
        for h in range(1, j)
    ), Fraction())


def closed_count(n, j):
    r = n - j + 1
    answer = Fraction(j + 1, 2 * j) * parking_total(n) - correction(n, j) * r ** r
    require(answer.denominator == 1, (n, j, answer))
    return answer.numerator


def simulate(word, n):
    """Zero-based preferences. Count each eligible word once, including its order."""
    occupied = 0
    lucky = 0
    for preference in word:
        spot = preference
        while spot < n and occupied & (1 << spot):
            spot += 1
        if spot == n:
            return None
        occupied |= 1 << spot
        if spot == preference:
            lucky |= 1 << spot
    return lucky


def literal_counts(n):
    counts = [0] * n
    total = 0
    for word in product(range(n), repeat=n):
        lucky = simulate(word, n)
        if lucky is None:
            continue
        total += 1
        for spot in range(n):
            counts[spot] += (lucky >> spot) & 1
    require(total == parking_total(n), ("parking total", n))
    return counts


def check_partial_streets():
    for spots in range(7):
        for cars in range(spots + 1):
            linear = sum(simulate(word, spots) is not None
                         for word in product(range(spots), repeat=cars))
            require((spots + 1) * linear == (spots + 1) ** cars * (spots + 1 - cars),
                    ("linear marked-hole count", spots, cars))


def check_capacity_criteria():
    for spots in range(1, 5):
        for cars in range(spots + 3):
            for word in product(range(spots), repeat=cars):
                free = set(range(spots))
                parked = 0
                for p in word:
                    dest = next((s for s in range(p, spots) if s in free), None)
                    if dest is not None:
                        free.remove(dest)
                        parked += 1
                fills = all(sum(p <= s for p in word) >= s + 1 for s in range(spots))
                succeeds = all(sum(p >= s for p in word) <= spots - s for s in range(spots))
                require(fills == (not free) and succeeds == (parked == cars),
                        ("prefix or suffix capacity", word, spots))


def by_outcome(n):
    """Sum the independent preference choices for each parking permutation."""
    counts = [0] * n
    for outcome in permutations(range(n)):
        choices = [0] * n
        occupied = set()
        multiplicity = 1
        for spot in outcome:
            left = spot
            while left > 0 and left - 1 in occupied:
                left -= 1
            choices[spot] = spot - left + 1
            multiplicity *= choices[spot]
            occupied.add(spot)
        for spot in range(n):
            counts[spot] += multiplicity // choices[spot]
    return counts


def split_last(limit):
    """Independent count, splitting at the space taken by the final car."""
    totals = [parking_total(n) for n in range(limit + 1)]
    rows = [[]]
    for n in range(1, limit + 1):
        row = [0] * n
        for k in range(1, n + 1):
            left, right = k - 1, n - k
            shuffles = comb(n - 1, left)
            row[k - 1] += shuffles * totals[left] * totals[right]
            for j, old in enumerate(rows[left]):
                row[j] += shuffles * k * totals[right] * old
            for j, old in enumerate(rows[right]):
                row[k + j] += shuffles * k * totals[left] * old
        rows.append(row)
    return rows


def check_uncollapsed(rows, limit):
    """Check the first-hole mass before telescoping or using the polynomial."""
    for n in range(2, limit + 1):
        for j in range(2, n + 1):
            r = n - j + 1
            deficit = Fraction(j + 1, 2 * j) * parking_total(n) - rows[n][j - 1]
            hole_mass = Fraction()
            for h in range(1, j):
                q = j - h
                kernel = sum(
                    (i + 1) * comb(q + r, q + i + 1) * q ** (q + i + 1)
                    * r ** (r - i - 1) for i in range(r)
                )
                hole_mass += Fraction(comb(n, h - 1) * h ** (h - 1) * kernel,
                                      2 * j * q * r)
            require(hole_mass == deficit, ("uncollapsed first-hole mass", n, j))


def check_telescope():
    for q in range(1, 32):
        for r in range(1, 32):
            size = q + r
            # Multiply the identity in the paper by r, so all exponents are nonnegative.
            left = sum((t - q) * comb(size, t) * q ** t * r ** (size - t)
                       for t in range(q + 1, size + 1))
            right = comb(size - 1, q) * q ** (q + 1) * r ** r
            require(left == right, ("telescope", q, r))


def check_first_empty():
    for j in range(1, 5):
        for m in range(j, j + 3):
            full = lucky = unrestricted_lucky = 0
            street = (1 << j) - 1
            for word in product(range(j), repeat=m):
                used = 0
                marked = False
                for p in word:
                    available = street & ~used & ~((1 << p) - 1)
                    if available:
                        spot = available & -available
                        marked |= (p == j - 1 and spot == 1 << p)
                        used |= spot
                unrestricted_lucky += marked
                full += used == street
                lucky += marked and used == street
            alpha = Fraction(j + 1, 2 * j)
            require(unrestricted_lucky == alpha * j ** m, ("last-spot probability", j, m))
            difference = sum(
                (Fraction(j-h+1, 2*(j-h)) - alpha) * comb(m, h - 1)
                * parking_total(h - 1) * (j - h) ** (m - h + 1)
                for h in range(1, j))
            require(alpha * full - lucky == difference, ("first empty decomposition", j, m))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="write every checked (n,j) and count as TSV")
    args = parser.parse_args()
    limit = 64
    rows = split_last(limit)
    for n in range(1, limit + 1):
        require(rows[n] == [closed_count(n, j) for j in range(1, n + 1)], ("formula", n))
        require(rows[n][-1] == n ** (n - 1), ("last spot", n))
        require(rows[n][0] == parking_total(n), ("first spot", n))
        if n <= 8:
            require(rows[n] == by_outcome(n), ("outcome permutations", n))
        if n <= 7:
            require(rows[n] == literal_counts(n), ("literal", n))
    # Finite differences computed from the independent recurrence recover
    # the leading coefficient and the next vanishing difference.
    for j in range(2, 33):
        values = [(Fraction(j + 1, 2 * j) * parking_total(n) - rows[n][j - 1])
                  / (n - j + 1) ** (n - j + 1) for n in range(j, 2 * j)]
        for _ in range(j - 2):
            values = [b - a for a, b in zip(values, values[1:])]
        require(len(values) == 2 and values[0] == values[1] == factorial(j - 2) * leading(j)
                and values[0] > 0, ("degree and leading coefficient", j))
    require([leading(j) for j in range(1, 6)] ==
            [0, Fraction(1, 4), Fraction(2, 3), Fraction(13, 8), Fraction(59, 15)],
            "journal asymptotic coefficients")
    require([rows[n][-2] for n in range(2, 11)] ==
            [3, 11, 74, 708, 8733, 131632, 2342820, 48068672, 1116809255],
            "journal penultimate column")
    check_capacity_criteria()
    check_partial_streets()
    check_uncollapsed(rows, 20)
    check_telescope()
    check_first_empty()
    for n in range(6, limit + 1):
        require(12 * correction(n, 6) ==
                115*n**4 - 920*n**3 + 2436*n**2 - 2384*n + 625, ("sixth spot", n))
    entries = [(n, j, count) for n in range(1, limit + 1)
               for j, count in enumerate(rows[n], 1)]
    if args.table:
        with args.table.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(("n", "spot", "lucky_count"))
            writer.writerows(entries)
    print(f"PASS  {len(entries)} exact counts, n=1..{limit}; direct words through 7; outcomes through 8; "
          "degree and leading coefficient through j=32.")
    print("n=8:", *rows[8])
    print("r_j, j=2..8:", *(str(leading(j)) for j in range(2, 9)))


if __name__ == "__main__":
    main()
