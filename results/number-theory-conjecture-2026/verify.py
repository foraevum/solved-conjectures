"""Check fixed-column hook inequalities using exact integer coefficients."""

from collections import Counter


def multiply_one_minus(coeffs, size):
    """Multiply by 1 - q^size, retaining the current degree cutoff."""
    for i in range(len(coeffs) - 1, size - 1, -1):
        coeffs[i] -= coeffs[i - size]


def divide_one_minus(coeffs, size):
    """Multiply by the geometric series for 1 / (1 - q^size)."""
    for i in range(size, len(coeffs)):
        coeffs[i] += coeffs[i - size]


def marked_part_series(size, limit):
    # q^size / ((1 - q^size) (q; q)_infinity)
    coeffs = [0] * (limit + 1)
    coeffs[size] = 1
    divide_one_minus(coeffs, size)
    for d in range(1, limit + 1):
        divide_one_minus(coeffs, d)
    return coeffs


def column_hook_series(m, k, limit):
    """Expand the second product and sum in Conjecture 1 as printed."""
    coeffs = [0] * (limit + 1)
    for ell in range(1, k + 1):
        shift = m + k - 1 + (m - 1) * (k - ell)
        if shift > limit:
            continue
        term = [1] + [0] * (limit - shift)
        # (q^m; q)_(ell-1) / ((q; q)_(ell-1) (q; q)_(k-ell))
        for d in range(m, m + ell - 1):
            multiply_one_minus(term, d)
        for stop in (ell - 1, k - ell):
            for d in range(1, stop + 1):
                divide_one_minus(term, d)
        for i, value in enumerate(term, shift):
            coeffs[i] += value
    for d in range(k, limit + 1):
        divide_one_minus(coeffs, d)
    return coeffs


def partitions(total, largest):
    if total == 0:
        yield ()
        return
    for part in range(min(total, largest), 0, -1):
        for tail in partitions(total - part, part):
            yield (part,) + tail


def enumerate_diagrams(limit):
    parts = Counter()
    hooks = Counter()
    diagram_count = 0
    marked_hooks = 0
    for n in range(limit + 1):
        seen = set()
        for diagram in partitions(n, n):
            diagram_count += 1
            parts.update((n, size) for size in diagram)
            for row, width in enumerate(diagram):
                for m in range(2, width + 1):
                    below = sum(length >= m for length in diagram[row + 1:])
                    k = width - m + 1 + below
                    if k < m:
                        continue
                    hooks[n, k, m] += 1
                    marked_hooks += 1

                    # Split the row and designate the first or second copy of m - 1.
                    s = m - 1
                    a = width - s
                    target = tuple(sorted(diagram[:row] + diagram[row + 1:] +
                                          (a, s), reverse=True))
                    copy_number = 2 if a == s else 1
                    key = (k, m, target, copy_number)
                    if sum(target) != n or target.count(s) < copy_number or key in seen:
                        raise AssertionError(f"Invalid image at {(n, k, m, diagram, row)}")
                    seen.add(key)
    return parts, hooks, diagram_count, marked_hooks


def main():
    diagram_limit = 32
    series_limit = 96
    parts, hooks, diagrams, marked = enumerate_diagrams(diagram_limit)
    checked = 0
    shifted_checks = 0
    for m in range(2, series_limit + 1):
        first = marked_part_series(m - 1, series_limit)
        for n in range(diagram_limit + 1):
            if first[n] != parts[n, m - 1]:
                raise AssertionError(f"Part series disagrees at {(n, m)}")
        for k in range(m, series_limit + 1):
            second = column_hook_series(m, k, series_limit)
            for n, (lhs, rhs) in enumerate(zip(first, second)):
                if n <= diagram_limit and rhs != hooks[n, k, m]:
                    raise AssertionError(f"Hook series disagrees at {(n, k, m)}")
                if rhs < 0 or lhs < rhs or (lhs > rhs) != (n >= m - 1):
                    raise AssertionError(f"Coefficient mismatch at {(n, k, m, lhs, rhs)}")
                checked += 1
            for n in range(series_limit - k + 1):
                gap = first[n] - second[n + k]
                if gap < 0 or (gap > 0) != (n >= 2 * m + k - 3):
                    raise AssertionError(f"Shifted coefficient mismatch at {(n, k, m, gap)}")
                shifted_checks += 1
    print(f"Enumerated {diagrams:,} partitions through n = {diagram_limit}.")
    print(f"Verified {marked:,} marked-hook images with no collisions.")
    print(f"Checked {checked:,} coefficient differences for "
          f"0 <= n <= {series_limit}, 2 <= m <= k <= {series_limit}.")
    print("Every difference was zero for n < m - 1 and positive for n >= m - 1.")
    print(f"Verified the shifted difference and its exact threshold "
          f"n = 2*m + k - 3 in {shifted_checks:,} cases.")


if __name__ == "__main__":
    main()
