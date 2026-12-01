"""Recount hooks in odd partitions directly. Requires only Python 3."""

from collections import Counter


def odd_partitions(size, largest):
    """Choose the multiplicity of each odd part, from largest to smallest."""
    if size == 0:
        yield ()
        return
    if largest < 1:
        return
    for copies in range(size // largest + 1):
        for tail in odd_partitions(size - copies * largest, largest - 2):
            yield (largest,) * copies + tail


def hook_counts(rows):
    """Count the marked cell, its rightward arm, and its downward leg."""
    counts = Counter()
    for row, width in enumerate(rows):
        for column in range(1, width + 1):
            leg = sum(lower >= column for lower in rows[row + 1:])
            counts[1 + width - column + leg] += 1
    return counts


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    limit = 33
    # Coefficients of the product of 1/(1-q^j) over odd j.
    partition_counts = [1] + [0] * limit
    for part in range(1, limit + 1, 2):
        for size in range(part, limit + 1):
            partition_counts[size] += partition_counts[size - part]

    failures = []
    for size in range(limit + 1):
        totals = Counter()
        diagrams = 0
        largest = size if size % 2 else size - 1
        for rows in odd_partitions(size, largest):
            diagrams += 1
            totals.update(hook_counts(rows))
        require(diagrams == partition_counts[size], f"partition count at {size}")
        require(sum(totals.values()) == size * diagrams, f"cell count at {size}")

        if size <= 13:
            for k in range(8, size + 1, 2):
                if size == k + 1:
                    continue
                pair = totals[k], totals[k + 1]
                print(f"n={size:2}, k={k:2}: {pair}")
                if pair[0] < pair[1]:
                    failures.append((size, k, *pair))
        if size >= 11 and size % 2:
            k = size - 3
            require((totals[k], totals[k + 1]) == (5, k // 2 + 1),
                    f"diagonal formula at k={k}")

    require(failures == [(13, 10, 5, 6)], f"counterexamples through n=13: {failures}")
    print("PASS: first failure at n=13, k=10, with counts 5 < 6.")
    print("PASS: diagonal formula checked for even k from 8 through 30.")


if __name__ == "__main__":
    main()
