#!/usr/bin/env python3
"""Exhaustively count sign orbits on pairs of bounded set partitions."""

from collections import Counter, defaultdict, deque
from itertools import permutations


def hole_patterns(r, s, n, m):
    """Sorted row masks of missing cells, with positive bounded vertex degrees."""
    if n > r * s:
        return
    masks = [x for x in range(1 << s) if 1 <= s - x.bit_count() <= m]

    def visit(rows, start, remaining):
        if len(rows) == r:
            if remaining == 0 and all(
                1 <= sum(not (x >> j & 1) for x in rows) <= m for j in range(s)
            ):
                yield rows
            return
        for i in range(start, len(masks)):
            holes = masks[i].bit_count()
            if holes <= remaining:
                yield from visit(rows + (masks[i],), i, remaining - holes)

    yield from visit((), 0, r * s - n)


def odd(images):
    return sum(y < x for i, x in enumerate(images) for y in images[i + 1 :]) % 2


def sign_orbits(r, s, n, m):
    """Take one matrix per orbit and test generators of every stabilizer."""
    full = (1 << s) - 1
    transforms = [
        (p, [sum(1 << p[j] for j in range(s) if mask >> j & 1)
             for mask in range(full + 1)])
        for p in permutations(range(s))
    ]
    orbits = []
    for rows in hole_patterns(r, s, n, m):
        if any(mult > 1 and (s - x.bit_count()) % 2
               for x, mult in Counter(rows).items()):
            continue
        if any(tuple(sorted(table[x] for x in rows)) < rows for _, table in transforms):
            continue

        cells = [(i, j) for i, x in enumerate(rows) for j in range(s) if not x >> j & 1]
        assert len(cells) == n
        index = {cell: i for i, cell in enumerate(cells)}
        for p, table in transforms:
            transformed = tuple(table[x] for x in rows)
            if tuple(sorted(transformed)) != rows:
                continue
            # One row lift for this column action suffices: the kernel consists
            # of permutations of equal rows, whose transpositions were tested above.
            available = defaultdict(deque)
            for i, x in enumerate(rows):
                available[x].append(i)
            row_perm = [available[x].popleft() for x in transformed]
            images = [index[row_perm[i], p[j]] for i, j in cells]
            assert len(set(images)) == n
            if odd(images):
                break
        else:
            orbits.append(tuple(full ^ x for x in rows))
    return orbits


def check(n, m, d, expected_square, expected_adjacent):
    k = n - d
    assert n >= 9 and 0 < d < n - (n + m - 1) // m
    square = sign_orbits(k, k, n, m)
    adjacent = sign_orbits(k + 1, k - 1, n, m)
    assert square == expected_square, square
    assert adjacent == expected_adjacent, adjacent
    print(f"n={n}, m={m}, d={d}: square={square}, adjacent={adjacent}")
    print(f"Sign multiplicities {len(square)} - {len(adjacent)} = {len(square)-len(adjacent)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check(20, 6, 15, [(31, 30, 30, 29, 19)], [
        (15, 15, 15, 15, 12, 12), (15, 15, 15, 15, 12, 10),
        (15, 15, 15, 14, 13, 12), (15, 15, 15, 14, 13, 10),
    ])
    check(24, 6, 19, [], [(15,) * 6])
