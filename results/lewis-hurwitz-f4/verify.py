#!/usr/bin/env python3
"""Check the Pell examples and an explicit character-row cover for S_82."""

from math import comb, factorial, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_family():
    u, s = 25, 9
    first = []
    for i in range(64):
        n = s*s + 1
        r = (u - 1) // 2
        k = s*(s - 1) // 2
        triangle = r*(r + 1) // 2
        require(u % 2 == 1 and u*u - 8*s*s == -23, "Pell invariant")
        require(n == triangle + 4 and triangle < n-2 < n < triangle+r+1,
                "triangular gap")
        x, y = s-2, s+2
        require(x*x + x*y + y*y == 3*n+1, "3-core norm")
        require(4*k*(n-1-k) == (n-1)*(n-2), "zero hook numerator")
        if i < 2:
            require(comb(n-1, k) == 4*comb(n-3, k-1), "binomial trace")
        if i < 4:
            first.append(n)
        new_u, new_s = 3*u + 8*s, u + 3*s
        require(new_u > u and new_s > s, "growth")
        u, s = new_u, new_s
    require(first == [82, 2705, 91810, 3118757], "initial terms")
    print("64 exact Pell witnesses checked. First four degrees:", *first)


def hook_lengths(shape):
    return [length-j + sum(lower > j for lower in shape[i+1:])
            for i, length in enumerate(shape) for j in range(length)]


def transpose(shape):
    return tuple(sum(length > j for length in shape) for j in range(shape[0]))


def from_beta(beads):
    return tuple(part for i, bead in reversed(list(enumerate(sorted(beads))))
                 if (part := bead-i) > 0)


def mn_character(shape, cycles):
    """Murnaghan-Nakayama on nontrivial cycles, then the hook-length formula."""
    if not cycles:
        return factorial(sum(shape)) // prod(hook_lengths(shape))
    beads = {part + len(shape)-1-i for i, part in enumerate(shape)}
    total = 0
    for end in beads:
        start = end - cycles[0]
        if start >= 0 and start not in beads:
            height = sum(start < b < end for b in beads)
            smaller = from_beta((beads - {end}) | {start})
            total += (-1)**height * mn_character(smaller, cycles[1:])
    return total


def check_82():
    core_rows = [
        (10,) + (9,)*8,
        (19,16,13,10,7,4,4,2,2,2,1,1,1),
        (19,15,11,7,7,4,4,3,2,2,2,2,1,1,1,1),
        (22,17,12,7,7,3,3,3,3,1,1,1,1,1),
        (19,13,7,7) + (3,)*6 + (2,)*6 + (1,)*6,
        (25,17,9,9) + (2,)*7 + (1,)*8,
        (33,23,13,3) + (1,)*10,
        (38,26,14,2,2),
        (33,17,16,2) + (1,)*14,
        tuple(range(17, 0, -2)) + (1,),
    ]
    covered = set()
    for shape in core_rows:
        require(sum(shape) == 82 and shape == tuple(sorted(shape, reverse=True)),
                "invalid partition")
        hooks = hook_lengths(shape)
        covered.update(t for t in range(3, 83) if all(h % t for h in hooks))
    require(covered == set(range(3, 83)), "missing cycle length")

    odd_row = (41, 2) + (1,)*39
    domino_row = (16,) + tuple(range(11, 0, -1))
    hook_row = (46,) + (1,)*36
    require(sum(odd_row) == 82 and transpose(odd_row) == odd_row,
            "odd-permutation row")
    require(sum(domino_row) == 82 and
            sum(h % 2 == 0 for h in hook_lengths(domino_row)) == 2,
            "2-weight")
    require(sum(hook_row) == 82 and mn_character(hook_row, (2, 2)) == 0,
            "double-transposition row")
    print("S_82 row cover checked for cycle lengths 3 to 82, odd permutations, "
          "at least four transpositions, and the double transposition.")


if __name__ == "__main__":
    check_family()
    check_82()
