#!/usr/bin/env python3
"""Exact finite-game checks for the two graph results. Python 3.10+."""

from functools import cache


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@cache
def cotrees(size):
    """Unordered trees with no unary nodes, indexed by number of leaves."""
    if size == 1:
        return ((),)
    branches = [(n, t) for n in range(1, size) for t in cotrees(n)]

    def packs(start, room):
        if room == 0:
            yield ()
            return
        for i in range(start, len(branches)):
            n, tree = branches[i]
            if n > room:
                break
            for rest in packs(i, room - n):
                yield (tree, *rest)

    return tuple(packs(0, size))


def adjacency(tree):
    """Interpret the root as a join. Alternate union and join down each branch."""
    rows = []

    def visit(node, join):
        first = len(rows)
        if not node:
            rows.append(0)
        for child in node:
            split = len(rows)
            visit(child, not join)
            if join:
                for x in range(first, split):
                    for y in range(split, len(rows)):
                        rows[x] |= 1 << y
                        rows[y] |= 1 << x

    visit(tree, True)
    return rows


def components(rows):
    remaining = (1 << len(rows)) - 1
    while remaining:
        front = remaining & -remaining
        component = 0
        while front:
            component |= front
            neighbors = 0
            for x in vertices(front):
                neighbors |= rows[x]
            front = neighbors & ~component
        remaining &= ~component
        yield component


def survivor_wins(rows, safe, target):
    """Least reachability fixed point. Infinite cycles alone cannot gain a point."""
    states = [(z, r) for z in range(len(rows)) for r in vertices(safe[z])]
    options = {
        (z, r): [[(w, x) for x in vertices((rows[r] | (1 << r)) & safe[w])]
                 for w in vertices(rows[z] & rows[r])]
        for z, r in states
    }
    assert all(options.values())

    @cache
    def attractor(scored):
        if scored.bit_count() >= target:
            return frozenset(states)
        pending = {s for s in states if scored & (1 << s[1])}
        won = set()

        def succeeds(state):
            bit = 1 << state[1]
            if scored & bit:
                return state in won
            return state in attractor(scored | bit)

        while pending:
            new = {s for s in pending
                   if all(any(succeeds(v) for v in moves) for moves in options[s])}
            if not new:
                break
            won.update(new)
            pending -= new
        return frozenset(won)

    return all(any((z, r) in attractor(1 << r) for r in vertices(safe[z]))
               for z in range(len(rows)))


def check_cograph(tree):
    rows = adjacency(tree)
    full = (1 << len(rows)) - 1
    safe = [full ^ (row | (1 << x)) for x, row in enumerate(rows)]
    if 0 in safe:
        return False
    deficits = sorted(min((part & safe[x]).bit_count() for x in vertices(part))
                      for part in components(safe))
    target = deficits[0] + deficits[1]
    assert survivor_wins(rows, safe, target)
    assert not survivor_wins(rows, safe, target + 1)
    return True


def move_options(mask, full):
    after = (mask | (mask << 1) | (mask >> 1)) & full
    return after, full ^ after


def path_values(n):
    full = (1 << n) - 1

    @cache
    def remaining(mask, burner):
        if mask == full:
            return 0
        after, unburned = move_options(mask, full)
        if not unburned:
            return 1
        moves = (remaining(after | (1 << x), not burner) for x in vertices(unburned))
        return 1 + (min(moves) if burner else max(moves))

    return [1 + remaining(1 << x, False) for x in range(n)]


def triangular(t):
    return t * (t + 1) // 2


def path_plan(t, reply):
    """Zero-based sites. Place odd-round intervals around an adaptive gap."""
    n = triangular(t) + 2
    start = 2 * t
    lengths = [2 * (t - turn) + 1 for turn in range(3, t, 2)]
    gaps = [start]
    for length in lengths:
        gaps.append(gaps[-1] + length)
    assert gaps[-1] == n - 1
    gap = next((g for g in gaps if abs(reply - g) <= t - 2), start)
    centers = [t]
    cursor = start
    for length in lengths:
        cursor += int(cursor == gap)
        centers.append(cursor + length // 2)
        cursor += length
    covered = set()
    for turn, c in zip(range(1, t, 2), centers):
        radius = t - turn
        covered.update(range(c - radius, c + radius + 1))
    assert set(range(n)) - covered == {0, gap}
    assert min(reply, abs(reply - gap)) <= t - 2
    return tuple(centers)


def check_burning():
    assert path_values(12) == [5, 5, 5, 5, 4, 5, 5, 4, 5, 5, 5, 5]
    assert min(path_values(23)) == 6
    branches = 0
    for t in range(4, 41, 2):
        n = triangular(t) + 2
        for x in range(n):
            if abs(x - t) > 1:
                path_plan(t, x)
                branches += 1
    assert branches == 5928
    print(f'Path minimax: P12 = 4, P23 = 6. Checked {branches} legal second moves.')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_burning()
    count = sum(check_cograph(tree) for n in range(2, 11) for tree in cotrees(n))
    assert count == 1141
    print(f'Zombie minimax: all {count} eligible unlabelled cographs through order 10.')


if __name__ == '__main__':
    main()
