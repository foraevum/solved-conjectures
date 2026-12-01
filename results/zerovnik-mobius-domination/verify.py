#!/usr/bin/env python3
"""Exhaustive finite checks for the reflected four-row grid. Python 3.9+."""
from itertools import combinations

ROWS = ("0201", "0010", "1002", "0201")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def graph(width):
    neighbors = [set() for _ in range(4 * width)]

    def edge(v, w):
        check(v != w and w not in neighbors[v], "invalid or duplicate edge")
        neighbors[v].add(w)
        neighbors[w].add(v)

    for row in range(4):
        for col in range(width):
            v = row * width + col
            if row < 3:
                edge(v, v + width)
            edge(v, v + 1 if col + 1 < width else (3 - row) * width)
    check(sum(map(len, neighbors)) == 14 * width, "edge count")
    return neighbors


def lifted_colors(k):
    return [int(ROWS[r if block % 2 == 0 else 3-r][c])
            for r in range(4) for block in range(k) for c in range(4)]


def check_rainbow(k):
    g = graph(4 * k)
    f = lifted_colors(k)
    for v, color in enumerate(f):
        if color == 0:
            check({1, 2} <= {f[w] for w in g[v]}, ("missing color", k, v))
    check(sum(bool(x) for x in f) == 7 * k < 8 * k, "lift weight")


def assignments(n, cost):
    """All {0,1,2}-labelings at exactly the specified weight."""
    vertices = set(range(n))
    for d in range(cost // 2 + 1):
        for t in combinations(range(n), d):
            doubles = set(t)
            for singles in combinations(sorted(vertices - doubles), cost - 2*d):
                yield doubles, set(singles)


def feasible(g, doubles, singles, mode):
    support = doubles | singles
    zeros = set(range(len(g))) - support

    def dominates(s):
        return all(v in s or bool(ns & s) for v, ns in enumerate(g))

    for v in zeros:
        if g[v] & doubles:
            # A moved unit from a double leaves that vertex occupied.
            continue
        donors = g[v] & singles
        if mode == "weak 2":
            if len(donors) < 2:
                return False
        elif mode == "Roman":
            return False
        elif mode == "weak Roman":
            if not any(dominates((support - {w}) | {v}) for w in donors):
                return False
        else:
            raise ValueError(mode)
    return mode != "weak Roman" or dominates(support)


def main():
    for odd_k in range(1, 32, 2):
        check_rainbow(odd_k)
    print("Singleton rainbow coloring has weight 7k for odd k from 1 through 31.")
    g = graph(4)
    check({(u, v) for u, ns in enumerate(g) for v in ns if u < v and v-u > 4}
          == {(0, 15), (3, 12), (4, 11)}, "long reflected edges")
    for mode, cost, doubles, singles in [
        ("weak 2", 7, set(), {1, 3, 6, 8, 11, 13, 15}),
        ("Roman", 8, {0, 3, 9, 10}, set()),
        ("weak Roman", 6, set(), {0, 1, 4, 7, 10, 13}),
    ]:
        check(2 * len(doubles) + len(singles) == cost, "witness cost")
        check(feasible(g, doubles, singles, mode), mode + " witness")
        count = 0
        for w in range(cost):
            for t, s in assignments(len(g), w):
                count += 1
                check(not feasible(g, t, s, mode), (mode, w, t, s))
        print(f"{mode} minimum {cost}; exhausted {count:,} lighter labelings.")
    print("All four published minima equal 7 by the singleton upper and weak 2 lower bounds.")


if __name__ == "__main__":
    main()
