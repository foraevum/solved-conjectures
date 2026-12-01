"""Reconstruct the six-strand square-move graph using only Python's standard library."""

from collections import Counter, deque
from itertools import combinations


BOUNDARY = tuple(range(1, 7))
TRIPLES = frozenset(combinations(BOUNDARY, 3))
FOURS = tuple(combinations(BOUNDARY, 4))


def triple(*elements):
    return tuple(sorted(elements))


FROZEN = frozenset(
    triple(*(BOUNDARY[(start + j) % 6] for j in range(3))) for start in range(6)
)
X = FROZEN | {(1, 3, 5), (2, 3, 5), (1, 4, 5), (1, 3, 6)}
Y = FROZEN | {(1, 2, 4), (2, 4, 6), (3, 4, 6), (2, 5, 6)}


def separated(left, right):
    only_left = set(left) - set(right)
    only_right = set(right) - set(left)
    for a, b, c, d in FOURS:
        for first, second in ((only_left, only_right), (only_right, only_left)):
            if {a, c} <= first and {b, d} <= second:
                return False
    return True


def maximal_collections():
    free = sorted(TRIPLES - FROZEN)
    conflicts = {a: {b for b in TRIPLES if not separated(a, b)} for a in TRIPLES}
    assert all(not conflicts[a] for a in FROZEN)
    states = set()
    for size in range(len(free) + 1):
        for chosen in combinations(free, size):
            state = FROZEN | set(chosen)
            if all(not (conflicts[a] & state) for a in state) and all(
                conflicts[a] & state for a in TRIPLES - state
            ):
                states.add(state)
    return states


def square_moves(state):
    adjacent = []
    for a, b, c, d in FOURS:
        for e in BOUNDARY:
            if e in (a, b, c, d):
                continue
            sides = {triple(e, u, v) for u, v in ((a, b), (b, c), (c, d), (d, a))}
            ac, bd = triple(e, a, c), triple(e, b, d)
            if sides <= state and ((ac in state) != (bd in state)):
                adjacent.append(state ^ {ac, bd})
    return adjacent


def distances(graph, start):
    queue = deque([start])
    result = {start: 0}
    while queue:
        current = queue.popleft()
        for other in graph[current]:
            if other not in result:
                result[other] = result[current] + 1
                queue.append(other)
    return result


def complement(state):
    return frozenset(tuple(i for i in BOUNDARY if i not in label) for label in state)


def verify():
    states = maximal_collections()
    assert len(states) == 34 and all(len(s) == 10 for s in states)
    graph = {s: square_moves(s) for s in states}
    assert sum(map(len, graph.values())) == 120
    assert all(len(row) == len(set(row)) for row in graph.values())
    assert all(v in states and u in graph[v] for u, row in graph.items() for v in row)
    pairs = 0
    extra = 0
    for start in states:
        distance = distances(graph, start)
        assert distance.keys() == states and max(distance.values()) == 6
        assert distance[complement(start)] == 6
        pairs += sum(d == 6 for d in distance.values())
        extra += sum(d == 6 and end != complement(start) for end, d in distance.items())
    assert (pairs, extra) == (38, 4)
    compatible_originals = {
        target: {start for start in X - FROZEN if separated(start, target)}
        for target in Y - FROZEN
    }
    assert compatible_originals == {
        (1, 2, 4): {(1, 4, 5)}, (2, 4, 6): set(),
        (3, 4, 6): {(1, 3, 6)}, (2, 5, 6): {(2, 3, 5)},
    }
    distance = distances(graph, X)
    layers = [Counter(distance.values())[i] for i in range(7)]
    assert layers == [1, 3, 6, 10, 6, 6, 2]
    assert distance[Y] == 6 and Y != complement(X)
    path = [
        ((2, 3, 5), (1, 3, 4)), ((1, 3, 5), (1, 4, 6)),
        ((1, 3, 6), (1, 2, 4)), ((1, 4, 5), (3, 4, 6)),
        ((1, 3, 4), (2, 4, 6)), ((1, 4, 6), (2, 5, 6)),
    ]
    current = X
    for old, new in path:
        other = current ^ {old, new}
        assert old in current and new not in current and other in graph[current]
        current = other
    assert current == Y
    print("34 maximal collections, 60 undirected square moves, diameter 6")
    print("19 unordered diametral pairs, including 2 noncomplementary pairs")
    print("Layers from X:", layers)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
