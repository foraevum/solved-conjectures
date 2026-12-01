"""Rebuild the cut complex and exhaust the shelling orders of its link."""

from itertools import combinations, permutations


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def connected(vertices, neighbors):
    """The argument is a nonempty vertex set of an induced subgraph."""
    start = min(vertices)
    reached, todo = {start}, [start]
    while todo:
        new = (neighbors[todo.pop()] & vertices) - reached
        reached.update(new)
        todo.extend(new)
    return reached == vertices


def is_shelling(facets):
    for j, later in enumerate(facets):
        earlier = facets[:j]
        for first in earlier:
            if not any(first & later <= other & later and len(later - other) == 1
                       for other in earlier):
                return False
    return True


def main():
    rows, cols, k = 3, 5, 10
    vertices = frozenset(range(1, rows * cols + 1))
    position = {v: divmod(v - 1, cols) for v in vertices}
    neighbors = {
        u: {v for v in vertices
            if sum(abs(a - b) for a, b in zip(position[u], position[v])) == 1}
        for u in vertices
    }
    require(3 <= k <= len(vertices) - 3, "parameter range")
    require(sum(map(len, neighbors.values())) == 44, "grid edge count")
    facets = set()
    for remaining in combinations(vertices, k):
        kept = frozenset(remaining)
        if not connected(kept, neighbors):
            facets.add(vertices - kept)
    require(len(facets) == 1890, "cut facet count")
    column = frozenset(v for v in vertices if position[v][1] == cols - 1)
    link = {facet - column for facet in facets if column <= facet}
    expected = {frozenset(e) for e in [(2, 6), (6, 12), (3, 9), (9, 13)]}
    require(link == expected, "link facets")
    orders = list(permutations(link))
    require(len(orders) == 24 and not any(map(is_shelling, orders)), "shelling test")
    print("1890 cut facets; link edges (2,6), (6,12), (3,9), (9,13); "
          "0 of 24 link orders are shellings.")


if __name__ == "__main__":
    main()
