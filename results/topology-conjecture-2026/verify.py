"""Exhaustive finite checks of shedding in links of higher independence complexes.

Run with Python 3.10 or later. The default checks all unlabeled trees of orders
1 through 8, all admissible marked faces, all vertices, and radii 1 through n+1.
Use --max-order 9 for a larger census. Sparse cyclic graphs separately test
the obstruction certificate, which does not require a tree.
"""

import argparse
from collections import Counter
from itertools import combinations
from time import perf_counter


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def submasks(mask):
    subset = mask
    while True:
        yield subset
        if subset == 0:
            break
        subset = (subset - 1) & mask


def graph(order, edges):
    neighbors = [0] * order
    for u, v in edges:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
    return tuple(neighbors)


def components(neighbors, mask):
    while mask:
        frontier = mask & -mask
        part = frontier
        while frontier:
            adjacent = 0
            for u in vertices(frontier):
                adjacent |= neighbors[u]
            frontier = adjacent & mask & ~part
            part |= frontier
        yield part
        mask ^= part


def tree_code(neighbors):
    def rooted(u, parent):
        return tuple(sorted(rooted(w, u) for w in vertices(neighbors[u])
                            if w != parent))

    return min(rooted(u, -1) for u in range(len(neighbors)))


def tree_levels(max_order):
    trees = [(0,)]
    for n in range(1, max_order + 1):
        yield trees
        if n == max_order:
            break
        next_trees = {}
        for neighbors in trees:
            for u in range(n):
                grown = list(neighbors) + [1 << u]
                grown[u] |= 1 << n
                grown = tuple(grown)
                next_trees.setdefault(tree_code(grown), grown)
        trees = list(next_trees.values())


def literal_link_verdict(link, candidate):
    """A deletion facet that also lies in the vertex link witnesses failure."""
    bit = 1 << candidate
    if bit not in link:
        return None
    deletion = sorted((face for face in link if not face & bit),
                      key=int.bit_count, reverse=True)
    facets = []
    for face in deletion:
        if all(face & facet != face for facet in facets):
            facets.append(face)
    return all((face | bit) not in link for face in facets)


def branch_table(neighbors, root, parent, marked, radius):
    """Return omitted-parent sizes and occupied (total size, inside size) states."""
    children = [branch_table(neighbors, w, root, marked, radius)
                for w in vertices(neighbors[root]) if w != parent]
    occupied = {}
    for total in range(1, radius + 1):
        sizes = {1}
        for omitted_child, occupied_child in children:
            options = occupied_child[total].copy()
            if total in omitted_child:
                options.add(0)
            sizes = {a + b for a in sizes for b in options if a + b <= total}
        occupied[total] = sizes

    omitted = set()
    if not (marked & (1 << root)):
        maximum = 0
        for omitted_child, occupied_child in children:
            options = {k for k in occupied_child if k in occupied_child[k]}
            if 0 in omitted_child:
                options.add(0)
            if not options:
                break
            maximum += max(options)
        else:
            omitted = {outside for outside in range(radius + 1)
                       if outside + maximum >= radius}
    return omitted, occupied


def tree_verdict(neighbors, marked, candidate, radius):
    bit = 1 << candidate
    if marked & bit:
        return None
    # The components meeting the candidate are disjoint in a tree.
    attached = sum(component.bit_count() for component in components(neighbors, marked)
                   if component & neighbors[candidate])
    if 1 + attached > radius:
        return None
    minimum = 0
    for root in vertices(neighbors[candidate]):
        omitted, occupied = branch_table(neighbors, root, candidate, marked, radius)
        contact = {k for k in occupied if k in occupied[k]}
        if 0 in omitted:
            contact.add(0)
        if not contact:
            raise AssertionError("A marked admissible branch has no maximal extension")
        minimum += min(contact)
    return minimum >= radius


def obstruction_verdict(circuits, marked, candidate):
    """Find simultaneous blocking certificates using only forbidden connected sets."""
    bit = 1 << candidate
    incident = [d ^ bit for d in circuits if d & bit]
    if marked & bit or any(d & marked == d for d in incident):
        return None
    other = [e for e in circuits if not e & bit]
    blockers = {}
    seed_pool = 0
    for d in incident:
        for x in vertices(d & ~marked):
            if x not in blockers:
                blockers[x] = [e ^ (1 << x) for e in other if e & (1 << x)]
                for residual in blockers[x]:
                    seed_pool |= residual
    # A seed may include extra vertices. After choosing witnesses, discarding
    # unused vertices preserves admissibility and every chosen obstruction.
    for extra in submasks(seed_pool & ~marked):
        seed = marked | extra
        if any(seed & e == e for e in other) or any(seed & d == d for d in incident):
            continue
        blocked = 0
        for x, residuals in blockers.items():
            if not seed & (1 << x) and any(seed & e == e for e in residuals):
                blocked |= 1 << x
        if all(d & blocked for d in incident):
            return False
    return True


def check_graph(neighbors, tree):
    n = len(neighbors)
    sizes = [max((part.bit_count() for part in components(neighbors, mask)), default=0)
             for mask in range(1 << n)]
    counts = Counter()
    for r in range(1, n + 2):
        good = {mask for mask, size in enumerate(sizes) if size <= r}
        circuits = [mask for mask, size in enumerate(sizes)
                    if size == r + 1 and mask.bit_count() == r + 1]
        for marked in good:
            link = {mask ^ marked for mask in good if mask & marked == marked}
            for v in range(n):
                expected = literal_link_verdict(link, v)
                certificate = obstruction_verdict(circuits, marked, v)
                if expected != certificate or (
                        tree and tree_verdict(neighbors, marked, v, r) != expected):
                    raise AssertionError((neighbors, r, marked, v, expected, certificate))
                label = {True: "shedding", False: "non-shedding", None: "nonvertex"}[expected]
                counts[label] += 1
    return counts


def cyclic_fixtures():
    yield graph(3, [(0, 1), (1, 2), (2, 0)])
    yield graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    yield graph(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)])
    yield graph(6, [(0, 1), (1, 2), (2, 0), (3, 4)])
    yield graph(5, [(u, v) for u, v in combinations(range(5), 2) if u < 2 <= v])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=8)
    args = parser.parse_args()
    if args.max_order < 1:
        parser.error("--max-order must be positive")
    start = perf_counter()
    total = Counter()
    known = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106]
    for n, trees in enumerate(tree_levels(args.max_order), 1):
        if n <= len(known) and len(trees) != known[n - 1]:
            raise AssertionError("Unexpected number of tree isomorphism classes")
        count = Counter()
        for tree in trees:
            count.update(check_graph(tree, tree=True))
        total.update(count)
        print(f"order {n}: {len(trees)} trees, {sum(count.values())} cases", flush=True)
    print(f"tree cases {sum(total.values())}: {dict(total)}")
    cyclic = Counter()
    for fixture in cyclic_fixtures():
        cyclic.update(check_graph(fixture, tree=False))
    print(f"cyclic cases {sum(cyclic.values())}: {dict(cyclic)}")
    print(f"all checks passed in {perf_counter() - start:.2f} seconds")


if __name__ == "__main__":
    main()
