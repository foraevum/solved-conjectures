"""Reconstruct upper dual faces from graph connectivity and certify each free pair."""
from itertools import combinations, product
from math import comb


def subsets(n, size):
    return (sum(1 << v for v in vertices)
            for vertices in combinations(range(n), size))


def deletions(face):
    bits = face
    while bits:
        bit = bits & -bits
        yield face ^ bit
        bits ^= bit


def verify(n, k):
    neighbors = [sum(1 << ((v + step) % n) for step in (-2, -1, 1, 2))
                 for v in range(n)]

    def connected(face):
        pending = face & -face
        seen = 0
        while pending:
            bit = pending & -pending
            seen |= bit
            pending = (pending ^ bit) | (neighbors[bit.bit_length() - 1] & face & ~seen)
        return seen == face

    def encode(start, gaps):
        face = 1 << start
        for gap in gaps:
            start = (start + gap) % n
            face |= 1 << start
        return face

    def cofaces(face, level):
        return {face | (1 << i) for i in range(n)
                if not face & (1 << i) and face | (1 << i) in level}

    words = {encode(v, w): (v, w) for v in range(n)
             for w in product((1, 2), repeat=k - 1)}
    live = {face for face in subsets(n, k) if connected(face)}
    upper = {face for face in subsets(n, k + 1) if all(s in live for s in deletions(face))}
    assert len(words) == n * 2**(k - 1) and live == words.keys()
    assert upper == {encode(v, (1,) * k) for v in range(n)}
    assert not any(all(s in upper for s in deletions(face)) for face in subsets(n, k + 2))

    # Complement every dual level to obtain the primal face numbers.
    dual_sizes = [comb(n, s) if s < k else len(live) if s == k
                  else len(upper) if s == k + 1 else 0 for s in range(n + 1)]
    faces = [comb(n, s) - dual_sizes[n - s] for s in range(n + 1)]
    dim = n - k - 1
    assert max(s for s, count in enumerate(faces) if count) == dim + 1
    rank = comb(n - 1, k - 1) - n * (2**(k - 1) - 1)
    assert sum((-1 if s % 2 == 0 else 1) * count
               for s, count in enumerate(faces)) == (-1)**dim * rank

    for start in range(n):
        interval = encode(start, (1,) * k)
        ridge = interval ^ (1 << ((start + 1) % n))
        assert ridge in live and cofaces(ridge, upper) == {interval}
        upper.remove(interval)
        live.remove(ridge)

    def removal_key(face):
        _, gaps = words[face]
        twos = [i for i, gap in enumerate(gaps) if gap == 2]
        if len(twos) > 1:
            adjacent = [i for i in twos if i + 1 < len(gaps) and gaps[i + 1] == 2]
            first = adjacent[0] if adjacent else twos[0]
            prefix_sum = sum(sum(gaps[:j]) for j in range(len(gaps) + 1))
            return 0, prefix_sum, first + 1
        if twos:
            return 1, twos[0], twos[0]
        return 2, 0, 1

    used = set()
    for face in sorted(live, key=removal_key):
        start, gaps = words[face]
        index = removal_key(face)[2]
        ridge = face ^ (1 << ((start + sum(gaps[:index])) % n))
        assert ridge not in used and cofaces(ridge, live) == {face}
        used.add(ridge)
        live.remove(face)
    assert not live and not upper
    # Each used (k-1)-ridge now complements a (dim+1)-simplex.
    # Remove it with a free dim-face avoiding vertex zero. In dual
    # coordinates the latter is a k-set containing exactly one live ridge.
    remaining = used.copy()
    pruned = set()
    while remaining:
        owners = {}
        for lower in remaining:
            for x in range(n):
                bit = 1 << x
                if lower & bit:
                    continue
                candidate = lower | bit
                if not candidate & 1:
                    continue
                if candidate in owners:
                    owners[candidate] = None
                else:
                    owners[candidate] = lower
        chosen = {r: c for c, r in owners.items() if r is not None}
        assert chosen
        for lower, upper_face in chosen.items():
            assert upper_face not in pruned
            assert upper_face & 1 and upper_face.bit_count() == k
            assert lower & upper_face == lower
            pruned.add(upper_face)
            remaining.remove(lower)
    assert len(pruned) == n * (2**(k-1) - 1)
    # The surviving dim-faces through vertex zero form the cone on
    # the full (dim-1)-skeleton away from zero. All other surviving
    # dim-faces attach along their full boundaries.
    assert comb(n - 1, dim + 1) - len(pruned) == rank
    print(f"n={n} k={k}: {len(words)} dual free pairs, {len(pruned)} primal free pairs, dimension {dim}, multiplicity {rank}")


def verify_narrow_orbits(n, k):
    """Check one marked ridge per rotation orbit and all competing cofaces."""
    limit = (1 << n) - 1
    roots = {}
    for word in product((1, 2), repeat=k-1):
        twos = [j for j, h in enumerate(word) if h == 2]
        if twos == [0]:
            continue
        if len(twos) > 1:
            adjacent = [j for j in twos if j + 1 < k-1 and word[j + 1] == 2]
            deleted = 1 + (adjacent[0] if adjacent else twos[0])
        else:
            deleted = twos[0] if twos else 1
        at = 0
        ridge = 1
        for i, h in enumerate(word, 1):
            at += h
            if i != deleted:
                ridge |= 1 << at
        assert ridge not in roots
        roots[ridge] = word
    marked = {((r << shift) | (r >> (n - shift))) & limit
              for r in roots for shift in range(n)}
    assert len(marked) == n * (2**(k-1) - 1)
    exceptions = []
    for r, word in roots.items():
        if not any(all((sub | (1 << x)) not in marked for sub in deletions(r))
                   for x in range(n) if not r & (1 << x)):
            exceptions.append(word)
    if not exceptions:
        return len(roots)
    assert (n, k, exceptions) == (13, 5, [(1, 1, 2, 2)])
    live = marked.copy()
    rounds = []
    while live:
        owners = {}
        for r in live:
            for x in range(n):
                u = r | (1 << x)
                if u == r or not u & 1:
                    continue
                owners[u] = None if u in owners else r
        gone = set(owners.values()) - {None}
        assert gone
        rounds.append(len(gone))
        live -= gone
    assert rounds == [92, 92, 11]
    return len(roots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for k in range(4, 8):
        for n in range(2 * k + 3, 2 * k + 7):
            verify(n, k)
    narrow = [(n, k) for k in range(4, 13) for n in range(2*k + 3, 2*k + 8)]
    total = sum(verify_narrow_orbits(n, k) for n, k in narrow)
    print(f"Checked {total} rooted marked ridges across all {len(narrow)} small, narrow cases.")
