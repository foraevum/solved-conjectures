"""Truncation in Question 7.2. No input files or nonstandard packages are needed."""
from itertools import combinations, product
from math import comb


def subsets(items):
    items = tuple(items)
    return (frozenset(s) for i in range(len(items) + 1) for s in combinations(items, i))


def h_vector(f):
    d = len(f) - 1
    return tuple(sum(f[i] * (-1)**(j-i) * comb(d-i, j-i) for i in range(j+1))
                 for j in range(d+1))


def truncated(d, g):
    E = frozenset(range(d + g))
    B = frozenset(range(d))
    R = tuple(sorted(E-B))
    independent = {s for s in subsets(E) if len(s) <= d}
    bases = {s for s in independent if len(s) == d}
    assert B in bases and all(B0-{e}|{f} in bases for B0 in bases
                              for e in B0 for f in E-B0)
    circuits = {s for s in subsets(E) if s not in independent
                and all(s-{e} in independent for e in s)}
    C = {e: next(s for s in circuits if s <= B|{e}) for e in R}
    tests = []
    for S in subsets(R):
        if not S:
            continue
        U = {v for v in E if sum(v in C[e] for e in S) == 1}
        tests.append(([(R.index(e), len(C[e]&U)) for e in S],
                      frozenset(U) in independent))
    # Each singleton is live and bounds its coordinate from above.
    assert all(([(i, d+1)], False) in tests for i in range(g))
    keep = {a for a in product(range(d+1), repeat=g)
            if all(not all(a[i]>=b for i,b in cond) or
                   (dead and all(a[i]==b for i,b in cond)) for cond,dead in tests)}
    histogram = tuple(sum(sum(a) == i for a in keep) for i in range(d+1))
    assert sum(histogram)==len(keep)
    assert histogram == (1,g) + tuple(g+comb(g,i) for i in range(2,d+1))
    return histogram, keep


def partitions(n):
    blocks = []
    def visit(i):
        if i == n:
            yield tuple(tuple(b) for b in blocks)
            return
        for b in blocks:
            b.append(i)
            yield from visit(i+1)
            b.pop()
        blocks.append([i])
        yield from visit(i+1)
        blocks.pop()
    yield from visit(0)


def rank2_duals(d, target):
    n = d+2
    full = (1<<n)-1
    scanned = 0
    for parts in partitions(n):
        if len(parts)<2:
            continue
        parts = [sum(1<<e for e in p) for p in parts]
        # I independent in dual iff E-I meets at least two parallel classes.
        f = [0]*(d+1)
        for s in range(1<<n):
            if sum(bool((full^s)&p) for p in parts)>=2:
                f[s.bit_count()]+=1
        assert h_vector(f) != target
        scanned += 1
    return scanned


def rank3_six(target):
    # On six points h1,h2 force every point and pair independent.
    # Build every simple rank-three line system. Nontrivial lines are
    # subsets of sizes 3..5 and two lines share at most one point.
    E = frozenset(range(6))
    lines = [s for s in subsets(E) if 3<=len(s)<=5]
    pairs = list(combinations(range(6),2))
    pairmasks = [sum(1<<i for i,p in enumerate(pairs) if set(p)<=s) for s in lines]
    counts = set()
    total = 0
    def extend(start, used, triples):
        nonlocal total
        total += 1
        counts.add(triples)
        for j in range(start,len(lines)):
            if not used & pairmasks[j]:
                extend(j+1, used|pairmasks[j], triples+comb(len(lines[j]),3))
    extend(0,0,0)
    assert 6 not in counts
    assert all(h_vector([1,6,15,20-t])!=target for t in counts)
    return total, sorted(counts)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    h, mon = truncated(3,3)
    tops = {v for v in mon if not any(v!=w and all(x<=y for x,y in zip(v,w)) for w in mon)}
    assert h==(1,3,6,4) and tops=={(3,0,0),(0,3,0),(0,0,3),(1,1,1)}
    print('U(3,6)',h,'line systems, attainable dependent triples:',rank3_six(h))
    h,_ = truncated(4,2)
    assert h==(1,2,3,2,2)
    print('U(4,6)',h,'labelled rank-two dual partitions screened:',rank2_duals(4,h))
    for d in range(2,8):
        for g in range(2,5):
            truncated(d,g)
    # Numerator obstruction at corank 2 and a coloop-free h-vector inequality
    # across the diagonal d=g+3, using the proven uniform formula.
    for d in range(4,101):
        H=(1,2)+tuple(2+comb(2,i) for i in range(2,d+1))
        assert H[4]-2*H[3]+H[2]==1
        # Invert the first five coefficients and count dependent faces.
        n = d + 2
        deficits = tuple(
            comb(n, j) - sum(H[i] * comb(d - i, j - i) for i in range(j + 1))
            for j in range(5)
        )
        assert deficits == (0, 0, 0, 2, 2 * d - 3)
        assert deficits[4] < 2 * (n - 3)
    for g in range(2,101):
        d=g+3
        assert g+comb(g,2)>g+comb(g,d-2)
    print('Verified both finite counterexamples and 18 uniform formula checks.')
