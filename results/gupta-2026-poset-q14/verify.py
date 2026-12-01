"""Exact uniform linear-extension majority graphs and an unbounded family."""
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb

def closure(pred):
    closed = list(pred)
    assert all(0 <= row < 1 << len(pred) for row in pred)
    for k in range(len(pred)):
        for j in range(len(pred)):
            if closed[j] >> k & 1:
                closed[j] |= closed[k]
    assert all(not row >> j & 1 for j,row in enumerate(closed))
    return closed


def finite_order():
    c, x, y = list(range(25)), list(range(25,30)), list(range(30,34))
    pred = [0]*34
    edges = [(chain[i], chain[i+1]) for chain in (c,x,y) for i in range(len(chain)-1)]
    for chain, bounds in [(x, [(0,17),(0,26),(20,21),(0,23),(17,22)]),
                          (y, [(1,12),(5,8),(6,26),(8,26)])]:
        for v,(lo,hi) in zip(chain,bounds):
            if lo:
                edges.append((c[lo-1],v))
            if hi <= len(c):
                edges.append((v,c[hi-1]))
    for a,b in edges:
        pred[b] |= 1 << a
    return closure(pred), (c[12],c[13],x[1],y[2])


def ideal_dp(pred):
    """Count paths from both ends of the reachable-ideal lattice."""
    levels = [{0: 1}]
    full = (1 << len(pred)) - 1
    outgoing = {}
    for _ in pred:
        level = {}
        for s, count in levels[-1].items():
            choices = []
            for j, p in enumerate(pred):
                if not s >> j & 1 and p & s == p:
                    dest = s | 1 << j
                    choices.append((j, dest))
                    level[dest] = level.get(dest, 0) + count
            outgoing[s] = choices
        levels.append(level)
    suffix = {full: 1}
    before = [[0]*len(pred) for _ in pred]
    for level in reversed(levels[:-1]):
        for s, prefix in level.items():
            suffix[s] = sum(suffix[t] for _,t in outgoing[s])
            for j, dest in outgoing[s]:
                weight = prefix * suffix[dest]
                remaining = full ^ dest
                while remaining:
                    b = remaining & -remaining
                    before[j][b.bit_length()-1] += weight
                    remaining ^= b
    total = levels[-1][full]
    assert suffix[0] == total
    assert all(before[x][y] + before[y][x] == total
               for x in range(len(pred)) for y in range(x))
    return total, before


def independent_grid():
    """Second specification and recurrence: three prefix lengths, plus a requested pair."""
    chains = (list(range(25)),list(range(25,30)),list(range(30,34)))
    c,x,y = chains
    cross = [(y[1],c[7]),(x[0],c[16]),(x[2],c[20]),(x[4],c[21]),(c[19],x[2]),
             (c[0],y[0]),(c[4],y[1]),(c[5],y[2]),(c[7],y[3])]
    where = {v:(j, i+1) for j, chain in enumerate(chains) for i,v in enumerate(chain)}
    def count(extra=()):
        requires = [[] for _ in range(34)]
        for u,v in cross + list(extra):
            requires[v].append(where[u])
        @cache
        def visit(a,b,c):
            current = (a,b,c)
            if current == (25,5,4):
                return 1
            total = 0
            for j,chain in enumerate(chains):
                if current[j] < len(chain):
                    v = chain[current[j]]
                    if all(current[i] >= t for i,t in requires[v]):
                        total += visit(a+(j==0), b+(j==1), c+(j==2))
            return total
        return visit(0,0,0)
    return count


def cycle_spectrum(graph):
    """Enumerate each simple cycle from its least vertex inside its SCC."""
    n = len(graph)
    reach = [set(row) | {x} for x,row in enumerate(graph)]
    for k in range(n):
        for row in reach:
            if k in row:
                row.update(reach[k])
    components = {tuple(y for y in range(n) if y in reach[x] and x in reach[y])
                  for x in range(n)}
    cycles = set()
    for vertices in components:
        if len(vertices) < 3:
            continue
        inside = set(vertices)
        for x in vertices:
            def walk(path):
                for y in graph[path[-1]] & inside:
                    if y == x and len(path) >= 3:
                        cycles.add(tuple(path))
                    elif y > x and y not in path:
                        walk(path + [y])
            walk([x])
    return {len(c) for c in cycles}, sorted(v for v in components if len(v) > 1), cycles


def ranks(pred, mark):
    """Independent direct enumeration of the short arm's linear extensions."""
    hist = Counter()
    def append(word, s):
        if len(word) == len(pred):
            hist[word.index(mark)+1] += 1
        for j,p in enumerate(pred):
            if not s >> j & 1 and not p & ~s:
                append(word + [j], s | 1 << j)
    append([], 0)
    return [hist[k] for k in range(1,len(pred)+1)]


def cdf(hist, q):
    n = len(hist)
    return sum(Fraction(w, sum(hist)) * sum(comb(n,i)*q**i*(1-q)**(n-i)
               for i in range(k, n+1)) for k,w in enumerate(hist, 1))


def arm_chain_counts(hist, predecessors, successors):
    """Return the two orientation counts after deleting the other arm."""
    before = after = cumulative = 0
    for h in range(7):
        if h:
            cumulative += hist[h - 1]
        placements = comb(predecessors + h, h) * comb(successors + 6 - h, 6 - h)
        before += cumulative * placements
        after += (sum(hist) - cumulative) * placements
    assert before + after == sum(hist) * comb(predecessors + successors + 7, 6)
    return before, after


def check():
    pred, witness = finite_order()
    total, before = ideal_dp(pred)
    assert len(pred) == 34 and total == 4225719
    grid = independent_grid()
    assert grid() == total
    for x in range(len(pred)):
        for y in range(x+1,len(pred)):
            assert grid([(x,y)]) == before[x][y]
    graph = [{y for y,num in enumerate(row) if num*2 > total} for row in before]
    restricted = [{y for y in row if not pred[y] >> x & 1 and not pred[x] >> y & 1}
                  for x,row in enumerate(graph)]
    spec, scc, cycles = cycle_spectrum(graph)
    ispec, iscc, _ = cycle_spectrum(restricted)
    assert spec == {3,4} and ispec == {3}
    assert scc == iscc == [tuple(sorted(witness))]
    assert witness in cycles
    pairs = list(zip(witness, witness[1:]+witness[:1]))
    assert [before[x][y] for x,y in pairs] == [4225719,2118018,2112939,2112915]
    print('extensions',total,'cycle',pairs)
    print('winning numerators',[(x,y,before[x][y]) for x in witness for y in witness
                                if before[x][y]*2>total])
    print('cyclic SCC',scc,'spectra',sorted(spec),sorted(ispec))
    # A common independent-chain construction for the infinite-family corollary.
    arm_a = (0,1,0,4,8,18)
    arm_b = (0,1,1,4,8,16)
    aa, bb = ranks(arm_a,1), ranks(arm_b,1)
    u,v = Fraction(7,12), Fraction(10,17)
    assert aa == [0,1,2,3,4,0] and bb == [0,1,1,1,1,1]
    p0, counts = ideal_dp(closure(list(arm_a) + [row << 6 for row in arm_b]))
    assert Fraction(counts[1][7], p0) == Fraction(2327,4620)
    assert cdf(bb,u) > Fraction(1,2) > cdf(aa,v) and v-u == Fraction(1,204)
    ordered = [6,2,0,8,3,9,7,1,4,10,11,5]
    lower = [109,173,246,292,419,483,582,589,664,675,865,890]
    for ix,(label,lo) in enumerate(zip(ordered,lower)):
        h = ranks(arm_a if label < 6 else arm_b, label % 6)
        assert cdf(h,Fraction(lo,1000)) < Fraction(1,2) < cdf(h,Fraction(lo+1,1000))
        for other in ordered[ix+1:]:
            assert 2*counts[label][other] != p0
            assert (2*counts[label][other] < p0) == ((label,other) == (7,1))
    assert p0 == 46200
    # Illustrations of the growing integer band used in the Lean proof.
    for q in (0, 22, 200):
        for remainder in (0, 101, 203):
            n = 204 * (1_000_000 + q) + remainder
            for offset in range(q + 1):
                i = 119_000_000 + 119 * q + offset
                left_a, right_a = arm_chain_counts(aa, i, n - 1 - i)
                left_b, right_b = arm_chain_counts(bb, i, n - 1 - i)
                assert left_a < right_a and left_b > right_b
    print('infinite family CDFs',cdf(bb,u),cdf(aa,v),'P(a<b)',Fraction(counts[1][7],p0))



if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    check()
