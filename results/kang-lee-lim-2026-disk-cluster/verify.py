#!/usr/bin/env python3
"""Single-curve disk specialization. Python 3.9+, standard library, exact integers."""
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, gcd

ONE = (1,)


def edge(i, j):
    return (i, j) if i < j else (j, i)


def add(a, b):
    n = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(n))


def mul(a, b):
    if a == ONE:
        return b
    if b == ONE:
        return a
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return tuple(result)


def primitive(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return ()
    content = reduce(gcd, p, 0)
    return tuple(x // content for x in p)


def rem(a, b):
    """Remainder up to positive scale, preserving every Sturm sign."""
    while len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] if b[-1] > 0 else -a[-1]
        r = [abs(b[-1]) * v for v in a]
        for j, v in enumerate(b):
            r[shift + j] -= c * v
        a = primitive(r)
    return a


def variations(values):
    signs = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


@lru_cache(None)
def certify(p):
    """Count distinct negative roots with Sturm and test normalized Newton inequalities."""
    assert p and all(x > 0 for x in p), p
    d = len(p) - 1
    for i in range(1, d):
        assert p[i]**2 * comb(d, i - 1) * comb(d, i + 1) >= (
            p[i-1] * p[i+1] * comb(d, i)**2), p
    if not d:
        return
    seq = [primitive(p), primitive(i * p[i] for i in range(1, d + 1))]
    while True:
        r = rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append(tuple(-x for x in r))
    # For a non-square-free polynomial the Sturm chain has a common gcd.
    # Dividing all entries by it changes no sign variation at these endpoints.
    negative = variations(h[-1] * (-1)**(len(h)-1) for h in seq)
    negative -= variations(h[0] for h in seq)
    distinct = d - (len(seq[-1]) - 1)
    assert negative == distinct, (p, negative, distinct)


def colors(n, left, right):
    assert 0 <= left < right < n and 2 <= right-left <= n-2
    return tuple(int(left < v <= right) for v in range(n))


def advance(a, b, lo_color, hi_color, new_color):
    if lo_color != hi_color and new_color:
        if lo_color:
            b = (0,) + b
        else:
            a = (0,) + a
    return add(a, b)


def strip_poly(steps, col):
    a = b = ONE
    lo, hi = 1, len(col)-1
    for right in steps:
        k = hi-1 if right else lo+1
        value = advance(a, b, col[lo], col[hi], col[k])
        if right:
            hi, b = k, value
        else:
            lo, a = k, value
    assert hi == lo + 2
    return advance(a, b, col[lo], col[hi], col[lo+1])


@lru_cache(None)
def triangulations(lo, hi):
    if hi - lo < 2:
        return ((),)
    return tuple(left + right + ((lo, mid, hi),)
                 for mid in range(lo+1, hi)
                 for left in triangulations(lo, mid)
                 for right in triangulations(mid, hi))


class Seed:
    """Geometric input. Vertex labels increase counterclockwise."""
    def __init__(self, n, diagonals):
        self.n = n
        self.diags = tuple(diagonals)
        self.index = {e: i for i, e in enumerate(self.diags)}
        assert len(self.index) == n-3
        self.edges = set(self.diags) | {edge(i, (i+1) % n) for i in range(n)}
        assert len(self.edges) == 2*n-3
        for (a,b),(c,d) in combinations(self.diags, 2):
            assert 0 <= a < b < n and 0 <= c < d < n
            assert not (a<c<b<d or c<a<d<b)
        triangles = [t for t in combinations(range(n), 3)
                     if all(e in self.edges for e in combinations(t, 2))]
        assert len(triangles) == n-2
        self.quads = []
        for a,c in self.diags:
            vs = [v for v in range(n) if edge(a,v) in self.edges and edge(c,v) in self.edges]
            assert len(vs) == 2
            b, = [v for v in vs if a<v<c]
            d, = [v for v in vs if not a<v<c]
            self.quads.append((a,b,c,d))
        size = len(self.diags)
        self.principal = [[0]*size for _ in range(size)]
        for a,b,c in triangles:
            sides = [(a,b),(b,c),(a,c)]
            for u,v in zip(sides, sides[1:] + sides[:1]):
                if u in self.index and v in self.index:
                    i,j = self.index[u],self.index[v]
                    self.principal[i][j] -= 1
                    self.principal[j][i] += 1

    def extended(self, col):
        row = []
        for a,b,c,d in self.quads:
            # S and Z configurations. The two other kinds of passage give zero.
            sides = [col[a]^col[b], col[b]^col[c], col[c]^col[d], col[d]^col[a]]
            row.append(int(sides == [0,1,0,1]) - int(sides == [1,0,1,0]))
        return self.principal + [row]

    def path(self, s, t):
        """Crossed edges are nested intervals after rotation to the starting vertex."""
        assert 0 <= s < t < self.n
        position = lambda i: (i-s) % self.n
        intervals = [(tuple(sorted((position(a),position(b)))), k)
                     for k,(a,b) in enumerate(self.diags)]
        hits = [(lo,hi,k) for (lo,hi),k in intervals if 0<lo<position(t)<hi]
        hits.sort(key=lambda item: item[1]-item[0],reverse=True)
        if not hits:
            assert (s,t) in self.edges
        for (a,b,_),(c,d,_) in zip(hits,hits[1:]):
            assert a<=c<d<=b and ((a==c) != (b==d))
        return hits

    def transfer(self, s, t, hits, col):
        if not hits:
            return ONE
        rotated = [col[(s+i) % self.n] ^ col[s] for i in range(self.n)]
        a = b = ONE
        for (lo,hi,_),(new_lo,new_hi,_) in zip(hits,hits[1:]):
            k = new_lo if new_lo != lo else new_hi
            value = advance(a,b,rotated[lo],rotated[hi],rotated[k])
            if new_lo != lo:
                a = value
            else:
                b = value
        lo,hi,_ = hits[-1]
        return advance(a,b,rotated[lo],rotated[hi],rotated[t-s])


def geometric_shift(s, t, hits, col, frozen):
    """Check each quadrilateral shear and return the Laurent shift of its fence sum."""
    if not hits:
        return 0
    colors = [col[(s+i) % len(col)] ^ col[s] for i in range(len(col))]
    outside = 0
    correction = 0
    shift = 0
    for i, (lo, hi, tile) in enumerate(hits):
        following = hits[i+1] if i+1 < len(hits) else None
        if following is None:
            inside = t-s
        else:
            new_lo, new_hi, _ = following
            inside = new_lo if new_lo != lo else new_hi
        a, b, c, d = (colors[v] for v in (lo, hi, inside, outside))
        shear_twice = (c ^ b) + (d ^ a) - (a ^ c) - (b ^ d)
        assert shear_twice == 2 * frozen[tile]
        diagonals = c + (a ^ b)
        twice_u = diagonals - a - (c ^ b)
        twice_v = diagonals - b - (a ^ c)
        assert twice_u in (0, 2) and twice_v in (0, 2)
        u, v = twice_u // 2, twice_v // 2
        shift += correction - u
        if following is not None:
            lower_changes = following[0] != lo
            outside = lo if lower_changes else hi
            correction = 0 if lower_changes else u
    return shift


def fence_polynomial(hits, shear, shift):
    """Weighted order ideals, or equivalently snake-graph perfect matchings."""
    if not hits:
        return ONE
    outside = {0: 1}
    inside = {shear[hits[0][2]]: 1}
    for (lo, _, _), (next_lo, _, k) in zip(hits, hits[1:]):
        total = outside.copy()
        for degree, count in inside.items():
            total[degree] = total.get(degree, 0) + count
        # When the upper endpoint survives, selecting the new tile
        # requires that its predecessor was selected.
        if lo != next_lo:
            outside = total
        else:
            inside = total
        inside = {degree + shear[k]: count for degree, count in inside.items()}
    total = outside.copy()
    for degree, count in inside.items():
        total[degree] = total.get(degree, 0) + count
    assert min(total) == shift
    return tuple(total.get(degree, 0) for degree in range(shift, max(total) + 1))


def matrix_polynomial(matrix, flips):
    """Fomin-Zelevinsky mutation of the extended seed, independent of the transfer."""
    n = len(matrix)-1
    values = [ONE]*n + [(0,1)]
    result = ONE
    for k in flips:
        assert values[k] == ONE  # Each crossed initial diagonal is flipped exactly once.
        plus = minus = ONE
        for row, v in zip(matrix, values):
            for _ in range(max(row[k], 0)):
                plus = mul(plus, v)
            for _ in range(max(-row[k], 0)):
                minus = mul(minus, v)
        values[k] = result = add(plus, minus)
        matrix = [[-x if i==k or j==k else
                   x + max(row[k],0)*max(matrix[k][j],0)
                     - max(-row[k],0)*max(-matrix[k][j],0)
                   for j,x in enumerate(row)] for i,row in enumerate(matrix)]
    return result


def verify_examples():
    # The first tuple in each line lists the five initial diagonals in the paper's order.
    examples = [
        (8, [(1,7),(1,6),(1,5),(2,5),(2,4)], (3,7), (0,3)),
        (8, [(1,7),(1,6),(2,6),(3,6),(4,6)], (3,7), (0,5)),
        (12, [(4,7),(4,6),(4,8),(3,8),(2,8),(2,9),(1,9),(1,10),(1,11)],
         (5,11), (0,5)),
    ]
    printed_matrices = [
        [[0,-1,0,0,0],[1,0,-1,0,0],[0,1,0,1,0],[0,0,-1,0,-1],
         [0,0,0,1,0],[-1,0,1,-1,1]],
        [[0,-1,0,0,0],[1,0,1,0,0],[0,-1,0,1,0],[0,0,-1,0,1],
         [0,0,0,-1,0],[-1,1,0,-1,0]],
    ]
    observed = []
    for i,(n,diags,lam,target) in enumerate(examples):
        seed = Seed(n,diags)
        col = colors(n,*lam)
        path = seed.path(*target)
        flips = [k for _,_,k in path]
        matrix = seed.extended(col)
        p = matrix_polynomial(matrix, flips)
        assert p == seed.transfer(*target,path,col) == fence_polynomial(
            path, matrix[-1], geometric_shift(*target, path, col, matrix[-1]))
        if i<2:
            assert flips == list(range(5))
            assert p == matrix_polynomial(printed_matrices[i],flips)
        certify(p)
        observed.append(p)
    assert observed == [(3,6,2), (2,5,2), (5,22,26,8)]
    printed = (2,5,9,12,11,10,6,4,2)
    assert printed[6]**2 - printed[5]*printed[7] == -4
    print("Figures 14, 15, 17, coefficients in ascending order:",observed)
    print("Figure 17 drawn value at 1:",sum(observed[2]),"printed value:",sum(printed))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all certificate checks execute.")
    verify_examples()
    full = 0
    for n in range(4,9):
        arcs = [(a,b) for a,b in combinations(range(n),2) if 2<=b-a<=n-2]
        boundary = {edge(i,(i+1)%n) for i in range(n)}
        trees = triangulations(0,n-1)
        assert len(trees) == comb(2*(n-2),n-2)//(n-1)
        seen = set()
        for tree in trees:
            diags = frozenset(e for tri in tree for e in combinations(tri,2)) - boundary
            assert diags not in seen
            seen.add(diags)
            seed = Seed(n, sorted(diags))
            paths = [(s,t,seed.path(s,t)) for s,t in arcs]
            for lam in arcs:
                col = colors(n,*lam)
                matrix = seed.extended(col)
                for s,t,hits in paths:
                    p = matrix_polynomial(matrix,(k for _,_,k in hits))
                    assert p == seed.transfer(s,t,hits,col) == fence_polynomial(
                        hits, matrix[-1], geometric_shift(s, t, hits, col, matrix[-1]))
                    certify(p)
                    full += 1
    assert full == 62299
    print("All labeled (triangulation, curve, diagonal) triples, n=4..8:",full)
    strips = 0
    for n in range(4,17):
        cuts = [colors(n,a,b) for a,b in combinations(range(n),2) if 2<=b-a<=n-2]
        for steps in product((False,True),repeat=n-4):
            for col in cuts:
                certify(strip_poly(steps,col))
                strips += 1
    assert strips == 745472
    assert certify.cache_info().currsize == 124389
    print("All rooted strip word and genuine cut pairs, n=4..16:",strips)
    print("Distinct polynomials checked with Sturm and Newton:",certify.cache_info().currsize)
    print("PASS")


if __name__ == "__main__":
    main()
