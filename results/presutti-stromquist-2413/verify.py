#!/usr/bin/env python3
"""Exact rational certificate for the density of 2413. Standard library only."""

from fractions import Fraction
from itertools import combinations, groupby, permutations, product
from math import comb, isqrt

Q = 10**6
A, B, E, N = 164580, 174230, 100, 64
PRINTED_UPPER = Fraction(1047360252660355, 10**16)
K = (2 * (B - A) - B + 3 * Q // 2) ** 2 - (B - Q // 2) ** 2


def curve(x):
    return x - 3 * Q // 2 + isqrt((x - Q // 2) ** 2 + K)


def polygon(e, intervals):
    # Each vertex has common coordinate denominator Q. The small plateau
    # ends at the first lattice x where the rounded mixed curve recovers.
    height = 2 * (B + e - A)
    lo, hi = B + e, Q // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if curve(mid) < height:
            lo = mid + 1
        else:
            hi = mid
    c = lo
    assert curve(c) == height and B + e <= c < Q // 2
    nodes = [(0, 0), (A, 0), (B + e, height)]
    if c != B + e:
        nodes.append((c, height))
    for i in range(1, intervals + 1):
        t = c + i * (Q // 2 - c) // intervals
        nodes.append((t, curve(t)))
    return nodes


def phi_half(nodes, q=Q):
    # Theorem 7.2. Exact cubic 3/8 quadrature with integer accumulators.
    r = 3 * q
    area2 = total = 0
    for (a, u), (b, v) in zip(nodes, nodes[1:]):
        d = b - a
        assert d > 0 and 0 <= v - u <= 2 * d
        area2 += d * (u + v)
        for k, weight in enumerate((1, 3, 3, 1)):
            t = (3 - k) * a + k * b
            y = (3 - k) * u + k * v
            num = (12 * t - 3 * r) * y * r + (6 * t - 9 * r) * y * y - 2 * y**3
            total += d * weight * num
    j = Fraction(area2, 2 * q**2)
    return Fraction(3, 32) + 3 * j * j + Fraction(total, 32 * q * r**3)


def phi_full(nodes):
    # Independent check from the unreduced Theorem 7.1 on [0,1].
    # Simpson's three-point rule is exact for each cubic piece.
    full = nodes + [(Q - x, Q - 2 * x + y) for x, y in nodes[-2::-1]]
    assert full[0] == (0, 0) and full[-1] == (Q, Q)
    area2 = total = 0
    r = 2 * Q
    for (a, u), (b, v) in zip(full, full[1:]):
        d = b - a
        assert d > 0 and 0 <= v - u <= 2 * d and 0 <= u <= v <= Q
        area2 += d * (u + v)
        for t, y, w in ((2 * a, 2 * u, 1), (a + b, u + v, 4), (2 * b, 2 * v, 1)):
            total += d * w * ((6 * t - 9 * r) * y * y - 2 * y**3)
    area = Fraction(area2, 2 * Q**2)
    return Fraction(5, 32) + Fraction(3, 4) * area**2 + Fraction(total, 48 * Q * r**3)


def direct_pattern_probability(nodes):
    """Count ordered four-point samples directly, without a rate formula."""
    full = nodes + [(Q - x, Q - 2 * x + y) for x, y in nodes[-2::-1]]
    # The central-x pair and central-y pair each have probability 1/2.
    # Within either pair the middle-band coordinate is uniform. Its two
    # colors have interval masses dy/(2Q) and (2*dx-dy)/(2Q).
    words = [w for k in range(5) for w in product((0, 1), repeat=k)]
    weights = dict.fromkeys(words, 0)
    weights[()] = 1
    steps = []
    for w in reversed(words[1:]):
        updates = []
        for j in range(1, len(w) + 1):
            ones = sum(w[-j:])
            updates.append((w[:-j], comb(len(w), j), j - ones, ones))
        steps.append((w, updates))
    for (u, y), (v, z) in zip(full, full[1:]):
        a, b = z - y, 2 * (v - u) - (z - y)
        powers = {(i, j): a**i * b**j for i in range(5) for j in range(5 - i)}
        for w, updates in steps:
            weights[w] += sum(weights[pre] * c * powers[i, j] for pre, c, i, j in updates)
    for k in range(5):
        assert sum(weights[w] for w in words if len(w) == k) == (2 * Q) ** k
    count = 0
    for w in words:
        k = len(w)
        for z in product((0, 1), repeat=4 - k):
            points = [(10 + i, (25 if color else 5) - i) for i, color in enumerate(w)]
            points += [((0 if color else 20) + i, 10 + i) for i, color in enumerate(z)]
            values = [y for x, y in sorted(points)]
            if values[2] < values[0] < values[3] < values[1]:
                count += comb(4, k) * weights[w] * weights[z]
    return Fraction(count, 16 * (2 * Q) ** 4)


def exact_rate(nodes, pure):
    assert nodes[0] == (0, 0) and nodes[-1][0] == Q // 2
    # Disjoint bubble coordinate projections and simple pattern.
    p = (2, 4, 1, 3)
    assert all(
        max(p[i : i + k]) - min(p[i : i + k]) != k - 1 for k in (2, 3) for i in range(5 - k)
    )

    # Every axis-aligned recursion rectangle is isolated from the outside
    # in x and in y. Check its projections against all four supports,
    # splitting each at the rational endpoints of all nonzero pieces.
    def rotate(x, y, k):
        for _ in range(k):
            x, y = 4 * Q - y, x
        return x, y

    full = nodes + [(Q - x, Q - 2 * x + y) for x, y in nodes[-2::-1]]
    bubbles = []
    heights = dict(nodes)
    for l, r, k in pure:
        assert 0 <= l < r < Q // 2 and k in (0, 2)
        assert heights[r] - heights[l] == (2 if k == 0 else 0) * (r - l)
        # Top segment has reversed bottom parameter under 180-deg rotation.
        u, v = (Q - r, Q - l) if k == 2 else (l, r)
        for arm in range(4):
            x, y = rotate(Q + 2 * u, Q - u, k + arm)
            z, w = rotate(Q + 2 * v, Q - v, k + arm)
            bubbles.append((min(x, z), max(x, z), min(y, w), max(y, w)))
    for i, box in enumerate(bubbles):
        l, r, b, t = box
        for ll, rr, bb, tt in bubbles[i + 1 :]:
            assert (rr <= l or r <= ll) and (tt <= b or t <= bb)
    masses = [0] * len(bubbles)
    for (u, fu), (v, fv) in zip(full, full[1:]):
        if fu == fv:
            continue
        for arm in range(4):
            x, y = rotate(Q + 2 * u, Q - u, arm)
            z, w = rotate(Q + 2 * v, Q - v, arm)
            xl, xr, yb, yt = min(x, z), max(x, z), min(y, w), max(y, w)
            for i, (l, r, b, t) in enumerate(bubbles):
                hitx, hity = xl < r and xr > l, yb < t and yt > b
                assert hitx == hity
                if hitx:
                    assert l <= xl <= xr <= r and b <= yb <= yt <= t
                    masses[i] += fv - fu
    assert masses == [2 * (r - l) for l, r, k in pure for _ in range(4)]
    assert 0 < sum(masses) < 4 * Q  # An individual point eventually exits recursion.
    block_mass = sum(Fraction(m, 4 * Q) ** 4 for m in masses)
    assert block_mass == Fraction(sum((r - l) ** 4 for l, r, k in pure), 4 * Q**4) < 1
    base = phi_half(nodes)
    assert base == phi_full(nodes) == direct_pattern_probability(nodes)
    return base / (1 - block_mass)


def digits(x, places):
    scale = 10**places
    k = x.numerator * scale // x.denominator
    return f"{k//scale}.{k%scale:0{places}d}"


def check_deformation(short, rate):
    """Exercise the local proof with a linear mixed arc and exact rationals."""
    old = [(Fraction(x, Q), Fraction(y, Q)) for x, y in short]
    a, b = old[1][0], old[2][0]
    height = old[2][1]
    slope = (old[3][1] - height) / (old[3][0] - b)
    e = Fraction(1, 10**11)
    c = b + 2 * e / slope
    assert Fraction(1, 2) < slope < 1 and b + e < c < old[3][0]
    assert 80 * e < rate * (b - a) ** 3
    new = old[:3] + [(b + e, height + 2 * e), (c, height + 2 * e)] + old[3:]

    def base(points):
        j = integral = Fraction(0)

        def f(t, y):
            return (
                (3 * t - Fraction(3, 4)) * y
                + (3 * t / 2 - Fraction(9, 4)) * y * y
                - y**3 / 2
            )

        for (t, y), (u, z) in zip(points, points[1:]):
            j += (u - t) * (y + z) / 2
            integral += (u - t) * (f(t, y) + 4 * f((t + u) / 2, (y + z) / 2) + f(u, z)) / 6
        return Fraction(3, 32) + 3 * j * j + integral

    assert base(old) + rate * (a**4 + (b - a) ** 4) / 4 == rate
    assert abs(base(new) - base(old)) <= 80 * e**2
    assert base(new) + rate * (a**4 + (b + e - a) ** 4) / 4 > rate


def verify_polygons():
    short = [
        (1000 * t, 1000 * y)
        for t, y in [(0, 0), (165, 0), (175, 20), (337, 152), (500, 305)]
    ]
    nodes = polygon(E, N)
    c = nodes[3][0]
    assert c == 174494
    short_rate = exact_rate(short, [(0, 165000, 2), (165000, 175000, 0)])
    check_deformation(short, short_rate)
    density = exact_rate(nodes, [(0, A, 2), (A, B + E, 0), (B + E, c, 2)])
    for name, rate in [("short", short_rate), ("strong", density)]:
        print(name, rate)
        print("decimal, truncated =", digits(rate, 33))
    assert density > Fraction("0.1047399550070677") > short_rate > PRINTED_UPPER
    assert short_rate == Fraction(27925162559, 266617252625)
    assert density == Fraction(418882973197027777897099, 3999266308342047333395184)
    print(
        "PASS: three independent base-density counts, all bubble projections and masses, both witnesses"
    )


HALF = (
    "111111111111111111111111111111111111111111000110101101010110101101"
    "01101011010110101011010101010110101010101010101101010101010101"
)


def template():
    half = tuple(map(int, HALF))
    assert len(half) == 128
    w = half + tuple(1 - c for c in reversed(half))
    h = len(w)
    points = []
    for group in (0, 1):
        offset = 0
        for color, g in groupby(w):
            length = sum(1 for _ in g)
            key = group, offset
            for i in range(offset, offset + length):
                if group == 0:
                    x, y = 2 * h + i, (5 * h if color else h) - i
                else:
                    x, y = (0 if color else 4 * h) + i, 2 * h + i
                points.append((x, y, key))
            offset += length
    assert len({x for x, y, k in points}) == len({y for x, y, k in points}) == 2 * h
    rank = {y: i for i, y in enumerate(sorted(y for x, y, k in points), 1)}
    perm, blocks = [], []
    for key, members in groupby(sorted(points), key=lambda row: row[2]):
        values = [rank[y] for x, y, block in members]
        assert max(values) - min(values) + 1 == len(values)
        assert values == sorted(values) or values == sorted(values, reverse=True)
        blocks.append((len(values), min(values)))
        perm.extend(values)
    assert len(blocks) == 2 * sum(1 for _ in groupby(w))
    assert sorted(perm) == list(range(1, 2 * h + 1))
    return perm, blocks, w


def count_pattern(perm):
    # For j<k<l, count i<j with p[k]<p[i]<p[l]<p[j].
    n = len(perm)
    left = [0] * (n + 1)
    total = 0
    for j, high in enumerate(perm):
        cumulative = [0]
        for v in left[1:]:
            cumulative.append(cumulative[-1] + v)
        counts, sums = [0] * (n + 1), [0] * (n + 1)
        for end in perm[j + 1 :]:
            idx = end - 1
            if end < high:
                while idx:
                    total += counts[idx] * cumulative[end] - sums[idx]
                    idx -= idx & -idx
            idx = end
            while idx <= n:
                counts[idx] += 1
                sums[idx] += cumulative[end]
                idx += idx & -idx
        left[high] = 1
    return total


def count_words(w):
    # A central-x group contributes the first word and a central-y group the second.
    words = {"": 1, "0": 0, "1": 0, "01": 0, "10": 0, "010": 0, "101": 0, "0101": 0}
    for bit in map(str, w):
        for word in sorted(words, key=len, reverse=True):
            if word.endswith(bit):
                words[word] += words[word[:-1]]
    pairs = [
        ("", "0101"),
        ("0", "101"),
        ("1", "010"),
        ("10", "10"),
        ("010", "0"),
        ("101", "1"),
        ("0101", ""),
    ]
    return sum(words[x] * words[y] for x, y in pairs)


def weighted_run_count(blocks):
    """Count occurrences in the permutation of runs, weighted by run sizes."""
    total = 0
    for i, (mass_a, a) in enumerate(blocks):
        for j in range(i + 1, len(blocks)):
            mass_b, b = blocks[j]
            if b <= a:
                continue
            low = pairs = 0
            for mass, value in blocks[j + 1 :]:
                if value < a:
                    low += mass
                elif a < value < b:
                    pairs += mass * low
            total += mass_a * mass_b * pairs
    return total


def lift(previous, blocks):
    # In an interval of width ell, inflate each previous entry by an
    # increasing block of ell. Blocks appear in template position order.
    m = len(previous)
    lifted = []
    for ell, lo in blocks:
        shift = (lo - 1) * m
        for v in previous:
            start = shift + (v - 1) * ell + 1
            lifted.extend(range(start, start + ell))
    return lifted


def verify_finite_lift():
    for test in permutations(range(1, 7)):
        assert count_pattern(test) == sum(
            c < a < d < b for a, b, c, d in combinations(test, 4)
        )
    pi, blocks, w = template()
    vertical_starts = sorted(lo for _, lo in blocks)
    ranked_runs = [vertical_starts.index(lo) for _, lo in blocks]
    middle = [rank for pair in zip(range(299, 224, -1), range(74, -1, -1)) for rank in pair]
    assert ranked_runs == list(range(75, 225, 2)) + middle + list(range(76, 225, 2))
    n = len(pi)
    hits = count_pattern(pi)
    assert hits == count_words(w) == weighted_run_count(blocks)
    s = sum(ell**4 for ell, lo in blocks)
    rate = Fraction(24 * hits, n**4 - s)
    assert hits == 299841229 and s == 12448000
    assert rate == Fraction(299841229, 2862792864)
    pi2 = lift(pi, blocks)
    assert sorted(pi2) == list(range(1, n * n + 1))
    hits2 = hits * (n**4 + s)
    lower = Fraction(24 * hits2, n**8)
    assert rate > lower > PRINTED_UPPER
    assert Fraction(hits2, comb(n * n, 4)) > lower
    # Directly test the substitution recurrence on a smaller multiblock
    # template, including a decreasing interval and two nontrivial widths.
    toy = [2, 3, 6, 1, 5, 4]
    toy_blocks = [(2, 2), (1, 6), (1, 1), (2, 4)]
    toy_count = count_pattern(toy)
    lifted = lift(toy, toy_blocks)
    assert count_pattern(lifted) == toy_count * (6**4 + sum(k**4 for k, _ in toy_blocks))
    print("template length, blocks, hits, sum of fourth powers:", n, len(blocks), hits, s)
    print("finite lift length, exact hits:", len(pi2), hits2)
    print("finite normalized density:", lower)
    print("limiting density:", rate)
    print("VERIFIED")


def verify_published_parameters():
    """Use exact bounds for the join equation and the integral of the mixed arc."""
    a0, a1, b0, b1 = map(Fraction, (".14861089", ".14861090", ".14909030", ".14909031"))
    radius = Fraction("1.30553085")
    width = Fraction(1, 2) - b1
    k_lower = (2 - 2 * a1) * (1 + 2 * b0 - 2 * a1)
    k_upper = (2 - 2 * a0) * (1 + 2 * b1 - 2 * a0)
    area_lower = (
        (radius - 1) * width
        - width**2 / 2
        + width**3 / (6 * radius)
        - width**5 / (40 * radius**3)
        + width**7 / (126 * radius**5)
    )
    assert radius**2 < k_lower and width**2 / radius**2 < Fraction(1, 10)
    area_upper = (k_upper - Fraction(3, 2)) / 4
    assert area_upper < Fraction(".051102728") < Fraction(".0511028") < area_lower
    print(
        "Published parameter windows: the join requires J < 0.051102728 and the area requires J > 0.0511028."
    )

    # A separate interpretation fixes the printed coordinates and the continuous
    # join, then uses the actual integral in Theorem 7.2. Bound interpolation
    # and rounding errors on each subinterval using the mixed arc's curvature.
    q = 10**20
    a, b = 14861089461296151506, 14909030676438411460
    k = (2 * q - 2 * a) * (q + 2 * b - 2 * a)
    half = q // 2
    grid = [b + (half - b) * i // 4096 for i in range(4097)]
    nodes = [(0, 0), (a, 0)] + [
        (v, v - 3 * half + isqrt((v - half) ** 2 + k)) for v in grid
    ]
    assert nodes[2] == (b, 2 * (b - a)) and q**2 < k < 4 * q**2
    base = phi_half(nodes, q)
    denom = 1 - Fraction(a**4 + (b - a) ** 4, 4 * q**4)
    mesh = Fraction(max(v - u for u, v in zip(grid, grid[1:])), q)
    err = Fraction(39, 8) * (mesh**2 + Fraction(1, q))
    lower, upper = (base - err) / denom, (base + err) / denom
    assert PRINTED_UPPER < Fraction(".10473612") < lower <= upper < Fraction(".10473621")
    assert Fraction(".10473621") < Fraction(299841229, 2862792864)
    print("Continuous-join interpretation: 0.10473612 < rate < 0.10473621.")

    # The extension max(0,min(2(t-a), mixed(t))) also bounds every
    # completion of the published coordinate prefixes. Square roots are
    # 1/2-Lipschitz in K here since both square roots exceed one.
    exact_a, exact_k = Fraction(a, q), Fraction(k, q * q)
    param_error = max(
        2 * max(exact_a - a0, a1 - exact_a), max(exact_k - k_lower, k_upper - exact_k) / 2
    )
    total_error = mesh**2 + Fraction(1, q) + param_error
    assert Fraction(max(y for _, y in nodes), q) + total_error < Fraction(1, 3)
    # On this smaller range the base functional is (41/24)-Lipschitz.
    all_err = Fraction(41, 24) * total_error
    min_retry = (a0**4 + (b0 - a1) ** 4) / 4
    max_retry = (a1**4 + (b1 - a0) ** 4) / 4
    assert Fraction(".1047361") < (base - all_err) / (1 - min_retry)
    assert (base + all_err) / (1 - max_retry) < Fraction(".10473623")
    print("All continuous joins in the printed windows: 0.1047361 < rate < 0.10473623.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_polygons()
    verify_finite_lift()
    verify_published_parameters()
