"""Exact certificate for the six-set case of Graham and O'Bryant's CFC.

The analytic and group-theoretic reductions are proved in PROOF.md.
Run with Python 3.9 or later. No external libraries or data are required.
"""
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def check(condition, why):
    if not condition:
        raise ArithmeticError(why)


def magnitude(x, q):
    x %= q
    return min(x, q - x)


def admissible_moduli():
    large = set()
    for length in range(1, 7):
        for twos in range(length + 1):
            value = 2**twos * 3**(length - twos)
            for offset in (-1, 1):
                large.update(q for q in range(34, value + 2)
                             if (value + offset) % q == 0)
    return list(range(3, 34)) + sorted(large)


def supports(q):
    if q <= 33:
        for rest in combinations(range(2, q // 2 + 1), 5):
            yield (1,) + rest
        return
    multipliers = {v for v in (2, 3) if gcd(v, q) == 1}
    multipliers |= {pow(v, -1, q) for v in multipliers}
    level = {(1,)}
    for _ in range(5):
        new = set()
        for values in level:
            for p in values:
                for u in multipliers:
                    v = magnitude(p * u, q)
                    if v not in values:
                        new.add(tuple(sorted((*values, v))))
        level = new
    yield from sorted(level)


def directed_supports(q):
    """Grow a connected support, satisfying any missing successor first."""
    forward = {d for d in (2, 3) if gcd(d, q) == 1}
    inverse = {pow(d, -1, q) for d in forward}
    factors = forward | inverse
    found = set()

    def visit(partial):
        for a in partial:
            successors = {magnitude(d*a, q) for d in inverse}
            if not successors.intersection(partial):
                if len(partial) < 6:
                    for b in successors:
                        visit((b,) + partial)
                return
        if len(partial) == 6:
            found.add(tuple(sorted(partial)))
            return
        neighbors = {magnitude(a*d, q) for a in partial for d in factors}
        for b in neighbors.difference(partial):
            visit((b,) + partial)

    visit((1,))
    return found


def make_rows(q):
    # Upper round each sine ratio using sin(x) >= x - x^3/6 and pi^2 < 10.
    scale = 1 << 24
    entries = {}
    for a in range(1, q // 2 + 1):
        row = {}
        for b in range(1, q // 2 + 1):
            g = gcd(b, q)
            if a % g:
                row[b] = 0
                continue
            inv = pow(b // g, -1, q // g)
            d = magnitude(a * inv, q)
            check(d > 0, "vanishing denominator")
            num = scale * g * 6 * q * q
            den = d * (6 * q * q - 10 * d * d)
            row[b] = (num + den - 1) // den
        entries[a] = row
    return scale, entries


def minimal_zero_sum(values, q):
    if sum(values) % q:
        return False
    # For total zero, a proper zero-sum subset or its complement has size <= 3.
    return all(sum(s) % q for size in (1, 2, 3) for s in combinations(values, size))


def normalized(values, q):
    return min(tuple(sorted((a * pow(u, -1, q)) % q for a in values))
               for u in values if gcd(u, q) == 1)


def phase_obstruction(q, values):
    """An exact cover forces the two sets of modular qth powers to intersect."""
    modulus = (5**q - 1) // 4
    powers = [pow(5, x, modulus) for x in range(q)]
    coefficients = [sum(powers[n*q//p] for n in range(p)) % modulus for p in values]

    def triple(a, b, c, sign):
        return {pow(sign * (a + b*u + c*v), q, modulus) for u in powers for v in powers}

    left = triple(*coefficients[:3], 1)
    right = triple(*coefficients[3:], -1)
    return left.isdisjoint(right)


def candidates(q):
    scale, rows = make_rows(q)
    accepted = set()
    rejected_phases = 0
    stats = [0, 0]
    directed = set()
    for mag in supports(q):
        if q > 33 and all(any(magnitude(d*b, q) == a for b in mag for d in (2, 3)) for a in mag):
            directed.add(mag)
        stats[0] += 1
        if any(sum(rows[a][b] for b in mag if a != b) < scale for a in mag):
            continue
        stats[1] += 1
        choices = [(v,) if 2*v == q else (v, q - v) for v in mag[1:]]
        for signs in product(*choices):
            v = (1,) + signs
            if minimal_zero_sum(v, q):
                if q != 63:
                    check(phase_obstruction(q, v), ("modular phase obstruction", q, v))
                    rejected_phases += 1
                accepted.add(normalized(v, q))
    if q > 33:
        check(directed_supports(q) == directed, ("directed support search", q))
    return sorted(accepted), stats, rejected_phases, len(directed)


@lru_cache(maxsize=None)
def masks(q, p):
    base = tuple(n * q // p for n in range(p))
    # Each base-8 digit corresponds to a residue. A sum of six sets cannot carry.
    return tuple(sum(1 << (3*((x + r) % q)) for x in base)
                 for r in range(q // gcd(q, p)))


def phases(q, values):
    """Enumerate phase solutions, fixing the translate of B_1 to zero."""
    columns = [masks(q, p) for p in values]
    check(values[0] == 1, "normalization")
    target = sum(values) // q * (((1 << (3*q)) - 1) // 7) - columns[0][0]
    order = sorted(range(1, 6), key=lambda i: len(columns[i]))
    # Make the three-factor side as small as possible.
    left = order[:3]
    right = order[3:]
    pairs = {}
    i, j = right
    for u, a in enumerate(columns[i]):
        for v, b in enumerate(columns[j]):
            pairs.setdefault(a + b, []).append((u, v))
    answer = []
    i, j, k = left
    for u, a in enumerate(columns[i]):
        for v, b in enumerate(columns[j]):
            remainder = target - a - b
            for w, c in enumerate(columns[k]):
                for rs in pairs.get(remainder - c, ()):
                    r = [0] * 6
                    for idx, shift in zip(left + right, (u,v,w,*rs)):
                        r[idx] = shift
                    answer.append(tuple(r))
    return sorted(answer)


def expected_phases(q, values):
    if gcd(2, q) != 1 or pow(2, 6, q) != 1:
        return []
    orbit = {pow(2, j, q) for j in range(6)}
    if len(orbit) != 6 or set(values) != orbit:
        return []
    return [tuple((pow(2, -1, q) - pow(2*p, -1, q)) % q for p in values)]


def period63_partitions():
    """Check all descending numerator lists of total density one at q = 63."""
    q = 63
    full = (1 << q) - 1
    bases = {}
    translates = {}
    for p in range(1, q):
        base = sum(1 << (n*q // p) for n in range(p))
        bases[p] = base
        translates[p] = {((base << r) | (base >> (q-r))) & full
                         for r in range(q)}
    accepted = []

    def extend(prefix, remaining, used):
        slots = 6 - len(prefix)
        if slots == 0:
            if remaining == 0:
                check(used == full, "partition mask")
                accepted.append(prefix)
            return
        lower = max(1, (remaining + slots - 1) // slots)
        upper = min(prefix[-1] - 1, remaining)
        for p in range(lower, upper + 1):
            for row in translates[p]:
                if used & row == 0:
                    extend(prefix + (p,), remaining - p, used | row)

    for p, base in bases.items():
        extend((p,), q - p, base)
    check(accepted == [(32,16,8,4,2,1)], "all period-63 partitions")
    print("period-63 partition support:", accepted[0])


def main():
    from fractions import Fraction
    period63_partitions()
    def upper(q, d):
        return Fraction(6*q*q, d*(6*q*q - 10*d*d))
    check(Fraction(22,7)**2 < 10 and Fraction(7,5)**2 < 2 and
          Fraction(11,12)**2 < (2+Fraction(7,5))/4, "elementary sine bounds")
    check(sum(upper(34,d) for d in range(4,9)) < 1, "six-unit bound")
    check(sum(upper(34,d) for d in range(3,7)) < 1, "five-unit bound")
    # The three-term case uses the exact cos(pi/8) bound proved in the report.
    check(Fraction(1, 2)*Fraction(12,11) + Fraction(1, 1 + Fraction(7,5)) < 1,
          "three-term bound")
    moduli = admissible_moduli()
    totals = [0,0,0]
    by_range = {}
    winners = []
    tested = []
    rejections = {}
    directed_count = 0
    for q in moduli:
        items, stats, rejected_phases, n_directed = candidates(q)
        directed_count += n_directed
        if rejected_phases:
            rejections[q] = rejected_phases
        for i,x in enumerate((*stats,len(items))):
            totals[i] += x
        block = 'small' if q <= 33 else 'large'
        rows = by_range.setdefault(block, [0,0,0,0])
        for i,x in enumerate((1,*stats,len(items))):
            rows[i] += x
        for vals in items:
            found = phases(q, vals)
            check(found == expected_phases(q, vals), (q, vals, found))
            tested.append((q,vals,len(found)))
            for shifts in found:
                winners.append((q,vals,shifts))
        masks.cache_clear()
    check(winners == [(63,(1,2,4,8,16,32),(0,16,24,28,30,31))], "six-set classification")
    check(by_range == {'small':[31,16016,119,8], 'large':[44,31062,2,1]}, "census counts")
    check(rejections == {17: 6, 19: 24, 23: 18}, "signed phase exclusions")
    evaluated = sum(2*q*q*count for q, count in rejections.items())
    check(evaluated == 39840, "number of modular power evaluations")
    check(directed_count == 631, "directed large-period supports")
    print("large-period supports with every required successor:", directed_count)
    print("signed phase exclusions:", rejections, "modular powers:", evaluated)
    print("moduli:", len(moduli), "maximum:", max(moduli))
    print("moduli, magnitude supports, row survivors, normalized phase tests:", by_range)
    for winner in winners:
        print("normalized cover:", *winner)
    for row in tested:
        print("phase-tested:", *row)
    seen = set()
    for delta in range(1,63):
        if gcd(delta,63) != 1:
            continue
        vals = tuple(sorted(delta*2**j%63 for j in range(6)))
        if vals in seen:
            continue
        seen.add(vals)
        shifts = tuple((-pow(2*p,-1,63))%63 for p in vals)
        check(minimal_zero_sum(vals,63), "improper subsum")
        counts = [0]*63
        for p,r in zip(vals,shifts):
            for n in range(p):
                counts[(n*63//p+r)%63] += 1
        check(counts == [sum(vals)//63]*63, "direct Beatty occupancy")
        print("orbit:",delta,vals,shifts,counts[0])
    check(len(seen) == 6, "unit cosets")


if __name__ == "__main__":
    main()
