#!/usr/bin/env python3
"""Check the small-index formulas and six-term prefixes using integer arithmetic.

The symbolic inequalities use rows (x,y,z,t,constant) bounded above by zero.
Each of the six classes h=6t+r covers every integer t >= 1.
The final independent check reconstructs seven sixth terms from signed sumsets.
"""
from functools import cache
from heapq import merge
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd


def need(test, message):
    if not test:
        raise ValueError(message)


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def mul(k, row):
    return tuple(k * v for v in row)


def leq(a, b):
    return add(a, mul(-1, b))


def opposite(row):
    # The complement of L <= 0 on an integer lattice is -L+1 <= 0.
    return tuple(-v for v in row[:-1]) + (1-row[-1],)


X, Y, Z, T, ONE = (tuple(int(i == j) for j in range(5)) for i in range(5))
ZERO = mul(0, ONE)


def line(slope, intercept):
    return add(mul(slope, T), mul(intercept, ONE))


def compact(rows):
    """Keep the strongest parallel inequality. None denotes a contradiction."""
    best = {}
    for row in rows:
        coeff, c = row[:-1], row[-1]
        g = gcd(*coeff)
        if g == 0:
            if c > 0:
                return None
            continue
        if g > 1:
            coeff = tuple(a // g for a in coeff)
            c = -((-c) // g)
        if coeff not in best or c > best[coeff]:
            best[coeff] = c
    for coeff, c in best.items():
        neg = tuple(-a for a in coeff)
        if neg in best and c + best[neg] > 0:
            return None
    return [a + (c,) for a, c in best.items()]


def eliminate_unit(rows):
    """Existentially eliminate one integer with unit upper/lower bounds."""
    lower, upper, keep = [], [], []
    for a, *tail in rows:
        need(abs(a) <= 1, "non-unit coefficient in exact projection")
        (lower if a < 0 else upper if a > 0 else keep).append(tuple(tail))
    keep.extend(add(p, q) for p in upper for q in lower)
    return compact(keep)


def feasible(rows):
    rows = compact(rows)
    for _ in range(2):  # x, then y
        if rows is None:
            return False
        rows = eliminate_unit(rows)
    if rows is None:
        return False
    # Remaining rows are a*z+b*t+c <= 0. Splitting t modulo 2 makes
    # division by |a| exact on the coefficients of the new parameter u.
    for parity in (0, 1):
        split = []
        for a, b, c in rows:
            need(abs(a) <= 2, "unexpected final projection coefficient")
            divisor = max(1, abs(a))
            need(2 * b % divisor == 0, "non-integral projected slope")
            split.append((a // divisor, 2*b // divisor, -((-(b*parity+c)) // divisor)))
        last = eliminate_unit(split)
        if last is None:
            continue
        lo = hi = None
        for a, c in last:
            if a > 0:
                upper = -c // a
                hi = upper if hi is None else min(hi, upper)
            else:
                lower = -(c // a)
                lo = lower if lo is None else max(lo, lower)
        if lo is None or hi is None or lo <= hi:
            return True
    return False


# Coefficients of the correction polynomial in the published Conjecture 9,
# ordered by h mod 6. The separate h=4 correction is 406.
CORRECTION = [(5,8,7,6), (5,7,7,9), (4,10,6,4), (7,5,9,3),
              (6,6,8,8), (6,6,8,6)]


def prediction(h):
    a, b, c, d = CORRECTION[h % 6]
    corr = 406 if h == 4 else ((a*h+b)*h+c)*h+d
    num = 2*h**4+corr
    need(num % 6 == 0, "non-integral prediction")
    return num // 6


def prefix(h):
    b = h+1
    c = h*b+1
    s, a = h//2, (h+1)//2
    return (0, 1, b, c, a*c+s*b+s+1)


def direct_small():
    # Construct the complete greedy prefix without importing its known formula.
    for h in range(1, 7):
        A = [0]
        while len(A) < 6:
            candidate = A[-1]+1
            while True:
                seen = set()
                for terms in combinations_with_replacement(A+[candidate], h):
                    value = sum(terms)
                    if value in seen:
                        break
                    seen.add(value)
                else:
                    A.append(candidate)
                    break
                candidate += 1
        need(tuple(A[:-1]) == prefix(h) and A[-1] == prediction(h), (h, A))


def numeric_mex(h):
    """First one-copy gap by merging signed-sum intervals in numerical order."""
    _, _, b, c, d = prefix(h)
    def intervals(center, left, right):
        for v in range(-left,right+1):
            yield (center+b*v-left+max(0,-v),center+b*v+right-max(0,v))
    rows = []
    for f in range(1-h,h+1):
        for w in range(1-h,h+1):
            left = h-1-max(0,-f)-max(0,-w)
            right = h-max(0,f)-max(0,w)
            if min(left,right) >= 0:
                rows.append(intervals(f*d+w*c,left,right))
    gap = 0
    for lo,hi in merge(*rows):
        if lo > gap:
            break
        gap = max(gap,hi+1)
    need(2*gap > h*d, "multiple copies could fill numerical gap")
    return gap


def parameter_digits(r):
    # h = 6t+r, 1<=r<=6. Digits D,Z,Y,X correspond to weights d,c,b,1.
    slopes = (4, 1, 1, 5 if r % 2 else 1)
    intercepts = [(0,1,0,2), (1,1,0,1), (2,0,1,3),
                  (3,0,1,2), (3,1,1,5), (4,1,1,2)][r-1]
    return [line(m, b) for m, b in zip(slopes, intercepts)]


def eval1(row, t):
    need(row[:3] == (0,0,0), "not univariate")
    return row[3]*t + row[4]


def differences(values):
    answer = []
    while values:
        answer.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return answer


def check_digits(r, digits):
    # Each identity has degree at most four in t on this parity class.
    # Positive initial forward differences imply positivity for every t>=1.
    gaps = []
    for t in range(1, 6):
        h = 6*t+r
        _, _, b, c, d = prefix(h)
        D, z, y, x = [eval1(v, t) for v in digits]
        need(D*d+z*c+y*b+x == prediction(h), "digit-polynomial identity")
        gaps.append(2*prediction(h)-h*d)
    coeffs = differences(gaps)
    need(coeffs[0] > 0 and min(coeffs) >= 0, "multiplicity bound fails")
    # The candidate digits are strictly inside the lower radices where needed.
    D, z, y, x = digits
    h, a = line(6,r), line(3,(r+1)//2)
    for nonnegative in (add(D,mul(-2,ONE)), z, y, x, add(h,mul(-1,x)),
                        add(h,mul(-1,y),mul(-1,ONE)), add(a,mul(-1,z),mul(-1,ONE))):
        need(nonnegative[3] >= 0 and eval1(nonnegative, 1) >= 0, "digit range")


def subset_bounds(h, terms, top):
    # top is nonnegative. Its inclusion gives the strongest upper bound and
    # its exclusion gives the strongest lower bound on every signed subset.
    rows = []
    for mask in range(1 << len(terms)):
        subset = [v for bit,v in enumerate(terms) if mask & (1<<bit)]
        total = add(ZERO, *subset)
        rows += [leq(add(total,top),h), leq(add(ONE,mul(-1,h)),total)]
    return rows


def budgets(h, s, a, top, carry):
    i, j, k = carry
    u = add(X, mul(i,add(h,ONE)), mul(j,ONE), mul(k,add(s,ONE)))
    v = add(Y, mul(-i,ONE), mul(j,h), mul(k,s))
    w = add(Z, mul(-j,ONE), mul(k,a))
    f = add(top, mul(-k,ONE))
    return subset_bounds(h,(u,v,w),f)


def equal(var, value):
    return [leq(var,value),leq(value,var)]


def substitute(row, x, y, z):
    return add(line(row[3],row[4]), mul(row[0],x), mul(row[1],y), mul(row[2],z))


def nonempty_parameter(rows):
    lo, hi = 1, None
    for row in rows:
        need(row[:3] == (0,0,0), "expected a single variable")
        m, c = row[3:]
        if m == 0:
            if c > 0:
                return False
        elif m > 0:
            bound = -c // m
            hi = bound if hi is None else min(hi,bound)
        else:
            lo = max(lo, -(c // m))
    return hi is None or lo <= hi


def outside_union(cell, regions, start=0):
    """Find an integer point outside all regions, or certify this cell is covered."""
    if not feasible(cell):
        return False
    for idx in range(start,len(regions)):
        region = regions[idx]
        if not feasible(cell+region):
            continue
        # Partition the complement by its first failed inequality.
        inside = cell[:]
        for row in region:
            if outside_union(inside+[opposite(row)], regions, idx+1):
                return True
            inside.append(row)
        return False
    return True


def prove_prefix(h, s, a):
    """Verify minimality of c=hb+1 and d=ac+sb+s+1 for each infinite class."""
    b = add(h,ONE)
    base = [leq(ONE,T),leq(ZERO,X),leq(X,h)]
    # For b <= n < c, n = y*b+x, with y <= h-1 or (y=h and x=0).
    # A unit carry changes (x,y) by (b,-1). Larger multiples of c cannot collide.
    choices = [subset_bounds(h,(add(X,mul(i,b)),),add(Y,mul(-i,ONE))) for i in (-1,0)]
    for restriction in ([leq(Y,add(h,mul(-1,ONE)))],equal(Y,h)+equal(X,ZERO)):
        need(not outside_union(base+[leq(ONE,Y)]+restriction,choices), "prefix c minimality")
    # For the d check, n = top*c+y*b+x with 0 <= y*b+x < c.
    base += [leq(ZERO,Y),leq(Y,h)]
    legal = [[opposite(leq(h,Y))],equal(Y,h)+equal(X,ZERO)]
    small = [[opposite(leq(s,Y))],equal(Y,s)+[leq(X,s)]]
    def representations(top):
        for i,j in product(range(-2,3),(-1,0)):
            u = add(X,mul(i,b),mul(j,ONE))
            v = add(Y,mul(-i,ONE),mul(j,h))
            yield subset_bounds(h,(u,v),add(top,mul(-j,ONE)))
    for reg in representations(a):
        check = [substitute(v,add(s,ONE),s,ZERO) for v in reg]
        need(not nonempty_parameter(check), "prefix d admits a collision")
    for top, domain in [(a,small),(add(a,mul(-1,ONE)),[[]])]:
        regions = list(representations(top))
        for c,d in product(legal,domain):
            need(not outside_union(base+c+d,regions), "prefix d minimality")


def prove_residue(r):
    h, s, a = line(6,r), line(3,r//2), line(3,(r+1)//2)
    prove_prefix(h,s,a)
    digits = parameter_digits(r)
    check_digits(r,digits)
    D, z0, y0, x0 = digits
    carries = sorted(product(range(-2,3),range(-2,3),range(-2,2)),
                     key=lambda q: (sum(map(abs,q)),q))
    for carry in carries:
        rows = [substitute(v,x0,y0,z0) for v in budgets(h,s,a,D,carry)]
        need(not nonempty_parameter(rows), ("candidate collision",r,carry))
    base = [leq(ONE,T), leq(ZERO,X),leq(ZERO,Y),leq(ZERO,Z),leq(X,h),leq(Y,h),leq(Z,a)]
    mod_c = [[opposite(leq(h,Y))], equal(Y,h)+equal(X,ZERO)]
    mod_d = [[opposite(leq(a,Z))], equal(Z,a)+[opposite(leq(s,Y))],
             equal(Z,a)+equal(Y,s)+[leq(X,s)]]
    before = [[opposite(leq(z0,Z))], equal(Z,z0)+[opposite(leq(y0,Y))],
              equal(Z,z0)+equal(Y,y0)+[opposite(leq(x0,X))]]
    for layer, restrictions in [(1,[[]]), (0,before)]:
        top = add(D,mul(-layer,ONE))
        regions = [budgets(h,s,a,top,q) for q in carries]
        for c,d,b in product(mod_c,mod_d,restrictions):
            need(not outside_union(base+c+d+b, regions), ("uncovered",r,layer))


def verify_fifth():
    direct_small()
    print("Direct greedy construction h=1..6: PASS", flush=True)
    for r in range(1,7):
        prove_residue(r)
        print(f"h=6t+{r}, all integers t>=1: candidate and both covering layers PASS", flush=True)
    for h in range(48,54):
        value = numeric_mex(h)
        need(value == prediction(h), ("independent interval sweep",h,value))
        print(f"h={h}: independent integer interval sweep = {value}", flush=True)
    print("Published fifth-term formula: all positive h verified.")


SIXTH = {
    34: (1, 35, 1191, 20860, 485952, 8881582),
    35: (1, 36, 1261, 23328, 544356, 10019233),
    36: (1, 37, 1333, 24679, 600523, 11585681),
    37: (1, 38, 1407, 27436, 668573, 13549850),
    38: (1, 39, 1483, 28938, 734072, 14916252),
    39: (1, 40, 1561, 32000, 841679, 17072878),
    40: (1, 41, 1641, 33661, 918988, 19550460),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def next_term(weights, h):
    # Bit i of a signed sumset with negative budget n denotes i-n*max_weight.
    low = weights[:3]
    base = low[-1]
    positive = [1]
    for _ in range(h):
        prev = positive[-1]
        after = prev
        for w in low:
            after |= prev << w
        positive.append(after)

    @cache
    def low_bits(pos, neg):
        if neg == 0:
            return positive[pos]
        before = low_bits(pos,neg-1)
        after = before << base  # add zero
        for w in low:
            after |= before << (base-w)
        return after

    def signed_bits(size, pos, neg):
        if size == len(low):
            return low_bits(pos,neg)
        top, smaller = weights[size-1],weights[size-2]
        union = 0
        for copies in range(-neg,pos+1):
            remaining = neg-max(0,-copies)
            bits = signed_bits(size-1,pos-max(0,copies),remaining)
            shift = (neg+copies)*top-remaining*smaller
            require(shift >= 0, "negative bit shift")
            union |= bits << shift
        return union

    @cache
    def higher(copies):
        return signed_bits(len(weights),h,h-copies)

    largest = weights[-1]
    lower = largest+1
    current = signed_bits(len(weights),h,h-1) >> ((h-1)*largest+lower)
    while True:
        # Remove a complete prefix of forbidden integers in one operation.
        skip = ((~current) & (current+1)).bit_length()-1
        candidate = lower + skip
        for q in range(2, min(h,h*largest//candidate)+1):
            idx = q*candidate+(h-q)*largest
            if (higher(q) >> idx) & 1:
                break
        else:
            low_bits.cache_clear()
            higher.cache_clear()
            return candidate
        current >>= skip+1
        lower = candidate+1


def direct(weights, h):
    x = weights[-1]+1
    while True:
        alphabet = (0,*weights,x)
        actual = {sum(c) for c in combinations_with_replacement(alphabet,h)}
        if len(actual) == comb(h+len(alphabet)-1,h):
            return x
        x += 1


def check(h, kmax, use_direct):
    weights = [1]
    for k in range(2,kmax+1):
        x = next_term(tuple(weights),h)
        if use_direct:
            require(x == direct(weights,h), ("direct sums",k,h))
        require(h*x+1 >= comb(h+k,k), ("packing bound",k,h))
        require(factorial(k)*x >= h**(k-1), ("lower bound",k,h))
        require(x <= h*weights[-1]+1, ("upper bound",k,h))
        require(h*weights[-1]//x <= 2*factorial(k), ("copy cap",k,h))
        weights.append(x)
    return weights


def check_carries():
    # Compare the bounded-carry identity used in the elementary proof with
    # literal polynomial evaluation, including negative carries and digits.
    for t in range(2,13):
        for a in range(-2*t,2*t+1):
            for b in range(-2*t,2*t+1):
                for c in range(-2,3):
                    carry = 0
                    works = True
                    for column in (a,b,c):
                        total = carry+column
                        if total % t:
                            works = False
                            break
                        carry = total//t
                        require(abs(carry)<=4, "carry magnitude")
                    require((works and carry==0) == (a+b*t+c*t*t==0), "carry projection")


def verify_sixth_data():
    check_carries()
    for h in range(1,6):
        check(h,7,True)
    print("Direct multiset check: h=1..5, k=2..7 PASS")
    require(set(SIXTH) == set(range(34,41)), "missing inventory")
    print("h,gamma1,gamma2,gamma3,gamma4,gamma5,gamma6")
    for h,row in sorted(SIXTH.items()):
        values = check(h,6,False)
        require(tuple(values) == row, (h,values))
        print(h,*values,sep=",",flush=True)


if __name__ == "__main__":
    verify_fifth()
    verify_sixth_data()
