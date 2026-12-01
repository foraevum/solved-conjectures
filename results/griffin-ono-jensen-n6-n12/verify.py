#!/usr/bin/env python3
"""Replay seven partition Jensen threshold proofs using standard-library exact arithmetic.

Each finite Sturm scan includes the last nonhyperbolic shift. For the unbounded
range, the accompanying proof reduces the signs at ordered rational points
to the Hermite and Lehmer inequalities checked below.
"""
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt

PREC = 1 << 640
PI_LO = F(314159265358979, 10 ** 14)
PI_HI = F(314159265358980, 10 ** 14)
C_LO = 2 * PI_LO ** 2 / 3
C_HI = 2 * PI_HI ** 2 / 3


# degree: (claimed threshold, start of analytic tail, number of finite failures, points)
CASES = {
    6: (610, 1600, 607, "-27/4 -11/4 -21/20 0 7/5 51/20 34/5"),
    7: (908, 4000, 899, "-36/5 -63/20 -7/4 -1/2 3/4 37/20 29/10 29/4"),
    8: (1269, 6000, 1262, "-151/20 -71/20 -23/10 -1 0 27/20 47/20 33/10 38/5"),
    9: (1701, 15000, 1697, "-159/20 -79/20 -11/4 -3/2 -2/5 13/20 37/20 11/4 18/5 8"),
    10: (2210, 9000, 2199, "-83/10 -87/20 -61/20 -37/20 -9/10 1/10 5/4 41/20 31/10 79/20 167/20"),
    11: (2787, 14000, 2786, "-43/5 -47/10 -67/20 -47/20 -6/5 -9/20 13/20 17/10 12/5 17/5 17/4 173/20"),
    12: (3455, 24000, 3444, "-179/20 -5 -15/4 -14/5 -33/20 -17/20 1/10 23/20 39/20 57/20 15/4 9/2 9"),
}


def sturm_int_distinct(coeffs):
    """Distinct real roots of an integer polynomial via an integer Sturm chain
    (pseudo-remainders scaled by positive factors, primitive parts)."""
    def tr(p):
        p = list(p)
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        return p

    def prim(p):
        g = 0
        for c in p:
            g = gcd(g, c)
        return [c // g for c in p] if g > 1 else p

    def negrem(a, b):
        a = a[:]
        lb = b[-1]
        alb, sg = abs(lb), (1 if lb > 0 else -1)
        db = len(b) - 1
        while len(a) - 1 >= db and any(a):
            la = a[-1]
            sh = len(a) - 1 - db
            a = [alb * c for c in a]
            for i in range(len(b)):
                a[i + sh] -= sg * la * b[i]
            a = tr(a)
            if len(a) - 1 < db:
                break
        return prim([-c for c in tr(a)])

    p0 = prim(tr([int(c) for c in coeffs]))
    if len(p0) <= 1:
        return 0
    seq = [p0, prim([i * p0[i] for i in range(1, len(p0))])]
    while True:
        r = negrem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(r)
        if len(r) == 1:
            break

    def changes(plus):
        sgs = []
        for q in seq:
            s = 1 if q[-1] > 0 else -1
            if not plus and (len(q) - 1) % 2:
                s = -s
            sgs.append(s)
        return sum(1 for x, y in zip(sgs, sgs[1:]) if x != y)

    return changes(False) - changes(True)


def squarefree_mod_p(c, P=(1 << 61) - 1):
    """True => c is squarefree over Q (certified: P does not divide the
    leading coefficient and gcd(c, c') = 1 mod P).  False/None => undecided."""
    if c[-1] % P == 0:
        return None

    def tr(x):
        x = [v % P for v in x]
        while len(x) > 1 and x[-1] == 0:
            x.pop()
        return x
    a, b = tr(c), tr([i * c[i] for i in range(1, len(c))])
    while not (len(b) == 1 and b[0] == 0):
        inv = pow(b[-1], P - 2, P)
        a = a[:]
        while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
            f = a[-1] * inv % P
            s = len(a) - len(b)
            for i in range(len(b)):
                a[i + s] = (a[i + s] - f * b[i]) % P
            a = tr(a)
            if len(a) < len(b):
                break
        a, b = b, a
    return len(a) == 1


def partitions_upto(N):
    p = [0] * (N + 1)
    p[0] = 1
    pent = []
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        if g1 > N:
            break
        s = 1 if k % 2 else -1
        pent.append((g1, s))
        g2 = k * (3 * k + 1) // 2
        if g2 <= N:
            pent.append((g2, s))
        k += 1
    for n in range(1, N + 1):
        t = 0
        for g, s in pent:
            if g > n:
                break
            t += s * p[n - g]
        p[n] = t
    return p


def parts_dp(N):
    q = [1] + [0] * N
    for part in range(1, N + 1):
        for n in range(part, N + 1):
            q[n] += q[n - part]
    return q


def up(x):
    x = F(x)
    return F(-((-x.numerator * PREC) // x.denominator), PREC)


def dn(x):
    x = F(x)
    return F((x.numerator * PREC) // x.denominator, PREC)


def sqrt_lo(x, prec=10 ** 40):
    x = F(x)
    return F(isqrt((x.numerator * prec * prec) // x.denominator), prec)


def sqrt_hi(x, prec=10 ** 40):
    return sqrt_lo(x, prec) + F(1, prec)


def exp_hi(x):
    """rational upper bound for e^x, x >= 0."""
    x = F(x)
    require(x >= 0, "upper exponential bound requires a nonnegative argument")
    k = 0
    y = x
    while y > F(1, 8):
        y /= 2
        k += 1
    y = up(y)
    s, term = F(0), F(1)
    for i in range(1, 30):
        s += term
        term = up(term * y / i)
    s = up(s + 2 * term)
    for _ in range(k):
        s = up(s * s)
    return s


def exp_lo_inv_hi(x):
    """rational upper bound for e^{-x}, x >= 0 (1/partial Taylor sum)."""
    s, t = F(0), F(1)
    for i in range(1, 80):
        s += t
        t = t * F(x) / i
    return up(1 / s)


def binom_q(a, k):
    r = F(1)
    for i in range(k):
        r = r * (a - i) / (i + 1)
    return r


def mu_lo(n):
    return dn(PI_LO / 6 * sqrt_lo(F(24 * n - 1)))


def hermite_he(d):
    a, b = [1], [0, 1]
    if d == 0:
        return a
    for n in range(1, d):
        c = [0] * (n + 2)
        for i, v in enumerate(b):
            c[i + 1] += v
        for i, v in enumerate(a):
            c[i] -= n * v
        a, b = b, c
    return b


def peval(p, x):
    s = F(0)
    for c in reversed(p):
        s = s * x + c
    return s


def deriv(c):
    return [i * c[i] for i in range(1, len(c))]


def taylor_dev(coeffs, y, Delta):
    tot, c, j, fact = F(0), list(coeffs), 0, 1
    while len(c) > 1:
        c = deriv(c)
        j += 1
        fact *= j
        tot += abs(peval(c, y)) * Delta ** j / fact
    return tot


def box_abs(coeffs, y, Delta):
    return abs(peval(coeffs, y)) + taylor_dev(coeffs, y, Delta)


def int_partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield []
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in int_partitions(n - p, p):
            yield [p] + rest


def num_set_partitions(lam):
    from collections import Counter
    den = 1
    for p in lam:
        den *= factorial(p)
    for _, m in Counter(lam).items():
        den *= factorial(m)
    return factorial(sum(lam)) // den


def precompute(d, mu1, K=24):
    mu = F(mu1)
    require(mu >= 100 and mu > 3 * d, "tail monotonicity domain")

    def gam_abs(k):
        # |gamma_k| <= mu |binom(1/2,k)| + 1/k + 1.5 * 2^k / mu   (mu >= 100)
        return mu * abs(binom_q(F(1, 2), k)) + F(1, k) + F(3, 2) * 2 ** k / mu
    kappa_lo = 1 - F(4) / mu
    kappa_hi = 1 - F(4) / mu + F(31, 10) / mu ** 2
    delta_lo = dn(sqrt_lo(dn(C_LO ** 2 / (4 * mu ** 3) * kappa_lo)))
    delta_hi = up(sqrt_hi(up(C_HI ** 2 / (4 * mu ** 3) * kappa_hi)))
    g = {k: up(gam_abs(k) * C_HI ** k / mu ** (2 * k)) for k in range(3, K + 1)}

    def H(r):
        s = F(0)
        for k in range(max(3, r), K + 1):
            s = up(s + g[k] * F(factorial(k), factorial(k - r)) * d ** (k - r))
        q = up(2 * C_HI * d * (1 + F(1, K)) ** r / mu ** 2)
        require(q < F(1, 2), "Taylor tail ratio")
        MK1 = (mu + 3) * 2 ** (K + 1) * C_HI ** (K + 1) / mu ** (2 * (K + 1)) * (K + 1) ** r * d ** (K + 1 - r)
        return up(s + MK1 / (1 - q))
    H0 = H(0)
    rho = {r: up(H(r) / delta_lo ** r) for r in range(1, d + 1)}
    gam3_hi = mu / 16 - F(1, 3) + F(15, 48) / mu + F(30, 48) / mu ** 2
    eta3bar_max = up(48 * gam3_hi / (dn(mu * sqrt_lo(mu)) * dn(kappa_lo * sqrt_lo(kappa_lo))))
    wiggle = up(rho[4] * delta_hi * d) if d >= 4 else F(0)
    Delta = up(delta_hi * d + rho[1])
    # delta_lo is an endpoint bound, not a uniform positive lower bound.
    # Group delta^(-d) with exp(-mu/2): the envelope is proportional to
    # (1-4/mu)^(-d/2) * mu^(3*d/2) * exp(-mu/2). The log derivative of
    # the last two factors is (3*d-mu)/(2*mu), negative on this domain.
    eps = 2 * exp_lo_inv_hi(mu / 2)   # >= max |eps_m|, m >= n
    He = {k: hermite_he(k) for k in range(0, d + 1)}
    lams = [lam for lam in int_partitions(d) if any(p >= 2 for p in lam) and [p for p in lam if p >= 2] != [3]]
    return dict(d=d, mu=mu, delta_lo=delta_lo, delta_hi=delta_hi, H0=H0, rho=rho,
                e3_lo=-wiggle, e3_hi=eta3bar_max + wiggle, eta3bar_max=eta3bar_max,
                Delta=Delta, eps=eps, He=He, lams=lams)


def point_check(pre, y):
    d, rho, He, Delta = pre["d"], pre["rho"], pre["He"], pre["Delta"]
    y = F(y)
    A0 = peval(He[d], y)
    B0 = comb(d, 3) * peval(He[d - 3], y) if d >= 3 else F(0)
    dA = taylor_dev(He[d], y, Delta)
    dB = comb(d, 3) * taylor_dev(He[d - 3], y, Delta) if d >= 3 else F(0)
    sig = 1 if A0 > 0 else -1
    lin_min = min(sig * pre["e3_lo"] * B0, sig * pre["e3_hi"] * B0)
    Mmin = sig * A0 - dA + lin_min - max(abs(pre["e3_lo"]), abs(pre["e3_hi"])) * dB
    Rb = F(0)
    for lam in pre["lams"]:
        ones = lam.count(1)
        term = num_set_partitions(lam) * box_abs(He[ones], y, Delta)
        for p in lam:
            if p >= 2:
                term *= rho[p]
        Rb += term
    Rb = up(Rb)
    margin = Mmin - Rb
    dl, dh, H0 = pre["delta_lo"], pre["delta_hi"], pre["H0"]
    Eeps = up((1 / dl ** d) * 2 ** d * exp_hi(H0 + dh * abs(y) * d) * pre["eps"])
    Pmin_inv = exp_hi(dh * abs(y) * d + dh * dh * d * d / 2 + H0)
    ok = margin > 0 and margin > Eeps * Pmin_inv
    return dict(y=y, sign=sig, He=A0, Mmin=Mmin, R=Rb, margin=margin, Eeps=Eeps, ok=ok)


def lehmer_eps_check():
    """|eps_m| <= 2 e^{-mu/2} for mu >= 100, from Lehmer's bound:
    |eps| <= e^{-mu/2} [1/sqrt2 + 15.12/mu + 2e^{-3mu/2} + sqrt2 e^{-mu} + 0.63 mu^2 e^{-mu/2}] / (1 - 1/mu).
    Each bracket term is decreasing for mu >= 100; evaluate at mu = 100 exactly."""
    mu = F(100)
    inv_sqrt2_hi = sqrt_hi(F(1, 2))
    tail = 2 * exp_lo_inv_hi(F(3, 2) * mu) + sqrt_hi(2) * exp_lo_inv_hi(mu) + F(63, 100) * mu ** 2 * exp_lo_inv_hi(mu / 2)
    val = (inv_sqrt2_hi + F(1512, 100) / mu + tail) / (1 - 1 / mu)
    # constant 15.12 >= 4 * 6 * 2^{-2/3} (from 6 * 2^{-2/3} mu^2 * (8/mu^3) sinh(mu/2) <= 15.12 e^{mu/2}/mu)
    two_m23_hi = F(63, 100)  # 2^{-2/3} = 0.62996... < 0.63
    const_ok = (two_m23_hi ** 3 * 4 > 1) and (24 * two_m23_hi <= F(1512, 100)) and (6 * two_m23_hi / 6 <= F(63, 100))
    return val < 2 and const_ok, val


def precompute2(d, mu1, K=24):
    pre = precompute(d, mu1, K)
    mu = pre["mu"]
    kappa_lo = 1 - F(4) / mu
    gam4_lo = -5 * mu / 128 + F(1, 4) - (F(105) / mu + F(212) / mu ** 2) / 384
    # eta4bar >= 384 gam4_lo / (mu^2 kappa_lo^2)   (gam4_lo < 0)
    eta4bar_lo = -up(-384 * gam4_lo / (mu ** 2 * kappa_lo ** 2))
    wig4 = up(pre["rho"][5] * pre["delta_hi"] * d) if d >= 5 else F(0)
    pre["e4_lo"] = eta4bar_lo - wig4
    pre["e4_hi"] = wig4
    pre["N33"] = comb(d, 3) * comb(d - 3, 3) // 2 if d >= 6 else 0
    excl = ([3], [4], [3, 3])
    pre["lams2"] = [lam for lam in int_partitions(d)
                    if any(p >= 2 for p in lam) and sorted([p for p in lam if p >= 2], reverse=True) not in excl]
    return pre


def point_check2(pre, y):
    d, rho, He, Delta = pre["d"], pre["rho"], pre["He"], pre["Delta"]
    y = F(y)
    A0 = peval(He[d], y)
    B0 = comb(d, 3) * peval(He[d - 3], y)
    C0 = comb(d, 4) * peval(He[d - 4], y) if d >= 4 else F(0)
    D0 = pre["N33"] * peval(He[d - 6], y) if d >= 6 else F(0)
    dA = taylor_dev(He[d], y, Delta)
    dB = comb(d, 3) * taylor_dev(He[d - 3], y, Delta)
    dC = comb(d, 4) * taylor_dev(He[d - 4], y, Delta) if d >= 4 else F(0)
    dD = pre["N33"] * taylor_dev(He[d - 6], y, Delta) if d >= 6 else F(0)
    sig = 1 if A0 > 0 else -1
    e3lo, e3hi, e4lo, e4hi = pre["e3_lo"], pre["e3_hi"], pre["e4_lo"], pre["e4_hi"]
    # min over eta3 in [e3lo,e3hi], eta4 in {e4lo,e4hi} of sig*(A0 + eta3 B0 + eta4 C0 + eta3^2 D0)
    cands3 = [e3lo, e3hi]
    if D0 != 0:
        v = -B0 / (2 * D0)
        if e3lo < v < e3hi:
            cands3.append(v)
    best = None
    for e4 in (e4lo, e4hi):
        for e3 in cands3:
            val = sig * (A0 + e3 * B0 + e4 * C0 + e3 * e3 * D0)
            best = val if best is None or val < best else best
    m3 = max(abs(e3lo), abs(e3hi))
    m4 = max(abs(e4lo), abs(e4hi))
    Mmin = best - dA - m3 * dB - m4 * dC - m3 * m3 * dD
    Rb = F(0)
    for lam in pre["lams2"]:
        ones = lam.count(1)
        term = num_set_partitions(lam) * box_abs(He[ones], y, Delta)
        for p in lam:
            if p >= 2:
                term *= rho[p]
        Rb += term
    Rb = up(Rb)
    margin = Mmin - Rb
    dl, dh, H0 = pre["delta_lo"], pre["delta_hi"], pre["H0"]
    Eeps = up((1 / dl ** d) * 2 ** d * exp_hi(H0 + dh * abs(y) * d) * pre["eps"])
    Pmin_inv = exp_hi(dh * abs(y) * d + dh * dh * d * d / 2 + H0)
    ok = margin > 0 and margin > Eeps * Pmin_inv
    return dict(y=y, sign=sig, He=A0, Mmin=Mmin, R=Rb, margin=margin, Eeps=Eeps, ok=ok)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def certificate(d, tail_start, points):
    """Accept only d+1 strictly increasing rational points with certified alternating signs."""
    if not 6 <= d <= 12 or len(points) != d + 1:
        return False
    if any(type(y) not in (int, F) for y in points):
        return False
    if any(a >= b for a, b in zip(points, points[1:])):
        return False
    mu = mu_lo(tail_start)
    if mu < 100 or mu <= 3 * d:
        return False
    prepare, evaluate = (precompute, point_check) if d <= 9 else (precompute2, point_check2)
    bounds = prepare(d, mu)
    rows = [evaluate(bounds, y) for y in points]
    return (all(row["ok"] and row["He"] != 0 for row in rows)
            and all(a["sign"] != b["sign"] for a, b in zip(rows, rows[1:])))


def check_pi_interval():
    """Enclose pi using Machin's identity and the alternating arctangent series."""
    def arctan_bounds(x):
        lower = sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(16))
        return lower, lower + x**33 / 33

    a_lo, a_hi = arctan_bounds(F(1, 5))
    b_lo, b_hi = arctan_bounds(F(1, 239))
    require(PI_LO <= 16*a_lo - 4*b_hi <= 16*a_hi - 4*b_lo <= PI_HI,
            "pi endpoints do not enclose the Machin bounds")


def order_regressions():
    # Swapping same-parity entries preserves alternating signs while all points
    # remain distinct. The final example repeats the audit's single interval.
    for d in (6, 10):
        _, tail_start, _, data = CASES[d]
        points = list(map(F, data.split()))
        swapped = points.copy()
        swapped[0], swapped[2] = swapped[2], swapped[0]
        duplicate = points.copy()
        duplicate[2] = duplicate[1]
        repeated_pair = [points[i % 2] for i in range(d + 1)]
        for bad in (swapped, duplicate, repeated_pair, points[:-1]):
            require(not certificate(d, tail_start, bad), f"d={d}: accepted invalid points")


def check_tail_six_boxes():
    """Check the outward rational bounds used in the degree-six Lean theorem."""
    _, tail, _, data = CASES[6]
    bounds = precompute(6, mu_lo(tail))
    require(bounds["Delta"] <= F(19, 1000), "degree-six displacement bound")
    require(-F(4, 1000) <= bounds["e3_lo"] and bounds["e3_hi"] <= F(302, 1000),
            "degree-six cubic coefficient interval")
    budgets = [303, 24, 4, 5, 6, 20, 310]
    points = list(map(F, data.split()))
    require(len(points) == len(budgets), "degree-six budget count")
    delta = bounds["delta_hi"]
    for y, budget in zip(points, budgets):
        row = point_check(bounds, y)
        inverse_weight = exp_hi(6 * delta * abs(y) + 18 * delta ** 2 + bounds["H0"])
        require(row["R"] + row["Eeps"] * inverse_weight < budget,
                f"degree-six omitted terms and perturbation exceed budget at y={y}")


def main():
    check_pi_interval()
    order_regressions()
    print("PASS  Strict order, distinctness and point count for both certificate orders.", flush=True)
    require(lehmer_eps_check()[0], "Lehmer error envelope failed")
    check_tail_six_boxes()
    print("PASS  Degree-six Lean parameter bounds and all seven remainder budgets.", flush=True)
    last = max(tail + d - 1 for d, (_, tail, _, _) in CASES.items())
    partitions = partitions_upto(last)
    # Independent part-by-part DP also covers every claimed threshold and its
    # degree-shifted coefficients on both sides of the last failure.
    boundary = max(threshold + d for d, (threshold, _, _, _) in CASES.items())
    require(partitions[:boundary + 1] == parts_dp(boundary), "partition recurrence mismatch")
    require(partitions[1000] == 24061467864032622473692149727991, "p(1000) mismatch")
    print("PASS  Lehmer envelope and independent partition counts.", flush=True)
    for d, (threshold, tail, expected_failures, data) in CASES.items():
        points = list(map(F, data.split()))
        require(certificate(d, tail, points), f"d={d}: analytic tail failed")
        coefficients = [comb(d, j) for j in range(d + 1)]
        failures = []
        for n in range(1, tail):
            poly = [c * partitions[n + j] for j, c in enumerate(coefficients)]
            roots = sturm_int_distinct(poly)
            if roots < d:
                require(squarefree_mod_p(poly), f"d={d}, n={n}: squarefreeness undecided")
                failures.append(n)
            if n in (threshold - 1, threshold):
                expected_roots = d - 2 if n == threshold - 1 else d
                require(roots == expected_roots, f"d={d}, n={n}: boundary mismatch")
        require(len(failures) == expected_failures and failures[-1] + 1 == threshold,
                f"d={d}: last failure or count mismatch")
        print(f"PASS  d={d}, N(d)={threshold}, last failure={failures[-1]}, "
              f"{len(failures)} nonhyperbolic shifts in [1,{tail-1}], tail from {tail}", flush=True)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
