"""Check the residue obstruction and finite certificates for the two power towers."""

from functools import lru_cache
from math import lcm, prod


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def residue_certificate():
    require((pow(1, 30, 2) + 2) % 2 == 1 and 1**30 + 2 >= 2,
            "odd bases cannot represent 2")
    modulus = lcm(*range(1, 14))
    patterns = set()
    for base in range(0, modulus, 2):
        shifted = pow(base, 30, modulus) + 2
        patterns.add(tuple(d for d in range(1, 14) if shifted % d == 0))
    require(patterns == {(1, 2), (1, 2, 3, 6)}, "even residue patterns")
    require(all(sum(pattern) < 13 for pattern in patterns), "missing sum")
    require(13 <= 2**30 + 2, "target in range")
    print(f"Negative family: odd bases miss 2; all {modulus // 2} even classes miss 13.")


@lru_cache(None)
def factor(n):
    factors = []
    candidate = 2
    while candidate**2 <= n:
        exponent = 0
        while n % candidate == 0:
            exponent += 1
            n //= candidate
        if exponent:
            factors.append((candidate, exponent))
        candidate += 1
    if n > 1:
        factors.append((n, 1))
    return tuple(factors)


def divisors(n):
    result = [1]
    for prime, exponent in factor(n):
        result = [d * prime**j for d in result for j in range(exponent + 1)]
    return result


def degree(d):
    return prod((p - 1) * p**(e - 1) for p, e in factor(d))


def check_links(start, end, low):
    rows = sorted(set(divisors(end)) - set(divisors(start)), key=lambda d: (degree(d), d))
    slacks = []
    for d in rows:
        # |Phi_d(-x)| is within a factor 2^error of x^degree(d).
        error = 2**len(factor(d))
        slack = low - degree(d) - error
        require(degree(d) >= error and slack >= 0, f"factor bound at {d}")
        slacks.append(slack)
        low += degree(d) - error
    require(sum(map(degree, rows)) == end - start, "quotient degree")
    return len(rows), min(slacks)


def tower_certificate(a, step, prime, seed):
    require(a % 2 and a % seed == 0 and a % prime != 0, "tower parameters")
    prefix = 2 * (2**seed + 1)
    seed_chain = sorted(divisors(prefix))
    require(seed_chain[0] == 1 and seed_chain[-1] == prefix, "seed endpoints")
    require(all(c <= 2 * a for a, c in zip(seed_chain, seed_chain[1:])),
            "seed divisor chain")
    base_count, base_slack = check_links(seed, a, prefix.bit_length() - 1)
    step_count, step_slack = check_links(a, a * step, a)
    order = next(j for j in range(1, prime**2 + 1)
                 if pow(step, j, prime**2) == 1)
    require(order == (prime - 1) * prime, "multiplicative order")
    print(f"Positive-family certificate for {prime}^h: {base_count} seed links, "
          f"{step_count} induction links, slacks {base_slack} and {step_slack}, order {order}.")


if __name__ == "__main__":
    residue_certificate()
    tower_certificate(5 * 7 * 11 * 13 * 17 * 19 * 23, 5, 3, 35)
    tower_certificate(9 * 7 * 11 * 13, 3, 5, 9)
