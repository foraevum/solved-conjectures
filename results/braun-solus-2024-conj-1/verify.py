"""Exact box certificates for three weighted simplices and their four-label lift."""

from collections import Counter
from itertools import combinations


CASES = (
    ((2, 9, 24, 36), 72, (1, 16, 38, 16, 1)),
    ((5, 9, 30, 45), 90, (1, 19, 50, 19, 1)),
    ((4, 15, 40, 60), 120, (1, 26, 66, 26, 1)),
)
RELATIONS = {(1, 3), (1, 4), (2, 4)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_base(q, volume, counts):
    require(q == tuple(sorted(set(q))) and min(q) > 0, "invalid support")
    require(volume == 1 + sum(q), "volume mismatch")
    require(all(volume % weight == 0 for weight in q), "nonintegral polar")
    relations = {(i + 1, j + 1) for i, j in combinations(range(len(q)), 2)
                 if q[j] % q[i] == 0}
    require(relations == RELATIONS, "divisibility poset mismatch")

    # Row b gives barycentric numerators of box point b.
    rows = [(b,) + tuple(b * weight % volume for weight in q)
            for b in range(volume)]
    heights = []
    for b, row in enumerate(rows):
        height, remainder = divmod(sum(row), volume)
        require(remainder == 0 and height == b - sum(b * w // volume for w in q),
                f"invalid height at {b}")
        heights.append(height)
    require(Counter(heights) == dict(enumerate(counts)), "height histogram mismatch")
    atoms = [b for b in range(volume) if heights[b] == 1]

    # Every successful subtraction gives an edge to a smaller, certified index.
    words = [()]
    for b in range(1, volume):
        for atom in atoms:
            if atom > b:
                break
            previous = b - atom
            if all(x + y == z for x, y, z in zip(rows[atom], rows[previous], rows[b])):
                words.append(words[previous] + (atom,))
                break
        require(len(words) == b + 1, f"box point {b} has no decomposition")
        require(len(words[b]) == heights[b], f"incorrect summand count at {b}")
    print(f"q={q}  V={volume}  h*={counts}  {volume}/{volume} box points generated")
    return words


def g(b):
    return b - b // 8 - b // 3 - b // 2


def verify_chart(s, words):
    # D_a = D_1 + 24(a-1). The proof transports (i,r) to i*D_a+r.
    d1 = 24 + 24 // s
    checked = 0
    for j in range(s):
        for w in range(24):
            target = j * d1 + w
            terms = [divmod(u, d1) for u in words[target]]
            require(sum(i for i, r in terms) == j, "block index mismatch")
            require(sum(r for i, r in terms) == w, "residue mismatch")
            require(len(terms) == g(target) - j, "chart height mismatch")
            for i, r in terms:
                require(r < 24 and g(i * d1 + r) - i == 1, "invalid chart atom")
            checked += 1
    print(f"s={s}  {checked} chart decompositions")
    return checked


def main():
    charts = 0
    for q, volume, counts in CASES:
        words = verify_base(q, volume, counts)
        if q[0] in (2, 4):
            s = q[0]
            t = 1 + s
            require(q == (s, 3 * t, 8 * t, 12 * t), "wrong chart base")
            charts += verify_chart(s, words)
    require(charts == 144, "chart coverage mismatch")
    print("PASS: 282 box points and 144 chart decompositions")


if __name__ == "__main__":
    main()
