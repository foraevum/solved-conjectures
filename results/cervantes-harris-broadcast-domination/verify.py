"""Verify four periodic broadcasts in the infinite graph and audit centered windows."""
from collections import deque
from fractions import Fraction

DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))
PATTERNS = (
    (4, lambda x, y: (x - 2*y) % 4, {(0, 0)}, "4323 1112 2232 1211"),
    (5, lambda x, y: (x - y) % 5, {(0, 0), (2, 1)}, "4324 2233 3442 4324 3442"),
    (2, lambda x, y: x % 2 + 2*(y % 2), {(0, 0), (3, 1)}, "5333 4444 4455 3533"),
    (7, lambda x, y: (x - 2*y) % 7, {(0, 0), (1, 1), (3, 3), (4, 2)},
     "4444 4565 5454 6545 4444 4445 4544"),
)


def ball(port, radius):
    origin = (0, 0, port)
    dist = {origin: 0}
    queue = deque([origin])
    while queue:
        v = queue.popleft()
        if dist[v] == radius:
            continue
        x, y, p = v
        dx, dy = DIRECTIONS[p]
        for w in ((x, y, (p + 1) % 4), (x, y, (p - 1) % 4),
                  (x + dx, y + dy, (p + 2) % 4)):
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def window(n):
    return {(x, y, p) for x in range(-n, n+1) for y in range(-n, n+1)
            for p, (a, b) in enumerate(DIRECTIONS) if abs(x+a) <= n and abs(y+b) <= n}


def check_patterns():
    balls = [ball(p, 3) for p in range(4)]
    for dist in balls:
        assert [sum(d == j for d in dist.values()) for j in range(4)] == [1, 3, 5, 8]
    for r, (m, residue, towers, rows) in enumerate(PATTERNS, 1):
        count = 0
        for x in range(m):
            for y in range(m):
                z = residue(x, y)
                for p, dist in enumerate(balls):
                    count += (z, p) in towers
                    received = sum(4 - d for (a, b, q), d in dist.items()
                                   if (residue(x+a, y+b), q) in towers)
                    assert received == int(rows.split()[z][p]) and received >= r
        density = Fraction(count, 4 * m * m)
        assert density == Fraction(1, (16, 10, 8, 7)[r-1])
        print(f"(4,{r}): minimum reception {r}, {count} towers per {4*m*m} vertices, density {density}")


def check_core():
    for t in range(2, 13):
        k, n = t-1, t+2
        near = [ball(p, k) for p in range(4)]
        assert len(set(map(len, near))) == 1
        patch = window(n)
        assert len(patch) == 16*n*n + 8*n
        core = {(x, y, p) for x in range(-n+k+1, n-k)
                for y in range(-n+k+1, n-k) for p in range(4)}
        assert len(core) == 4*(2*n-2*k-1)**2
        assert all((x+a, y+b, q) in patch for x, y, p in core for a, b, q in near[p])
    print("All four ball sizes and core containments agree for strengths 2 through 12.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_patterns()
    check_core()
