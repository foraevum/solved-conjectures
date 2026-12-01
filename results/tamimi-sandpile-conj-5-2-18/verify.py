"""Check full Smith diagonals against an independent graph construction."""

from itertools import combinations
from math import gcd, isqrt, prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def reduced_laplacian(n):
    """Vertex n+1 is the sink. Its incident edges still increase the degrees."""
    sink = n + 1
    rows = [[0] * sink for _ in range(sink)]
    edges = [(i, i + 1) for i in range(n - 1)] + [(n, sink)]
    edges.extend((i, apex) for i in range(n) for apex in (n, sink))
    for u, v in edges:
        rows[u][u] += 1
        if v != sink:
            rows[v][v] += 1
            rows[u][v] -= 1
            rows[v][u] -= 1
    return rows


def smith_diagonal(matrix):
    """All operations are integral row/column swaps, additions or negations."""
    a = [row.copy() for row in matrix]
    size = len(a)
    for k in range(size):
        _, i, j = min(
            (abs(a[i][j]), i, j)
            for i in range(k, size) for j in range(k, size) if a[i][j]
        )
        a[k], a[i] = a[i], a[k]
        for row in a:
            row[k], row[j] = row[j], row[k]
        while True:
            if a[k][k] < 0:
                a[k] = [-x for x in a[k]]
            i = next((i for i in range(k + 1, size) if a[i][k]), None)
            if i is not None:
                q = a[i][k] // a[k][k]
                a[i] = [x - q*y for x, y in zip(a[i], a[k])]
                if a[i][k]:
                    a[i], a[k] = a[k], a[i]
                continue
            j = next((j for j in range(k + 1, size) if a[k][j]), None)
            if j is not None:
                q = a[k][j] // a[k][k]
                for row in a:
                    row[j] -= q * row[k]
                if a[k][j]:
                    for row in a:
                        row[k], row[j] = row[j], row[k]
                continue
            offender = next((row for row in a[k + 1:]
                             if any(x % a[k][k] for x in row[k + 1:])), None)
            if offender is None:
                break
            a[k] = [x + y for x, y in zip(a[k], offender)]
    require(all(i == j or v == 0 for i, row in enumerate(a)
                for j, v in enumerate(row)), 'off-diagonal entry')
    diagonal = [a[i][i] for i in range(size)]
    require(all(y % x == 0 for x, y in zip(diagonal, diagonal[1:])), 'divisibility')
    return diagonal


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**j * value * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, value in enumerate(rows[0]))


def check_minors(matrix, factors):
    size = len(matrix)
    for k in range(1, size + 1):
        indices = list(combinations(range(size), k))
        divisor = gcd(*(determinant([[matrix[i][j] for j in cols] for i in rows])
                        for rows in indices for cols in indices))
        require(divisor == prod(factors[:k]), ('minors', size, k))


def main():
    u_prev, u = 0, 1
    b_prev, b = 0, 1
    b_sum = 0
    eligible = 0
    for n in range(1, 2001):
        if is_prime(n) or is_prime(n + 2):
            eligible += 1
            if n >= 4:
                require(gcd(n + 2, u) == 1, ('common prime', n))
        if n <= 64:
            matrix = reduced_laplacian(n)
            factors = smith_diagonal(matrix)
            first = gcd(n + 2, u, n + 1 + b_sum)
            expected = [1] * (n - 1) + [first, (n + 2) * u // first]
            require(factors == expected, ('Smith diagonal', n, factors, expected))
            if n <= 3:
                boundary = {1: [1, 3], 2: [1, 4, 4], 3: [1, 1, 5, 15]}
                require(factors == boundary[n], ('boundary', n))
                check_minors(matrix, factors)
                print(f'n = {n}: {factors}')
            b_sum += b
            b_prev, b = b, 4*b - b_prev + 1
        u_prev, u = u, 4*u - u_prev
    print(f'Passed: 64 graph Smith diagonals and {eligible} prime-family indices through 2000.')


if __name__ == '__main__':
    main()
