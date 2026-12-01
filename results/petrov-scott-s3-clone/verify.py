#!/usr/bin/env python3
"""Reconstruct the shifted minor over integer word polynomials."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


def combine(terms):
    result = defaultdict(int)
    for word, coefficient in terms:
        result[word] += coefficient
    return {word: c for word, c in result.items() if c}


def difference(first, second):
    return combine([*first.items(), *((w, -c) for w, c in second.items())])


def multiply(first, second):
    return combine(
        ((a + c, b + d), i * j)
        for (a, b), i in first.items()
        for (c, d), j in second.items()
    )


@lru_cache(maxsize=None)
def shapes(weight):
    if weight < 0:
        return ()
    if weight == 0:
        return ('',)
    return tuple(
        digit + rest
        for digit in '12'
        for rest in shapes(weight - int(digit))
    )


@lru_cache(maxsize=None)
def down(shape):
    if not shape:
        return ()
    head, rest = shape[0], shape[1:]
    if head == '1':
        return (rest,)
    return ('1' + rest, *('2' + u for u in down(rest)))


@lru_cache(maxsize=None)
def schur(shape):
    if not shape:
        return {'': 1}
    head, rest = shape[0], shape[1:]
    if head == '2':
        return {w + 'y': c for w, c in schur(rest).items()}
    return combine([
        *((w + 'x', c) for w, c in schur(rest).items()),
        *((w + 'y', -c) for u in down(rest) for w, c in schur(u).items()),
    ])


def inverse(matrix):
    n = len(matrix)
    rows = [
        list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                factor = rows[i][j]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    one = {('', ''): 1}
    p, q = {('x', ''): 1}, {('y', ''): 1}
    x, y = {('', 'x'): 1}, {('', 'y'): 1}
    a = multiply(p, x)
    b = combine([
        *multiply(q, difference(multiply(x, x), y)).items(),
        *multiply(difference(multiply(p, p), q), y).items(),
    ])
    c = multiply(multiply(q, p), multiply(y, x))
    bands = {-1: one, 0: a, 1: b, 2: c}
    matrix = [[bands.get(j - i, {}) for j in range(3)] for i in range(3)]
    (top_left, top_right), (bottom_left, bottom_right) = [r[1:] for r in matrix[:2]]
    minor = difference(multiply(top_left, bottom_right), multiply(bottom_left, top_right))

    words = shapes(4)
    monomials = [w.replace('1', 'x').replace('2', 'y') for w in words]
    change = [[schur(s).get(w, 0) for s in words] for w in monomials]
    dual = inverse(change)
    coord = [
        [
            sum(dual[i][r] * minor.get((u, v), 0) * dual[j][s]
                for r, u in enumerate(monomials) for s, v in enumerate(monomials))
            for j in range(len(words))
        ]
        for i in range(len(words))
    ]
    target = words.index('121')
    require(coord[target][target] == -1, 'wrong (121,121) coefficient')
    opposite = sum(
        dual[target][r] * minor.get((u[::-1], v[::-1]), 0) * dual[target][s]
        for r, u in enumerate(monomials) for s, v in enumerate(monomials)
    )
    require(opposite == -1, 'wrong coefficient in the opposite word convention')
    require(all(c.denominator == 1 for row in coord for c in row), 'nonintegral coordinate')
    reconstructed = combine(
        ((u, v), coefficient * k * l)
        for i, row in enumerate(coord)
        for j, coefficient in enumerate(row) if coefficient
        for u, k in schur(words[i]).items()
        for v, l in schur(words[j]).items()
    )
    require(reconstructed == minor, 'full tensor expansion failed to reconstruct minor')
    print('Schur indices:', ', '.join(words))
    for row in coord:
        print(' '.join(f'{int(c):2d}' for c in row))
    print('PASS: full reconstruction and coefficient -1 at (121,121).')

    def specialize(poly):
        return combine((u.count('x') + v.count('x'), k) for (u, v), k in poly.items())

    def evaluate(poly, value):
        return sum(c * value ** k for k, c in poly.items())

    det = specialize(minor)
    require(det == {4: 3, 2: -8, 0: 4}, 'wrong specialized determinant')
    for i in range(2):
        for j in range(2):
            denominator = specialize(matrix[1 - i][2 - j])
            pole = int(i == j)
            require(denominator and evaluate(denominator, pole) == 0, 'missing pole')
            require(evaluate(det, pole) != 0, 'vanishing numerator')
    print('PASS: all four quasideterminant pole certificates.')


if __name__ == '__main__':
    main()
