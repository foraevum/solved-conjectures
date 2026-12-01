"""Exact certificate for the incidence graph of the affine plane of order three."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod

POINTS = list(product(range(3), repeat=2))
LINES = [t for t in combinations(range(9), 3)
         if all(sum(POINTS[p][i] for p in t) % 3 == 0 for i in range(2))]
RESIDUAL = [(-1,1,-1),(2,1,2),(0,1,0),(1,-1,0),(0,-1,2),
            (2,1,-2),(0,1,2),(-2,-1,0),(2,-1,-2)]

# The second witness has a Euclidean rational factor, in line-first column order.
FACTOR = [[Q(x) for x in row.split()] for row in (
    "0 0 0 0 0 0 0 0 0 0 0 0 -2 2 0 2 0 2 0 -3 2",
    "0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 -1 -1 1 1 -2 -1",
    "0 0 0 0 0 0 0 0 0 0 0 0 -2 2 0 0 3 -2 1 0 -2",
    "0 0 0 1/2 0 0 0 1/2 0 0 0 0 1/2 0 1/2 1 0 -1 0 -2 0",
    "0 0 0 1/2 0 0 0 -1/2 0 0 0 0 1/2 0 -1/2 -1 0 -1 0 -6 0",
    "0 1 0 0 0 4 0 0 0 0 0 0 1 4 0 1 -1 0 1/5 8/5 0",
    "0 2 0 0 0 -2 0 0 0 0 0 0 2 -2 0 2 1/2 0 2/5 -4/5 0",
    "0 0 0 0 0 0 1 0 0 0 0 1 0 1 0 0 0 -1/3 0 4/3 2",
    "1/2 0 0 0 0 0 0 0 0 0 9/14 0 1/2 1/2 -1/14 9/14 -3/2 -9/2 0 0 0",
    "0 0 0 0 0 0 0 0 1/3 1/3 0 0 0 0 2/3 0 2/3 -7/3 -2/3 0 7/3",
    "0 0 1 0 0 0 0 0 1/3 -2/21 0 0 1 0 5/21 0 17/3 2/3 -2/3 0 1/21",
    "0 0 -2/5 0 3/5 0 0 0 1/3 -2/21 0 0 -2/5 3/5 5/21 -3 -4/3 2/3 -2/3 0 1/21",
    "3/2 0 -2/5 0 -2/5 0 0 0 1/3 -2/21 -1/14 0 11/10 11/10 1/42 27/14 -7/6 7/6 -2/3 0 -34/21",
    "3/2 0 1/5 0 1/5 0 1 0 -1/6 1/21 -1/14 -1/2 17/10 27/10 -1/3 -15/14 5/6 -1/6 -7/6 -2/3 -4/21",
    "-3/2 0 -1/5 0 -1/5 0 1 0 1/6 -1/21 1/14 -1/2 -17/10 -7/10 1/3 15/14 -5/6 -1/2 -11/6 -2/3 -38/21",
)]

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def gram(cols):
    return [[dot(x,y) for y in cols] for x in cols]


def eliminate(matrix):
    """Return rank and the signed pivot product (determinant for a square full-rank matrix)."""
    a = [list(map(Q, row)) for row in matrix]
    rank, d = 0, Q(1)
    for j in range(len(a[0])):
        pivot = next((i for i in range(rank,len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        if rank != pivot:
            a[rank], a[pivot] = a[pivot], a[rank]
            d = -d
        v = a[rank][j]
        d *= v
        for i in range(rank+1, len(a)):
            if a[i][j]:
                c = a[i][j]/v
                a[i] = [u-c*w for u,w in zip(a[i],a[rank])]
        rank += 1
    return rank, d


def check_graph(matrix):
    assert len(matrix) == 21 and all(len(row) == 21 for row in matrix)
    assert all(matrix[i][i] > 0 for i in range(21))
    assert all(matrix[i][j] == matrix[j][i] for i,j in combinations(range(21),2))
    for i,j in combinations(range(21),2):
        assert bool(matrix[i][j]) == (i < 12 <= j and j-12 in LINES[i])
    assert eliminate(matrix)[0] == 15


def main():
    assert len(LINES) == 12
    assert sorted(ij for line in LINES for ij in combinations(line,2)) == list(combinations(range(9),2))
    assert all(any(len({color[p] for p in line}) == 1 for line in LINES)
               for color in product(range(2), repeat=9))

    h = gram(RESIDUAL)
    coords = [[Q(0) for _ in range(21)] for _ in range(15)]
    weights = []
    for l,(i,j,k) in enumerate(LINES):
        d = -Q(h[i][j]*h[i][k],h[j][k])
        assert d > 0
        weights.append(d)
        coords[l][l] = coords[l][12+i] = 1
        coords[l][12+j], coords[l][12+k] = -h[i][j]/d, -h[i][k]/d
    weights += [1]*3
    for p,u in enumerate(RESIDUAL):
        for k in range(3):
            coords[12+k][12+p] = u[k]
    m = [[sum(w*r[i]*r[j] for w,r in zip(weights,coords))
          for j in range(21)] for i in range(21)]
    check_graph(m)
    assert [m[12+p][12+p] for p in range(9)] == list(map(Q,
           "46/5 29 59/21 41/5 113/5 133/5 151/6 199/15 35".split()))
    labels = [*range(12),12,13,15]
    minor = [[m[i][j] for j in labels] for i in labels]
    rank,d = eliminate(minor)
    assert rank == 15 and d == Q(10,7)
    assert isqrt(d.numerator)**2 != d.numerator
    assert prod(weights) == Q(10,63)
    assert len(FACTOR) == 15 and all(len(row) == 21 for row in FACTOR)
    alternate = gram(list(zip(*FACTOR)))
    assert alternate != m
    check_graph(alternate)
    print("12 lines, 36 incidences, 512 colorings verified.")
    print("Original lab matrix: positive rational diagonal Gram form, rank 15.")
    print("Principal determinant 10/7 excludes a 15-row rational Euclidean factor.")
    print("Second matrix: rational Euclidean Gram factor 15 x 21, rank 15.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
