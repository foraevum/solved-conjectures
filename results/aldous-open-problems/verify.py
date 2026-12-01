#!/usr/bin/env python3
"""Exact finite certificates for the cat-and-mouse and Metropolis examples."""

from fractions import Fraction as Q
from itertools import combinations


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def solve(matrix, rhs):
    """Gauss-Jordan elimination with row pivoting. Reject a singular system."""
    n = len(rhs)
    rows = [list(map(Q, row)) + [Q(b)] for row, b in zip(matrix, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        check(pivot is not None, "singular linear system")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                c = rows[i][j]
                rows[i] = [a - c * b for a, b in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def verify_reversible(kernel, law):
    check(sum(law) == 1 and min(law) > 0, "invalid stationary distribution")
    for i, row in enumerate(kernel):
        check(min(row) >= 0 and sum(row) == 1, "invalid transition row")
        for j, value in enumerate(row):
            check(law[i] * value == law[j] * kernel[j][i], "detailed balance failed")
    check([dot(law, col) for col in zip(*kernel)] == law, "stationarity failed")


def hitting_times(kernel, target):
    n = len(kernel)
    mat = [[Q(i == j) - (0 if i == target else kernel[i][j])
            for j in range(n)] for i in range(n)]
    result = solve(mat, [int(i != target) for i in range(n)])
    for x in range(n):
        expected = 0 if x == target else 1 + dot(kernel[x], result)
        check(result[x] == expected and result[x] >= 0, "first-step equation failed")
    return result


def check_mouse():
    n = 11
    edges = [*combinations(range(4), 2), *combinations(range(4, 8), 2),
             (0, 4), (0, 8), (8, 9), (9, 10), (5, 10)]
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        check(i != j and j not in neighbors[i], "loop or duplicate edge")
        neighbors[i].add(j)
        neighbors[j].add(i)
    reached = {0}
    for _ in range(n - 1):
        reached |= set().union(*(neighbors[i] for i in reached))
    check(len(reached) == n and 9 in neighbors[10], "connectivity or mouse move failed")
    degrees = list(map(len, neighbors))
    check(degrees == [5, 3, 3, 3, 4, 4, 3, 3, 2, 2, 2], "wrong graph")
    kernel = [[Q(j in row, len(row)) for j in range(n)] for row in neighbors]
    stationary = [Q(d, 34) for d in degrees]
    verify_reversible(kernel, stationary)
    h = [hitting_times(kernel, target) for target in range(n)]
    maxima = [16, 30, 30, 30, Q(196, 11), Q(265, 11), Q(1247, 44),
              Q(1247, 44), Q(320, 11), Q(377, 11), Q(378, 11)]
    check(list(map(max, h)) == maxima, "wrong static maxima")
    static = h[10][1]
    check(static == max(maxima), "chosen static pair is suboptimal")
    check({(x, y) for x in range(n) for y in range(n) if h[y][x] == static}
          == {(1, 10), (2, 10), (3, 10)}, "unexpected maximizing pairs")

    # At each jump kill all mass landing at 10. The continuation H_9 already
    # vanishes at 9, so capture on the mouse's move needs no extra correction.
    payoff = [h[9][x] - h[10][x] if x != 10 else Q(0) for x in range(n)]

    def switch_interval(initial, baseline):
        mass = list(initial)
        mass[10] = Q(0)
        cutoff, time = 148, 17
        weight, exp_sum, gain_sum = Q(1), Q(0), Q(0)
        for k in range(cutoff + 1):
            exp_sum += weight
            gain_sum += weight * dot(mass, payoff)
            mass = [Q(0) if j == 10 else dot(mass, col)
                    for j, col in enumerate(zip(*kernel))]
            weight *= Q(time, k + 1)

        # Ratios beyond the cutoff are bounded by time/(cutoff+2).
        # A killed distribution has total mass at most one.
        exp_tail = weight / (1 - Q(time, cutoff + 2))
        error = max(map(abs, payoff)) * exp_tail
        check(gain_sum > error, "Poisson truncation does not certify a positive gain")
        lower = baseline + (gain_sum - error) / (exp_sum + exp_tail)
        upper = baseline + (gain_sum + error) / exp_sum
        return lower, upper

    stationary_means = [dot(stationary, row) for row in h]
    check(stationary_means == [Q(307, 34), Q(681, 34), Q(681, 34), Q(681, 34),
                               Q(4057, 374), Q(5281, 374), Q(13741, 748), Q(13741, 748),
                               Q(8545, 374), Q(10585, 374), Q(9497, 374)],
          "wrong stationary-start hitting times")
    lower, upper = switch_interval(stationary, stationary_means[10])
    check(Q("26.398161085201") <= lower <= upper <= Q("26.398161085202")
          < max(stationary_means) == stationary_means[9], "stationary-start enclosure failed")
    print("Stationary cat: best hide 10585/374 at 9; switch mean in [26.398161085201, 26.398161085202].")
    lower, upper = switch_interval([Q(x == 1) for x in range(n)], static)
    check(static < Q("35.397753449094") <= lower <= upper <= Q("35.397753449095"),
          "claimed time enclosure failed")
    print("G11: all 121 hitting times checked; static maximum 378/11.")
    print("Switch at time 17: 35.397753449094 <= E[M] <= 35.397753449095.")


def metropolis(proposal, p):
    """Solve the geometric stopping law, then construct the acceptance kernel."""
    n = len(proposal)
    if p == 0:
        law = [Q(1, n)] * n
    else:
        matrix = [[Q(i == j) - (1 - p) * proposal[j][i] for j in range(n)] for i in range(n)]
        law = solve(matrix, [p] + [0] * (n - 1))
    rows = []
    for i in range(n):
        row = [Q(0) if j == i else proposal[i][j] * min(1, law[j] / law[i])
               for j in range(n)]
        row[i] = 1 - sum(row)
        rows.append(row)
    verify_reversible(rows, law)
    return law, rows


def check_eigenvector(kernel, vector, eigenvalue):
    check(any(vector) and all(dot(row, vector) == eigenvalue * v
                              for row, v in zip(kernel, vector)), "incorrect eigenpair")


def check_complete():
    for n in range(3, 13):
        proposal = [[Q(i != j, n - 1) for j in range(n)] for i in range(n)]
        times = []
        for p in [Q(0), Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4), Q(9, 10)]:
            law, kernel = metropolis(proposal, p)
            a = Q(1, n) + (n - 1)**2 * p / (n * (n - p))
            check(law == [a] + [(1-a)/(n-1)] * (n-1), "incorrect complete-graph law")
            low = Q(-1, n - 1)
            second = 1 - 1 / ((n - 1) * a)
            # Independent eigenbasis: constants, the two-block contrast, and
            # n-2 independent differences supported on nonidentity vertices.
            check_eigenvector(kernel, [1] * n, 1)
            check_eigenvector(kernel, [1-a] + [-a] * (n-1), second)
            for i in range(2, n):
                check_eigenvector(kernel, [int(j == i) - int(j == 1) for j in range(n)], low)
            check(low <= second < 1, "unexpected eigenvalue ordering")
            times.append(1 / (1 - second))
            check(times[-1] == (n - 1) * a, "incorrect relaxation time")
        check(all(x < y for x, y in zip(times, times[1:])), "non-increasing sampled time")
        check(times[3] / times[0] == 1 + Q((n-1)**2, 2*n-1), "incorrect half-time ratio")
    print("K_n: exact target, eigenbasis, and relaxation ratios checked at 60 parameter pairs.")


def shifted_inertia(kernel, law, threshold):
    """Inertia of D_law (P - threshold I), congruent to the symmetric shift.

    Each shift used here has a nonzero diagonal pivot at every stage.
    Failure to find one is a certificate failure, never a zero-eigenvalue claim.
    """
    n = len(law)
    mat = [[law[i] * (kernel[i][j] - (threshold if i == j else 0)) for j in range(n)]
           for i in range(n)]
    check(all(mat[i][j] == mat[j][i] for i in range(n) for j in range(n)),
          "nonsymmetric inertia matrix")
    positive = negative = 0
    while mat:
        size = len(mat)
        pivot = next((i for i in range(size) if mat[i][i]), None)
        check(pivot is not None, "nonzero diagonal pivot required")
        mat[0], mat[pivot] = mat[pivot], mat[0]
        for row in mat:
            row[0], row[pivot] = row[pivot], row[0]
        d = mat[0][0]
        positive += d > 0
        negative += d < 0
        mat = [[mat[i][j] - mat[i][0] * mat[0][j] / d for j in range(1, size)]
               for i in range(1, size)]
    return positive, negative, n - positive - negative


def check_cycle():
    n = 12
    proposal = [[Q((i-j) % n in (1, n-1), 2) for j in range(n)] for i in range(n)]
    base, low, half = (metropolis(proposal, p) for p in (0, Q(1, 50), Q(1, 2)))
    check(half[0] == [Q(k, 2340) for k in [1351, 362, 97, 26, 7, 2, 1, 2, 7, 26, 97, 362]],
          "wrong stopped target on cycle")
    for theta, pair, expected in [(Q(171, 200), half, (1, 11, 0)),
                                  (Q(171, 200), base, (3, 9, 0)),
                                  (Q(7, 8), base, (1, 11, 0)),
                                  (Q(7, 8), low, (2, 10, 0))]:
        law, kernel = pair
        check(shifted_inertia(kernel, law, theta) == expected, "incorrect cycle inertia")
    print("C12: strict inertia brackets certify tau(1/2) < 200/29 < tau(0) < 8 < tau(1/50).")


if __name__ == "__main__":
    check_mouse()
    check_complete()
    check_cycle()
