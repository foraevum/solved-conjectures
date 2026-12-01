"""Verify a negative elementary coefficient on a 626-vertex spider.

Two independent computations: an edge-subset sum on the actual tree and
coefficient extraction from path expansions. No external packages or files.
"""

from collections import Counter
from math import comb


def spider(legs):
    graph = [[]]
    for length in legs:
        previous = 0
        for _ in range(length):
            vertex = len(graph)
            graph.append([previous])
            graph[previous].append(vertex)
            previous = vertex
    return graph


def verify_graph(graph, a, b):
    assert b >= 2 and b % 2 == 0 and b % 3 != 2 and a == b*b + b and a >= b
    assert len(graph) == a + b + 2 and sum(map(len, graph)) == 2*(len(graph)-1)
    assert Counter(map(len, graph)) == {1: 3, 2: len(graph)-4, 3: 1}
    assert len(graph[0]) == 3
    seen = {0}
    legs = []
    for neighbor in graph[0]:
        previous, current = 0, neighbor
        length = 0
        while True:
            assert current not in seen and previous in graph[current]
            seen.add(current)
            length += 1
            following = [v for v in graph[current] if v != previous]
            if not following:
                break
            assert len(following) == 1
            previous, current = current, following[0]
        legs.append(length)
    assert len(seen) == len(graph) and sorted(legs) == [1, b, a]


def product(x, y):
    return (x[0]*y[0], x[0]*y[1] + x[1]*y[0])


def add(old, new):
    return old[0] + new[0], old[1] + new[1]


def edge_subset_certificate(graph, d, at=0):
    """Specialize e_d=1, e_(d+1)=at+t, all others=0 in Z[t]/(t^2)."""
    n = len(graph)
    signed_power = [(0, 0)] * (n + 1)
    for size in range(1, n + 1):
        const = (size if size == d else 0) + (at*size if size == d+1 else 0)
        linear = size if size == d+1 else 0
        if size > d:
            u, v = signed_power[size-d]
            const -= u
            linear -= v
        if size > d+1:
            u, v = signed_power[size-d-1]
            const -= at*u
            linear -= u+at*v
        signed_power[size] = const, linear

    def close(table):
        value = (0, 0)
        for size, weight in table.items():
            value = add(value, product(weight, signed_power[size]))
        return value

    parent = {0: -1}
    order = [0]
    for v in order:
        for child in graph[v]:
            if child != parent[v]:
                assert child not in parent
                parent[child] = v
                order.append(child)
    tables = {}
    for v in reversed(order):
        current = {1: (1, 0)}
        for child in graph[v]:
            if child == parent[v]:
                continue
            other = tables.pop(child)
            closed = close(other)
            joined = {}
            for size, weight in current.items():
                joined[size] = add(joined.get(size, (0, 0)), product(weight, closed))
                for extra, term in other.items():
                    new_size = size + extra
                    joined[new_size] = add(joined.get(new_size, (0, 0)), product(weight, term))
            current = {s: x for s, x in joined.items() if x != (0, 0)}
        tables[v] = current
    return close(tables[0])


def path_one_exception(d, copies):
    if copies == 0:
        return d+1
    return (d+1)*(d-1)**copies + copies*d*d*(d-1)**(copies-1)


def factored_witness(d, k):
    u = d*k*k - 1
    return (1-d**3*k*(k-1)) * (d-1)**(u-2)


def check_symbolic_identity():
    # After extracting (d-1)^(u-2), both expressions are polynomials in d,k.
    # Their difference has separate degrees at most 4 and 2 respectively.
    for d in range(2, 7):
        for k in range(2, 5):
            u = d*k*k-1
            expanded = ((d+1)*(d-1)**2 + u*d*d*(d-1)
                        - d*((d+1)*(d-1) + (u-k)*d*d))
            assert expanded == 1-d**3*k*(k-1)


def projection(n):
    """Every coefficient after retaining the elementary generators e5 and e6."""
    def path(u, v):
        if min(u,v) < 0:
            return 0
        if not u and not v:
            return 1
        left = comb(u+v-1, v)*5*4**(u-1)*5**v if u else 0
        right = comb(u+v-1, u)*6*4**u*5**(v-1) if v else 0
        return left+right

    for v in range(n//6+1):
        u, remainder = divmod(n-6*v, 5)
        if remainder == 0:
            yield (u,v,path(u,v)-1280*path(u-5,v))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this certificate.")
    check_symbolic_identity()
    a, b, d, k = 600, 24, 5, 5
    u = d*k*k - 1
    graph = spider((a, b, 1))
    verify_graph(graph, a, b)
    assert b+1 == d*k and d+1 + d*u == len(graph) and u == 124
    graph_value = edge_subset_certificate(graph, d)
    path_value = (path_one_exception(d, u)
                  - d*(d-1)**(k-1)*path_one_exception(d, u-k))
    assert graph_value == (0, path_value)
    assert path_value == factored_witness(d, k) == -2499*4**122 < 0
    terms = list(projection(len(graph)))
    assert len(terms) == 21 and terms[0] == (124,1,path_value)
    for value in range(1,22):
        exact, derivative = edge_subset_certificate(graph,d,at=value)
        assert exact == sum(c*value**v for _,v,c in terms)
        assert derivative == sum(c*v*value**(v-1) for _,v,c in terms)
    print("PASS: S(600,24,1), 626 vertices, [e_(6,5^124)] =", path_value)
    print("PASS: factored polynomial identity and 21 projected coefficients")
