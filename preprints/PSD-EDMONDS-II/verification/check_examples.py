"""Exact finite checks for Draft 0.4. Run with Python 3; no dependencies."""
from fractions import Fraction as F
from itertools import combinations, permutations, product


def coefficients(fn):
    # Both polynomials have degree at most three. Four distinct evaluations
    # determine their difference over the rationals.
    return tuple(fn(F(x)) for x in (-2, -1, 0, 2))


def polynomial_checks():
    slack_pairs = [
        (lambda x: 4+3*x**3-5*x-2*x*x, lambda x: (x-1)**2*(3*x+4)),
        (lambda x: 3*x**3-5*x-2*x*x, lambda x: -x*(1+x)*(5-3*x)),
        (lambda x: x**3+x-2*x*x, lambda x: x*(x-1)**2),
        (lambda x: 4+x**3+x-2*x*x, lambda x: (1+x)*(x*x-3*x+4)),
    ]
    for lhs, rhs in slack_pairs:
        assert coefficients(lhs) == coefficients(rhs)


def star_forest(vertices, edges):
    neighbors = {u: set() for u in vertices}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    remaining = set(vertices)
    while remaining:
        first = remaining.pop()
        component, front = {first}, [first]
        while front:
            for v in neighbors[front.pop()] & remaining:
                remaining.remove(v)
                component.add(v)
                front.append(v)
        center = max(component, key=lambda u: len(neighbors[u]))
        if neighbors[center] != component - {center} or any(
                neighbors[leaf] != {center} for leaf in component - {center}):
            return False
    return True


def graph_checks():
    total = triangle_free = stars = low_degree = 0
    for n in range(6):
        vertices = tuple(range(n))
        pairs = list(combinations(vertices, 2))
        triples = list(combinations(vertices, 3))
        paths = [tuple(tuple(sorted(uv)) for uv in zip(p, p[1:]))
                 for p in permutations(vertices, 4) if p[0] < p[-1]]
        for mask in range(1 << len(pairs)):
            edges = {edge for j, edge in enumerate(pairs) if mask & (1 << j)}
            triangle = any(all(e in edges for e in combinations(tr, 2)) for tr in triples)
            path = any(all(e in edges for e in p) for p in paths)
            star = star_forest(vertices, edges)
            degrees = {u: sum(u in e for e in edges) for u in vertices}
            low = all(d <= 1 for d in degrees.values())
            assert star == (not triangle and not path)
            assert star == all(min(degrees[u], degrees[v]) <= 1 for u, v in edges)
            assert low == all(not (set(e) & set(f)) for e, f in combinations(edges, 2))
            total += 1
            triangle_free += not triangle
            stars += star
            low_degree += low
    return total, triangle_free, stars, low_degree


def path_checks():
    # The determinants of consecutive principal blocks satisfy the exact
    # tridiagonal recurrence, using only squared edge entries.
    count = 0
    def contiguous_minors(s, t):
        entries = (s, t, s)
        for i, j in combinations(range(5), 2):
            d0, d1 = F(1), F(1)
            for z in entries[i:j-1]:
                d0, d1 = d1, d1 - z*d0
            yield d1
    for a, b in product(range(17), repeat=2):
        s, t = F(a, 16), F(b, 16)
        assert all(x >= 0 for x in contiguous_minors(s, t)) == (t <= (1-s)**2)
        count += 1
    s = t = F(1, 2)
    assert (1-s)**2 - t == F(-1, 4) and s + t == 1
    return count


if __name__ == "__main__":
    polynomial_checks()
    print("Polynomial identities verified by exact interpolation: 4")
    n, t, s, d = graph_checks()
    print(f"Labelled graphs on 0–5 vertices: {n}; triangle-free: {t}; star forests: {s}; max degree ≤1: {d}")
    print("P4 section: exact principal-minor tests at rational grid points:", path_checks())
    print("P4 midpoint: matching midpoint; determinant = -1/4")
