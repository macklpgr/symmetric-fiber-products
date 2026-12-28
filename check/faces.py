"""Exact face counts for polytopes given by linear inequalities.

A polytope is a list of rows (a, b) with integer or rational entries, meaning
a.x <= b. The double description method gives its vertices with the set of tight
rows, in integers. Every nonempty face is an intersection of the sets of
vertices on single rows, so the faces are the distinct nonempty intersections.
Nothing is assumed about dimension or redundancy. An equation is two rows.
"""
from fractions import Fraction
from math import gcd


def primitive(v):
    if any(isinstance(x, float) for x in v):
        raise TypeError("inexact entry")
    m = 1
    for x in v:
        d = Fraction(x).denominator
        m = m * d // gcd(m, d)
    v = [int(x * m) for x in v]
    g = 0
    for x in v:
        g = gcd(g, x)
    return tuple(x // g for x in v) if g else tuple(v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def basis(rows, n):
    """Indices of n independent rows and vectors v_j with rows[i].v_j = d_ij."""
    red, idx = [], []
    for i, r in enumerate(rows):
        v = [Fraction(x) for x in r]
        for p, w in red:
            if v[p]:
                c = v[p]
                v = [x - c * y for x, y in zip(v, w)]
        p = next((k for k, x in enumerate(v) if x), None)
        if p is None:
            continue
        red.append((p, [x / v[p] for x in v]))
        idx.append(i)
        if len(idx) == n:
            break
    if len(idx) < n:
        raise ValueError("unbounded")
    m = [[Fraction(x) for x in rows[i]] + [Fraction(int(i == j)) for j in idx] for i in idx]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c])
        m[c], m[p] = m[p], m[c]
        s = m[c][c]
        m[c] = [x / s for x in m[c]]
        for r in range(n):
            if r != c and m[r][c]:
                s = m[r][c]
                m[r] = [x - s * y for x, y in zip(m[r], m[c])]
    return idx, [[m[r][n + j] for r in range(n)] for j in range(n)]


def rays(rows, n):
    """Extreme rays of {x : r.x >= 0 for all rows r}, with bit masks of tight rows."""
    idx, inv = basis(rows, n)
    out = []
    for j in range(n):
        out.append((primitive(inv[j]), sum(1 << idx[k] for k in range(n) if k != j)))
    used = set(idx)
    for i, r in enumerate(rows):
        if i in used:
            continue
        pos, neg, zero = [], [], []
        for v, z in out:
            s = dot(r, v)
            (pos if s > 0 else neg if s < 0 else zero).append((v, z, s))
        new = [(v, z) for v, z, _ in pos] + [(v, z | 1 << i) for v, z, _ in zero]
        masks = [z for _, z in out]
        for v, z, s in pos:
            for w, y, t in neg:
                c = z & y
                if c.bit_count() >= n - 2 and sum(1 for m in masks if m & c == c) == 2:
                    new.append((primitive([s * b - t * a for a, b in zip(v, w)]), c | 1 << i))
        out = new
    return out


def vertices(poly):
    """Vertices of a bounded polytope with the masks of tight rows, and the rows."""
    n = len(poly[0][0]) + 1
    rows = [primitive([-x for x in a] + [b]) for a, b in poly]
    if any(r[-1] < 0 and not any(r[:-1]) for r in rows):
        return [], rows
    rows = [r for r in dict.fromkeys(rows) if any(r[:-1])] + [tuple([0] * (n - 1) + [1])]
    out = []
    for v, z in rays(rows, n):
        if v[-1] == 0:
            raise ValueError("unbounded")
        out.append(([Fraction(x, v[-1]) for x in v[:-1]], z))
    return out, rows


def closure(sets, full):
    """All nonempty intersections of the given bit masks, with the full mask."""
    seen, todo = {full}, [full]
    sets = [s for s in set(sets) if s]
    while todo:
        f = todo.pop()
        for s in sets:
            g = f & s
            if g and g not in seen:
                seen.add(g)
                todo.append(g)
    return seen


def lattice(poly):
    """Vertices, and the nonempty faces as bit masks of vertices."""
    vs, rows = vertices(poly)
    if not vs:
        return [], set()
    sets = [sum(1 << k for k, (_, z) in enumerate(vs) if z >> i & 1) for i in range(len(rows))]
    return [v for v, _ in vs], closure(sets, (1 << len(vs)) - 1)


def count(poly):
    """The number of nonempty faces, the whole polytope included."""
    return len(lattice(poly)[1])


def hull(points):
    """Irredundant inequalities a.x <= 1 of a full-dimensional hull around 0."""
    return [(v, 1) for v, _ in vertices([(list(p), 1) for p in points])[0]]


def equation(a, b=0):
    return [(list(a), b), ([-x for x in a], -b)]


def pad(a, left, right):
    return [0] * left + list(a) + [0] * right


def over(K, k, S):
    """K cut by conditions S on its first coordinates."""
    return K + [(pad(a, 0, k - len(a)), b) for a, b in S]


def fiber(K, k, D, d, n):
    """Fiber product over R^n when each map reads off the first n coordinates."""
    return ([(pad(a, 0, d - n), b) for a, b in K]
            + [(list(a[:n]) + [0] * (k - n) + list(a[n:]), b) for a, b in D])


def pull(poly, matrix):
    """The polytope {z : M z in poly}, where M is given by its rows."""
    cols = range(len(matrix[0]))
    return [([sum(x * r[j] for x, r in zip(a, matrix)) for j in cols], b) for a, b in poly]
