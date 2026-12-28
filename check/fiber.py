"""Exact tests of the fiber product inequalities on small random examples."""
import random
from fractions import Fraction as F
from faces import count, dot, equation, fiber, hull, lattice, over

rnd = random.Random(2812)


def simplex_point(n):
    """A random point of the cross-polytope with small denominators."""
    m = rnd.choice([2, 3, 4, 5])
    v = [0] * n
    for _ in range(rnd.randint(0, m)):
        i = rnd.randrange(n)
        v[i] += 1 if v[i] > 0 else -1 if v[i] < 0 else rnd.choice([1, -1])
    return [F(x, m) for x in v]


def body(n, k, extra, base, corners):
    """A symmetric k-polytope over the hull of the corners (first n coordinates)."""
    extra += k - n - 1
    while True:
        pts = [list(c) + [rnd.randint(-3, 3) for _ in range(k - n)] for c in corners]
        pts += [list(base()) + [rnd.randint(-4, 4) for _ in range(k - n)] for _ in range(extra)]
        try:
            return hull([q for p in pts for q in (p, [-x for x in p])])
        except ValueError:
            continue


def unit(n, i, s=1):
    return [s * int(i == j) for j in range(n)]


def section(K, k, T, n):
    return count(K + [r for i in range(n) if i not in T for r in equation(unit(k, i))])


def interval(trials):
    slack = None
    for _ in range(trials):
        data = []
        for _ in range(2):
            k = rnd.choice([2, 2, 3, 3, 4])
            P = body(1, k, rnd.randint(2, 4), lambda: simplex_point(1), [[1]])
            h = sorted({abs(v[0]) for v in lattice(P)[0]} | {F(0)})
            cuts = [s for s in h if s] + [(a + b) / 2 for a, b in zip(h, h[1:])]
            c = section(P, k, [], 1)
            slabs = [count(over(P, k, [([1], s), ([-1], s)])) for s in cuts]
            data.append((P, k, count(P), c, min([3 * c] + slabs)))
        (K, k, n1, c1, l1), (D, d, n2, c2, l2) = data
        t = count(fiber(K, k, D, d, 1))
        assert t >= n1 + F(l1 * (l2 - 3), 3) >= F(l1 * l2, 3)
        assert t >= c1 * c2 + F(max(l1 - c1, 0) * max(l2 - c2, 0), 2) >= F(l1 * l2, 3)
        assert t >= 3 ** (k + d - 1)
        r = F(3 * t, l1 * l2)
        slack = r if slack is None else min(slack, r)
    print(f"interval: {trials} pairs, smallest 3 N / (l l') = {float(slack):.4f}")


def cross(n, trials, dims):
    slack = None
    corners = [unit(n, i) for i in range(n)]
    for _ in range(trials):
        k, d = rnd.choice(dims)
        K = body(n, k, rnd.randint(1, 3), lambda: simplex_point(n), corners)
        D = body(n, d, rnd.randint(1, 3),
                 lambda: rnd.choice([[0] * n] + [unit(n, i) for i in range(n)]), corners)
        assert all(sum(map(abs, v[:n])) in (0, 1) and all(x in (-1, 0, 1) for x in v[:n])
                   for v in lattice(D)[0])
        sets = [[i for i in range(n) if m >> i & 1] for m in range(2 ** n)]
        mk = min(3 ** (n - len(T)) * section(K, k, T, n) for T in sets)
        md = min(3 ** (n - len(T)) * section(D, d, T, n) for T in sets)
        t = count(fiber(K, k, D, d, n))
        assert t >= count(K) + mk * (F(md, 3 ** n) - 1) >= F(mk * md, 3 ** n)
        assert t >= 3 ** (k + d - n)
        r = F(3 ** n * t, mk * md)
        slack = r if slack is None else min(slack, r)
    print(f"cross-polytope, n = {n}: {trials} pairs, smallest 3^n N / (m m') = {float(slack):.4f}")


# Planar regions, given by their vertices.

def order(points):
    pts = list(dict.fromkeys(tuple(F(x) for x in p) for p in points))
    out = []
    for p in sorted(pts):
        while len(out) > 1 and turn(out[-2], out[-1], p) <= 0:
            out.pop()
        out.append(p)
    top = []
    for p in sorted(pts, reverse=True):
        while len(top) > 1 and turn(top[-2], top[-1], p) <= 0:
            top.pop()
        top.append(p)
    return pts if len(pts) == 1 else out[:-1] + top[:-1]


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


class Records:
    """Counts faces of K over planar regions, and records meeting their interiors."""

    def __init__(self, K, k):
        self.K, self.k, self.memo = K, k, {}

    def total(self, points):
        p = order(points)
        rows = []
        if len(p) == 1:
            rows = equation([1, 0], p[0][0]) + equation([0, 1], p[0][1])
        for a, b in zip(p, p[1:] + p[:1]):
            if len(p) > 1:
                nu = [b[1] - a[1], a[0] - b[0]]
                rows.append((nu, dot(nu, a)))
        if len(p) == 2:
            u = [p[1][0] - p[0][0], p[1][1] - p[0][1]]
            rows += [(u, dot(u, p[1])), ([-x for x in u], -dot(u, p[0]))]
        return count(over(self.K, self.k, rows))

    def meet(self, points):
        p = order(points)
        key = frozenset(p)
        if key not in self.memo:
            faces = [[v] for v in p] if len(p) > 1 else []
            if len(p) > 2:
                faces += [list(e) for e in zip(p, p[1:] + p[:1])]
            self.memo[key] = self.total(p) - sum(self.meet(f) for f in faces)
        return self.memo[key]


SQ = [(1, 1), (-1, 1), (-1, -1), (1, -1)]
SIDES = [(SQ[i], SQ[(i + 1) % 4]) for i in range(4)]


def nine(R, a):
    return R.meet([a]) + sum(R.meet([a, v]) for v in SQ) + sum(R.meet([a, *s]) for s in SIDES)


def crossing(p, q, r, s):
    d1, d2 = (q[0] - p[0], q[1] - p[1]), (s[0] - r[0], s[1] - r[1])
    t = F((r[0] - p[0]) * d2[1] - (r[1] - p[1]) * d2[0], d1[0] * d2[1] - d1[1] * d2[0])
    return (p[0] + t * d1[0], p[1] + t * d1[1])


def neg(p):
    return tuple(-x for x in p)


def bound(R, a):
    """The lower bound of Lemma 7 or Lemma 8 for the nine pieces at a."""
    s, t = a
    if abs(s) == abs(t):
        ell = SQ[0] if s == t else SQ[1]
        hs = sorted({F(0)} | {abs(v[0]) for v in lattice(over(R.K, R.k, equation(
            [ell[1], -ell[0]])))[0]})
        cuts = [h for h in hs if h] + [(x + y) / 2 for x, y in zip(hs, hs[1:])]
        tests = [9 * R.total([(0, 0)])]
        return min(tests + [3 * R.total([(h * ell[0], h * ell[1]), (-h * ell[0], -h * ell[1])])
                            for h in cuts])
    # Label the corners so that a is on the side of v and w.
    far = [c for c in SQ if (c[0] * s < 0 if abs(s) > abs(t) else c[1] * t < 0)]
    v, w = neg(far[0]), neg(far[1])
    c = crossing(a, neg(w), neg(a), v)
    tot = lambda *p: R.total([q for x in p for q in (x, neg(x))])
    return (F(R.total(SQ), 2) + F(tot(a, c), 3) + F(tot(a, v) + tot(a, w), 12))


def parallelogram(trials):
    slack, off, on = None, 0, 0
    corners = [(1, 1), (1, -1)]
    for _ in range(trials):
        k = rnd.choice([3, 3, 4])
        m = rnd.choice([2, 3, 4])
        base = lambda: [F(rnd.randint(-m, m), m) for _ in range(2)]
        K = body(2, k, rnd.randint(1, 3), base, corners)
        R = Records(K, k)
        assert R.total(SQ) == count(K)
        spots = [tuple(base()) for _ in range(2)] + [rnd.choice([(0, 0), (1, 1), (F(1, 2), F(-1, 2)),
                                                                 (1, 0), (1, F(1, 3)), (F(1, 5), -1)])]
        for a in spots:
            n, b = nine(R, a), bound(R, a)
            assert n >= b
            off, on = off + (abs(a[0]) != abs(a[1])), on + (abs(a[0]) == abs(a[1]))
            slack = F(n) / b if slack is None else min(slack, F(n) / b)
        # The free sum of the square with a segment that maps to the segment [-a, a].
        a = spots[0]
        D = hull([list(c) + [0] for c in SQ] + [[*a, 1], [*neg(a), -1]])
        assert count(fiber(K, k, D, 3, 2)) == count(K) + 2 * nine(R, a)
        # The free sum with a polygon E and an arbitrary linear map g of E into the square.
        E = [p for q in rnd.sample([(2, 0), (2, 1), (1, 2), (0, 2), (-1, 2), (-2, 1)], rnd.randint(2, 4))
             for p in (q, neg(q))]
        g = [[F(rnd.randint(-2, 2), 6) for _ in range(2)] for _ in range(2)]
        D = hull([list(c) + [0, 0] for c in SQ] + [[dot(r, e) for r in g] + list(e) for e in E])
        vs, fs = lattice(hull(E))
        gain = 0
        for f in fs:
            idx = [i for i in range(len(vs)) if f >> i & 1]
            if len(idx) < len(vs):
                e = [sum(vs[i][c] for i in idx) / len(idx) for c in range(2)]
                gain += nine(R, tuple(dot(r, e) for r in g))
        assert count(fiber(K, k, D, 4, 2)) >= count(K) + gain
    print(f"parallelogram: {trials} polytopes, {off} points off the diagonals, {on} on them, "
          f"smallest ratio {float(slack):.4f}")


def free_sum(trials):
    slack = None
    for _ in range(trials):
        l = rnd.choice([1, 1, 2])
        n = 1 + l
        D = body(1, 2, 2, lambda: simplex_point(1), [[1]])
        L = [([s], 1) for s in (1, -1)] if l == 1 else hull([(1, 0), (-1, 0), (0, 1), (0, -1)])
        DL = [(list(a) + list(c), 1) for a, _ in D for c, _ in L]
        # Put the base coordinate and those of L first.
        DL = [([a[0]] + a[2:] + [a[1]], b) for a, b in DL]
        k = n + 1
        K = body(n, k, rnd.randint(1, 3), lambda: simplex_point(n), [unit(n, i) for i in range(n)])
        K0 = K + [r for i in range(1, n) for r in equation(unit(k, i))]
        left = count(fiber(K, k, DL, 2 + l, n)) - count(K)
        D0 = [([a[0]] + [0] * l + [a[1]], b) for a, b in D]
        right = count(fiber(K0, k, D0, 2 + l, n)) - count(K0)
        assert left >= 3 ** l * right
        r = F(left, 3 ** l * right)
        slack = r if slack is None else min(slack, r)
    print(f"free sums: {trials} cases, smallest ratio of the gains {float(slack):.4f}")


def iterated(trials):
    """D is a free sum or a product of two polygons with arbitrary interval projections."""
    slack = None
    for i in range(trials):
        A, B = (body(1, 2, 2, lambda: simplex_point(1), [[1]]) for _ in range(2))
        if i % 2:
            D = [([a[0], b[0], a[1], b[1]], 1) for a, _ in A for b, _ in B]
            corners, base = [unit(2, 0), unit(2, 1)], lambda: simplex_point(2)
        else:
            D = [([a[0], 0, a[1], 0], 1) for a, _ in A] + [([0, b[0], 0, b[1]], 1) for b, _ in B]
            corners, base = [(1, 1), (1, -1)], lambda: [F(rnd.randint(-3, 3), 3) for _ in range(2)]
        K = body(2, 3, rnd.randint(1, 3), base, corners)
        gain = count(fiber(K, 3, D, 4, 2)) - count(K)
        assert gain >= 27 * 8
        slack = F(gain, 216) if slack is None else min(slack, F(gain, 216))
    print(f"iterated maps: {trials} cases, smallest ratio of the gain to 3^5 - 3^3 {float(slack):.4f}")


def hexagon():
    H = hull([p for q in [(3, 0), (2, 2), (-1, 3)] for p in (q, neg(q))])
    assert count(H) == 13 and len({v[0] for v in lattice(H)[0]}) == 6
    t = count(fiber(H, 2, H, 2, 1))
    assert t == 51 and 3 * t < 169
    print(f"two hexagons over an interval: N = {t}, below 13^2/3")


interval(1500)
cross(2, 1200, [(2, 3), (3, 3), (3, 4), (4, 3)])
cross(3, 400, [(4, 4), (4, 5), (5, 4)])
parallelogram(300)
free_sum(1200)
iterated(1000)
hexagon()
