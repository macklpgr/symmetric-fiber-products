"""Exact tests of the two projection theorems on small random examples."""
import random
from fractions import Fraction as F
from itertools import product
from faces import count, dot, hull, lattice

rnd = random.Random(1228)


# Hanner polytopes by their vertices and faces (sets of vertices).

def segment():
    return [(1,), (-1,)], [frozenset([0]), frozenset([1]), frozenset([0, 1])]


def times(A, B):
    (va, fa), (vb, fb) = A, B
    vs = [a + b for a in va for b in vb]
    m = len(vb)
    return vs, [frozenset(i * m + j for i in f for j in g) for f in fa for g in fb]


def plus(A, B):
    (va, fa), (vb, fb) = A, B
    a, b = len(va[0]), len(vb[0])
    vs = [v + (0,) * b for v in va] + [(0,) * a + v for v in vb]
    m = len(va)
    pa = [frozenset()] + [f for f in fa if len(f) < len(va)]
    pb = [frozenset()] + [f for f in fb if len(f) < len(vb)]
    out = [f | frozenset(j + m for j in g) for f in pa for g in pb]
    return vs, [f or frozenset(range(len(vs))) for f in out]


def measures(expr):
    """The face distributions of the averaging lemma, keyed by face."""
    if expr == "I":
        return segment(), {frozenset([0]): {0: F(1)}, frozenset([1]): {1: F(1)},
                           frozenset([0, 1]): {0: F(1, 2), 1: F(1, 2)}}
    op, left, right = expr
    (A, na), (B, nb) = measures(left), measures(right)
    m = len(B[0])
    if op == "x":
        P = times(A, B)
        return P, {frozenset(i * m + j for i in f for j in g):
                   {i * m + j: x * y for i, x in na[f].items() for j, y in nb[g].items()}
                   for f in A[1] for g in B[1]}
    P, m = plus(A, B), len(A[0])
    wa, wb = frozenset(range(len(A[0]))), frozenset(range(len(B[0])))
    d1, d2 = F(1, len(A[1])), F(1, len(B[1]))
    w = (1 - d1) * (1 + d2) / (2 * (1 - d1 * d2))
    out = {}
    for f in A[1]:
        for g in B[1]:
            x, y = (0, 0) if f == wa and g == wb else (1, 0) if g == wb else \
                (0, 1) if f == wa else (F(1, 2), F(1, 2))
            if x == y == 0:
                x, y = w, 1 - w
            key = (f if f != wa else frozenset()) | \
                (frozenset(j + m for j in g) if g != wb else frozenset())
            nu = {i: x * v for i, v in na[f].items() if x}
            nu.update({j + m: y * v for j, v in nb[g].items() if y})
            out[key or frozenset(range(len(P[0])))] = nu
    return P, out


def definite(m):
    """Exact test that a symmetric matrix is positive semidefinite."""
    m = [r[:] for r in m]
    for c in range(len(m)):
        if m[c][c] < 0:
            return False
        if m[c][c] == 0:
            if any(m[c][c:]):
                return False
            continue
        for r in range(c + 1, len(m)):
            s = m[r][c] / m[c][c]
            m[r] = [x - s * y for x, y in zip(m[r], m[c])]
    return True


def averaging():
    exprs = ["I"]
    for _ in range(3):
        new = [(op, a, b) for a in exprs for b in exprs for op in "x+"
               if str((a, b)).count("I") <= 4]
        exprs = list(dict.fromkeys(exprs + new))
    n = 0
    for e in exprs:
        (vs, fs), nu = measures(e)
        assert set(nu) == set(fs) and len(fs) == 3 ** len(vs[0])
        idx = {v: i for i, v in enumerate(vs)}
        opp = [idx[tuple(-x for x in v)] for v in vs]
        mu = [sum(d.get(i, 0) for d in nu.values()) / len(fs) for i in range(len(vs))]
        for f, d in nu.items():
            assert set(d) <= f and sum(d.values()) == 1
            assert nu[frozenset(opp[i] for i in f)] == {opp[i]: x for i, x in d.items()}
        assert all(nu[frozenset(range(len(vs)))].get(i, 0) == mu[i] for i in range(len(vs)))
        reps = [i for i in range(len(vs)) if i < opp[i]]
        rows = [[d.get(i, 0) - d.get(opp[i], 0) for i in reps] for d in nu.values()]
        gram = [[F(4, 3) * mu[i] * (i == j) - sum(r[a] * r[b] for r in rows) / len(fs)
                 for b, j in enumerate(reps)] for a, i in enumerate(reps)]
        assert definite(gram)
        n += 1
    print(f"averaging lemma: {n} Hanner constructions of dimension at most 4")


def symmetric_hull(pts):
    return hull([q for p in pts for q in (list(p), [-x for x in p])])


def polygon_fibers(trials):
    I = segment()
    bases = [I, times(I, I), plus(I, I), plus(times(I, I), I), times(plus(I, I), I),
             times(times(I, I), I)]
    slack = None
    done = 0
    while done < trials:
        vs, fs = bases[done % len(bases)]
        b = len(vs[0])
        pts = []
        for v in vs[:]:
            if v > tuple(-x for x in v):
                pts += [list(v) + [rnd.randint(-3, 3) for _ in range(2)]
                        for _ in range(rnd.choice([3, 3, 4]))]
        for _ in range(rnd.randint(0, 2)):
            w = [F(rnd.randint(0, 3)) for _ in vs]
            if sum(w):
                pts.append([sum(x * v[i] for x, v in zip(w, vs)) / sum(w) for i in range(b)]
                           + [rnd.randint(-5, 5) for _ in range(2)])
        try:
            P = symmetric_hull(pts)
        except ValueError:
            continue
        vert = lattice(P)[0]

        def planar(v):
            q = [p[b:] for p in vert if tuple(p[:b]) == v]
            return any((x[0] - q[0][0]) * (y[1] - q[0][1]) != (x[1] - q[0][1]) * (y[0] - q[0][0])
                       for x in q for y in q)
        if not all(planar(v) for v in vs):
            continue
        r = F(count(P), 9 * len(fs))
        assert r >= 1
        slack = r if slack is None else min(slack, r)
        done += 1
    print(f"polygon fibers: {trials} polytopes, smallest N / 3^(b+2) = {float(slack):.4f}")


def one_dimensional(d, trials, spread):
    """Projection to a cross-polytope with a one-dimensional kernel."""
    slack = None
    done = 0
    while done < trials:
        pts = [[int(i == j) for j in range(d)] + [rnd.randint(-spread, spread)]
               for i in range(d) for _ in range(rnd.choice([1, 1, 2]))]
        for _ in range(rnd.randint(1, 3)):
            m = rnd.choice([2, 3, 4])
            v = [0] * d
            for _ in range(rnd.randint(0, m)):
                i = rnd.randrange(d)
                v[i] += 1 if v[i] > 0 else -1 if v[i] < 0 else rnd.choice([1, -1])
            pts.append([F(x, m) for x in v] + [rnd.randint(-2 * spread, 2 * spread)])
        try:
            P = symmetric_hull(pts)
        except ValueError:
            continue
        r = F(count(P), 3 ** (d + 1))
        assert r >= 1
        slack = r if slack is None else min(slack, r)
        done += 1
    print(f"kernel of dimension one, d = {d}: {trials} polytopes, smallest N / 3^(d+1) = "
          f"{float(slack):.4f}")


averaging()
polygon_fibers(120)
one_dimensional(2, 150, 1)
one_dimensional(3, 150, 1)
one_dimensional(4, 60, 1)
