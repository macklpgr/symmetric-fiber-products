"""The example over a hexagon: N(K x_B D) = 2507 < 2511 = 837 * 27 / 9."""
import random
from fractions import Fraction as F
from faces import count, equation, over, pull

# A centrally symmetric 24-gon n_j.u <= 1 with rational unit normals.
half = []
for t in map(F, [0, F(2, 15), F(4, 15), F(2, 5), F(4, 7), F(3, 4), 1, F(4, 3), F(7, 4), F(5, 2),
                 F(15, 4), F(15, 2)]):
    half.append(((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)))
N = half + [(-a, -b) for a, b in half]
assert all(type(x) is F and a * a + b * b == 1 for a, b in N for x in (a, b))
assert all(N[j][0] * N[(j + 1) % 24][1] > N[j][1] * N[(j + 1) % 24][0] for j in range(24))

# Coordinates (y1, y2, u1, u2) with y3 = -y1 - y2.
Y = [(1, 0), (0, 1), (-1, -1)]
B = [([s * c for c in y], 1) for y in Y for s in (1, -1)]
eps = F(1, 1000)


def build(ends):
    """ends[r] lists the chosen end points of the two sides at the r-th vertex pair."""
    K = [(list(a) + [0, 0], b) for a, b in B]
    K += [([0, 0, *N[j]], 1) for j in range(1, 24, 2)]
    verts = [(0, 1), (1, 2), (2, 0)]
    for r, (i, j) in enumerate(verts):
        for q in range(2):
            m = 2 * (2 * r + q)
            for s, side in ((1, m), (-1, m + 12)):
                p, o = (i, j) if s == 1 else (j, i)
                # Slacks 1 - y_p and 1 + y_o at the vertex with y_p = 1, y_o = -1.
                K.append(([eps * c for c in Y[p]] + list(N[side]), 1 + eps))
                K.append(([-eps * c for c in Y[o]] + list(N[side]), 1 + eps))
                for e in ends[r][q]:
                    w = N[(side + e) % 24]
                    K.append(([0, 0, N[side][0] + w[0], N[side][1] + w[1]], 2))
    return K


K = build([[(1, -1), (1, -1)], [(1, -1), (1, -1)], [(1, -1), (1,)]])
assert count(over(K, 4, equation([1, 0]) + equation([0, 1]))) == 93
print("N(K) =", count(K), " central section 93, weighted 9 * 93 = 837")

# x in the cube, y = ((x1 - x2)/2, (x2 - x3)/2, (x3 - x1)/2).
h = F(1, 2)
M = [[h, -h, 0, 0, 0], [0, h, -h, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
cube = [([s * int(i == j) for j in range(5)], 1) for i in range(3) for s in (1, -1)]
total = count(cube + pull(K, M))
assert total == 2507 and 9 * total < 837 * 27
print("N(K x_B D) =", total, "< 2511")

# The bound 837 for every test. Exhaustive over the counts of the paper, then random.
A, Ae, Av, J = 57, 41, 35, 36
assert (3 * A + 6 * Av + 13 * J, A + 6 * (Ae + Av) + 15 * J,
        3 * A + 2 * Ae + 4 * Av + 37 * J // 3) == (849, 1053, 837)
rnd = random.Random(7)
low = {}
for _ in range(60):
    p, q = ([F(rnd.randint(-6, 6), 6) for _ in range(2)] for _ in range(2))
    if any(p):
        seg = equation([p[1], -p[0]]) + [([s * x for x in p], p[0] ** 2 + p[1] ** 2) for s in (1, -1)]
        low.setdefault("segments", []).append(3 * count(over(K, 4, seg)))
    if p[0] * q[1] != p[1] * q[0]:
        d = p[0] * q[1] - p[1] * q[0]
        a, b = [q[1] / d, -q[0] / d], [-p[1] / d, p[0] / d]
        par = [([s * x + t * y for x, y in zip(a, b)], 1) for s in (1, -1) for t in (1, -1)]
        low.setdefault("parallelograms", []).append(count(over(K, 4, par)))
for name, values in low.items():
    assert min(values) >= 837
    print(f"{len(values)} random {name}: smallest weighted count {min(values)}")
