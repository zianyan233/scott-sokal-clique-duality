"""Exact t = 2 arithmetic and graph interface. Python 3, standard library."""
from fractions import Fraction as Q
from itertools import combinations, product

# b, g, a are inner e1, e2, e3; u, v, w are outer O1, O2, O3.
V = "bgauvw"
parts = ("gv", "bu", "aw")
orient = dict(gb="bg", ga="ag", ba="ba", ug="ug", ua="ua", vb="vb",
              va="va", wg="wg", wb="wb", uv="uv", uw="uw", vw="vw")
E = {frozenset(e) for e in orient.values()}
assert len(E) == 12
assert E == {frozenset(e) for e in combinations(V, 2)} - set(map(frozenset, parts))

def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))

def tr(A):
    return list(zip(*A, strict=True))

def mm(A, B):
    return [[dot(a, b) for b in tr(B)] for a in A]

def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]

def det(A):
    B = [list(r) for r in A]
    out = Q(1)
    for j in range(len(B)):
        i = next(i for i in range(j, len(B)) if B[i][j])
        if i != j:
            B[i], B[j] = B[j], B[i]
            out = -out
        pivot = B[j][j]
        out *= pivot
        for i in range(j+1, len(B)):
            coeff = B[i][j] / pivot
            B[i] = [x - coeff*y for x, y in zip(B[i], B[j], strict=True)]
    return out

# L is the reduced incidence table with the column for g removed.
L = {e: [Q(x == c)-Q(y == c) for c in "bauvw"] for e, (x, y) in orient.items()}
assert abs(det([L[e] for e in ("gb", "ga", "ug", "vb", "wg")])) == 1
S = [[sum(k*L[e][i]*L[e][j] for e, k in (("ga", 2), ("ba", 2), ("gb", -1)))
      for j in range(5)] for i in range(5)]
h = [[1, -2, 0, 0, 0]]
assert S == mm(tr(h), h)
B = eye(4)
B.insert(1, [Q(1, 2), Q(0), Q(0), Q(0)])
assert mm(S, B) == [[0]*4 for _ in range(5)]
assert B[:1] + B[2:] == eye(4)
names = "gb ug ua vb va wg wb uv uw vw".split()
monomials = "bb uu bu vv bv ww bw uv uw vw".split()

def coeff(row):
    v = dict(zip("buvw", row, strict=True))
    return [(1 if x == y else 2)*v[x]*v[y] for x, y in monomials]

M = [coeff(r) for r in mm([L[e] for e in names], B)]
assert det(M) == -16

def unmix(p):
    bb, uu, bu, vv, bv, ww, bw, uv, uw, vw = p
    t = vv + uv/2 + vw/2
    return [bb+bu/4+3*bv/4+t/2+bw/2, uu+bu+uv/2+uw/2, -bu,
            -bv-t, bv+2*t, ww+bw/2+uw/2+vw/2, -bw/2, -uv/2, -uw/2, -vw/2]

I = eye(10)
C = [unmix(p) for p in I]
assert mm(C, M) == mm(M, C) == I
print("rank L = 5; S = h^T h; kernel dimension = 4; det M = -16; both inverses exact")

# The eight faces of the convex octahedron are the eight choices of signs.
bits = list(product(range(2), repeat=3))
faces = {s: frozenset(part[b] for part, b in zip(parts, s, strict=True)) for s in bits}
assert all(sum(e <= f for f in faces.values()) == 2 for e in E)
D = {frozenset((s, t)) for s, t in combinations(bits, 2) if len(faces[s] & faces[t]) == 2}
assert D == {frozenset((s, t)) for s, t in combinations(bits, 2)
             if sum(x != y for x, y in zip(s, t, strict=True)) == 1}

def width(vertices, edges, prefix):
    order = list(prefix) + [x for x in vertices if x not in prefix]
    assert set(order) == set(vertices) and len(order) == len(vertices)
    work = set(edges)
    bound = 0
    for v in order:
        neighbors = {u for e in work if v in e for u in e if u != v}
        bound = max(bound, len(neighbors))
        work = {e for e in work if v not in e}
        work.update(map(frozenset, combinations(neighbors, 2)))
    assert not work
    return bound

assert width(bits, D, [s for s in bits if sum(s) % 2 == 0]) == 3
assert width(V, E, ()) == 4
assert all(sum(x in e for e in E) == 4 for x in V)
for e in E:
    x, y = sorted(e)
    assert width(V, E-{e}, (x, y)) == 3
    contracted = {frozenset(x if z == y else z for z in f) for f in E-{e}}
    missing, = [p for p in parts if set(p).isdisjoint(e)]
    assert len(contracted) == 9 and frozenset(missing) not in contracted
    assert width(V.replace(y, ""), contracted, missing[0]) == 3
for x in V:
    other = next(p for p in parts if x not in p)
    assert width(V.replace(x, ""), {e for e in E if x not in e}, other[0]) <= 3
print("K2,2,2: tw = 4; dual cube: width <= 3; 12 deletions, 12 contractions, 6 vertex deletions: width <= 3")
