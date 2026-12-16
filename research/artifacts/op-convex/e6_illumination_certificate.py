"""Exact check (integers only) of the E6 step of op-hadwiger-reflection-groups-proof.

Root system E6 in simple-root coordinates: a root r = (r_0..r_5) means sum r_k a_k, with Cartan matrix C.
A vector n of R^6 is stored by the numbers (a_0.n, ..., a_5.n); a vector y is stored by its simple-root
coefficients, so y.n = sum y_k n_k.  Omega is the orbit of the six fundamental coweights under the Weyl group.
For x in Omega put C_x = {n : r.n >= 0 for every root r with r.x > 0}.  C_x is a union of closed Weyl chambers,
so it is generated as a cone by the elements of Omega it contains.
CHECK: for every x in Omega some y in Y has y.n > 0 for all n in Omega lying in C_x.
Run: python3 e6_illumination_certificate.py   (about one second)
"""
C = [[2,0,-1,0,0,0],[0,2,0,-1,0,0],[-1,0,2,-1,0,0],[0,-1,-1,2,-1,0],[0,0,0,-1,2,-1],[0,0,0,0,-1,2]]
Y = [
  (17,18,19,54,50,28),(14,12,7,-24,-40,-26),(-28,-6,-8,-18,-4,7),
  (8,-18,-2,-15,-1,-11),(-7,15,-8,9,2,-11),(22,6,38,36,13,11),
  (5,-6,-20,-24,-19,22),(40,54,68,78,70,29),(-28,-24,-41,-33,-40,-14),
  (-37,-42,-77,-102,-55,-41),(-4,3,16,21,11,-8),(26,15,7,27,11,-2),
  (17,12,43,21,23,13),(4,45,29,60,43,44),(-14,-45,-31,-42,-23,-7),
  (-22,-36,-32,-84,-79,-29),(-4,3,-20,-15,32,22),(35,42,58,63,41,-5),
  (-4,6,10,30,29,22),(-1,-15,-11,-24,-37,-17),(-4,-21,-5,6,5,-8),
  (22,3,-4,-6,10,8),(-23,27,-19,3,-17,-4),(34,24,53,63,31,23),
  (-1,18,-29,6,11,13),(29,3,34,27,20,43),(-29,-18,-13,-24,-8,-10),
  (19,30,26,54,40,8),(29,3,34,27,-16,-23),(22,33,53,48,19,5),
  (-5,-24,-28,-18,-2,8),(16,39,41,63,52,32),(5,36,43,51,47,25),
  (-7,-21,-23,-18,-40,7),(13,9,53,45,25,35),(28,12,20,36,25,23),
  (26,12,43,42,32,-2),(7,9,11,21,43,20),(5,12,31,33,35,22),
  (28,24,38,78,37,29),(38,69,85,135,83,40),(34,18,32,6,-5,-1),
  (4,21,5,12,19,23),(-38,6,-28,-9,-8,-16),(26,69,43,93,62,22),
  (5,-33,-29,-39,-37,-17),(14,18,-8,-6,23,-5),(-22,-15,-5,-33,-31,-14),
  (13,-3,8,6,16,-13),(-14,-30,-58,-75,-71,-46),(28,24,44,27,-2,14),
  (-1,-36,-38,-57,-43,4),(13,-15,-37,-48,-41,-10),(-28,-30,-32,-48,-25,-8)
]
def need(ok, what):          # not `assert`, so that python -O cannot skip a check
    if not ok: raise SystemExit('FAILED: ' + str(what))

R = range(6)
unit = [tuple(int(i == j) for j in R) for i in R]

def closure(start, step):
    seen, todo = set(start), list(start)
    while todo:
        v = todo.pop()
        for i in R:
            w = step(v, i)
            if w not in seen: seen.add(w); todo.append(w)
    return sorted(seen)

def s_root(r, i):      # reflection s_i on a root: subtract (r.a_i) a_i
    p = sum(r[k] * C[k][i] for k in R)
    return tuple(r[k] - (p if k == i else 0) for k in R)

def s_vec(n, i):       # reflection s_i on n: a_k.(s_i n) = a_k.n - (a_i.n)(a_i.a_k)
    return tuple(n[k] - n[i] * C[i][k] for k in R)

roots = closure(unit, s_root)
orbits = [closure([u], s_vec) for u in unit]
Omega = [n for o in orbits for n in o]
need(len(roots) == 72 and [len(o) for o in orbits] == [27, 72, 216, 720, 216, 27], 'orbit sizes')
need(len(set(Y)) == len(Y) == 54, 'number of directions')
dot = lambda a, b: sum(p * q for p, q in zip(a, b))
sgn = [[dot(r, n) for r in roots] for n in Omega]
pos = [sum(1 << k for k, v in enumerate(s) if v > 0) for s in sgn]
neg = [sum(1 << k for k, v in enumerate(s) if v < 0) for s in sgn]
good = [sum(1 << k for k, n in enumerate(Omega) if dot(y, n) > 0) for y in Y]
served = 0
for x in range(len(Omega)):
    inside = sum(1 << k for k in range(len(Omega)) if pos[x] & neg[k] == 0)   # the n of Omega lying in C_x
    need(inside >> x & 1, Omega[x])
    need(any(inside & ~g == 0 for g in good), Omega[x])
    served += 1
print("OK:", served, "coweights served by", len(Y), "directions")
