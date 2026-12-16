# Exact check of the example in two-pair-laws-of-symmetries-have-matrix-models:
# the upper bound for tau(BC) equals 9779/4225, and only one pair of couplings reaches it.
from fractions import Fraction as Q
c = [Q(-11, 61), Q(-7, 25), Q(-1)]; s = [Q(60, 61), Q(24, 25), Q(0)]      # theta, side A = 1
d = [Q(-12, 13), Q(-63, 65), Q(1)]; r = [Q(5, 13), Q(16, 65), Q(0)]       # phi, side A = 1
for x, y in list(zip(c, s)) + list(zip(d, r)):
    assert x * x + y * y == 1
ra, rb = Q(5, 13), Q(12, 13); a, b = ra ** 2, rb ** 2
p1 = [[0, a, b], [b, 0, a], [a, b, 0]]                                    # coupling on A = 1
p2 = [[0, 1], [1, 0]]                                                     # coupling on A = -1
root = [[0, ra], [rb, 0]]                                                 # square roots of p1 * p2
assert all(sum(p1[i]) == 1 == sum(p1[k][i] for k in range(3)) for i in range(3))
val = sum(c[i] * d[j] * p1[i][j] for i in range(3) for j in range(3))
val += sum(c[i] * d[j] * p2[i][j] + 2 * s[i] * r[j] * root[i][j] for i in range(2) for j in range(2))
print("value of these couplings", val, float(val)); assert val == Q(9779, 4225)
# Upper bound: if al = u_i + v_j - c_i d_j >= 0, be = u'_i + v'_j - c_i d_j >= 0, al * be >= (s_i r_j)^2,
# then every pair of couplings has value at most sum(u) + sum(v) + sum(u') + sum(v').
k = Q(64, 65)
u = [1 + c[0] - k, 1 + c[1] - k, Q(0)]; v = [-d[0], -d[1], k - 1]
al = [[u[i] + v[j] - c[i] * d[j] for j in range(3)] for i in range(3)]
assert all(x >= 0 for row in al for x in row)
assert [(i, j) for i in range(3) for j in range(3) if al[i][j] == 0] == [(0, 2), (1, 2), (2, 0), (2, 1)]
b12, b21 = a * al[0][1], b * al[1][0]
assert b12 * al[0][1] == (s[0] * r[1]) ** 2 and b21 * al[1][0] == (s[1] * r[0]) ** 2
total2 = c[0] * d[1] + b12 + c[1] * d[0] + b21                            # sum of all u', v'
rest = total2 - c[0] * d[0] - c[1] * d[1]                                 # be_11 + be_22
need = [(s[i] * r[i]) ** 2 / al[i][i] for i in range(2)]                  # lower bounds for be_11, be_22
print("be_11 + be_22 =", float(rest), "needs more than", float(sum(need))); assert rest > sum(need)
assert sum(u) + sum(v) + total2 == val
print("upper bound is the same number, and the optimal couplings are unique")
