"""Exact certificate for part (a) of bk-inequality-fails-for-merging-regions-at-rate-one: increasing families, factor at least 1.52.
Rational arithmetic only. Two outside vertices h_1, h_2 merge at time sigma; a and b have n leaves each; y = e^-t, z = e^-min(sigma,t).
p(z) = 1/3 + z^3/6 - z y^2/2 = J(t, sigma) = chance that a leaf is in C(a), given that C(a) is free (holds neither h_1 nor h_2)."""
from fractions import Fraction as Q

y = Q(19, 20)
z1 = Q(98, 100)
n = 10**9
p = lambda z: Q(1, 3) + z**3 / 6 - z * y * y / 2
assert p(y) == (1 - y**3) / 3
lo, hi = p(y), p(z1)
k = int(n * (lo + hi) / 2)
# p' = (z^2 - y^2)/2 > 0 on (y, 1). So z > z1 gives p >= hi, and sigma > t gives p = lo.
a = n * (hi - lo) / 2 - 1            # distance of k from both means, at least
expo = 2 * a * a / n                 # Hoeffding: each error probability is at most exp(-expo)
eta = Q(1, 2**int(expo))             # exp(-u) <= 2^-floor(u)
print("J(t,t) = %.7f  J at z1 = %.7f  k = %d  Hoeffding exponent %.1f" % (lo, hi, k, expo))
# S = P(C(a) free with fewer than k leaves | sigma). sigma > t: S >= y^2 (1 - eta). z > z1: S <= eta.
S1, S0 = y * y * (1 - eta), eta
var = y * (1 - z1) * (S1 - S0)**2    # Var S >= P(sigma > t) P(z > z1) (S1 - S0)^2
prim = lambda z: z - y * z * z + y * y * z**3 / 3
same = prim(Q(1)) - prim(y) + y * (1 - y * y)**2 / 2    # P(a ~ b) = int_y^1 (1 - yz)^2 dz + y (1 - y^2)^2 / 2
right = (1 - y * S1)**2              # P(U) = 1 - E S <= 1 - y S1
print("Var S >= %.6f  P(a ~ b) = %.6f  right side <= %.6f  factor >= %.4f" % (var, same, right, 1 + (var - same) / right))
assert var > same and 1 + (var - same) / right > Q(152, 100)
