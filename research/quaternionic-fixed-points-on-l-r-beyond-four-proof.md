---
rg: 2
id: quaternionic-fixed-points-on-l-r-beyond-four-proof
kind: route
title: "Bochner formula with the average flat complex plane of quaternionic hyperbolic space, weighted by |B|^(r-2)"
target: quaternionic-lattices-have-fixed-points-on-l-r-beyond-four
requires: []
---

For exponent 2 the formula of B.2 and B.3 is known: Pansu, Bull. Soc. Math. France 126 (1998), section 5, and before that Corlette and Mok-Siu-Yeung.

`N` is quaternionic hyperbolic space with `-4 <= K <= -1`, `d = 4n`, `Ghat = PSp(n,1)`, and `Gamma_0` is the lattice of the statement.

**B.0 Reduction.** The b(g) vanish outside a sigma-finite invariant set. Take a countable invariant family of
sections that spans H and contains all b(g) (in Part A the b(g) lie in the span of the family anyway). The inner products of its
members generate a countably generated invariant sigma-algebra; replace X by its standard model and H by the field spanned there. An invariant v in L^2(X;H) has an invariant function |v|, whose sets
{|v| > a} are invariant of finite measure. So L^2(X;H) has no invariant vector except 0.

**B.1 A harmonic primitive.** Let F be a fundamental domain of Gamma_0 in N. Equivariant maps phi from N to sections of H,
phi(gy)(gx) = g phi(y)(x), are measured by the norm of L^q(F x X;H). Delta = -div grad >= 0. The heat semigroup P_t = exp(-t Delta) of N acts on them for each fixed x.
It is a contraction for q = 1 and q = infinity. For q = 2, P_1 is given by a K-biinvariant probability density acting on the K-invariant
vectors of the unitary representation of Ghat induced from L^2(X;H). That has no invariant vector, so by (T) |P_1| < 1 on L^2,
and by interpolation |P_1| < 1 on L^q, 1 < q < infinity.
With a smooth partition of unity sum_g chi(g^(-1)y) = 1 put V_0(y) = sum_g chi(g^(-1)y) b(g). Then V_0(gy) = g V_0(y) + b(g),
and dV_0, Delta V_0 are equivariant and in L^r. Put sigma = int_0^infinity P_t Delta V_0 dt, in L^r, and V = V_0 - sigma.
So V(gy) = g V(y) + b(g), and for almost every x the map y -> V(y)(x) in H_x is smooth and harmonic. Let B = dV. It is closed and
coclosed, and B, nabla B are in L^r(F x X) by interior estimates.

**B.2 The parallel tensor.** For an orthonormal frame and the three local complex structures J put
  I_ijkl = d_il d_jk - d_ik d_jl,   S_ijkl = sum_J ( J_il J_jk - J_ik J_jl - 2 J_ij J_kl ).
The curvature tensor of N is -(I+S). Let Q = ( -9d I + (d+8) S )/24. S is globally defined and parallel, so Q is. It has the
symmetries of a curvature tensor, and Q^{ijkl} R_{ijkm} = 0 [this is what fixes the ratio of the two coefficients].
For a symmetric trace-free h write (Qh)_il = Q^{ijkl} h_jk and h = h1 + h2, h1 = (h - sum J h J)/4 the part that commutes with all J. Then
  Qh = L1 h1 + L2 h2,   L1 = 3(n+1),   L2 = n-1.
[L2 > 0 is where n >= 2 enters. For n = 1 the group is SO(4,1) and has no property (T).]
*Why this Q.* Take unit vectors e, e' with e' orthogonal to He (possible for n >= 2) and z = e - i J_1 e, z' = e' - i J_1 e' in the
complexified tangent space. Then I(z,z',conj z',conj z) = 4 and S(z,z',conj z',conj z) = (-2i)(-2i) = -4, so the complex plane of z, z' is flat
in N. Let P be the average of the real part of its tensor (z^z').(conj z'^conj z) over the holonomy group. It is orthogonal to R, and
<P,I> > 0. Lambda^2 is a sum of three inequivalent irreducible pieces, so S^2 Lambda^2 has a 3-dimensional space of invariants. It is
spanned by I, S and the parallel 4-form, and the 4-form is orthogonal to every tensor with the Bianchi identity. So P = -k Q + (4-form)
with a number k, and k > 0 since <Q,I> = -(3/4) d (d-4)(d+2) < 0. So against curvature tensors, and only these occur below, Q is -1/k
times the average flat complex plane.
The contraction Q^{ijkl}R_{ijkm} is an invariant symmetric 2-tensor, so a multiple of the metric, with trace <Q,R> = 0.
For a unit vector v:  |h1 v|^2 <= (n-1)/(4n) |h1|^2  and  |h2 v|^2 <= (3/4) |h2|^2.                                       (B1)
Proof of (B1): the supremum of |h_a v|^2/|h_a|^2 is the maximum over unit u of |pi_a(u.v)|^2, u.v = symmetrised product, trace removed. For
u = v: pi_1 = (1/4)(projection to Hv) - (1/4n) id, norm^2 (n-1)/(4n); pi_2: 1 - 1/(4n) - (n-1)/(4n) = 3/4.
For u in Im(H)v: pi_1 = 0, pi_2: 1/2. For u orthogonal to Hv: 1/8 and 3/8. These three types are orthogonal to each other.
The same bounds hold for |sum_A h_a^A v^A|^2 against sum_A |h_a^A|^2 if sum_A |v^A|^2 = 1 (Cauchy-Schwarz over A).

**B.3 Weighted Bochner formula.** Let w = |B|^{r-2} (w = 1 for r = 2), h = nabla B (values in H_x; symmetric as B is closed,
trace-free as B is coclosed). For r > 2 the map B -> |B|^{r-2} B is C^1 with derivative at most (r-1)|B|^{r-2}. So the invariant vector
field xi_i = w Q^{ijkl} <nabla_j B_k, B_l> is C^1 on leaves. |xi| is at most C |B|^{r-1}|h|, and its divergence is at most
C |B|^{r-2}(|h|^2 + |B|^2), because the second derivatives of B enter only through a curvature term, see below. Both are integrable on
F x X by Hoelder, since B and h are in L^r. [A regularised weight (e^2+|B|^2)^{(r-2)/2} would NOT do: X has infinite measure and B
need not be in L^2.] With a cut-off chi, sum_g chi(g^(-1)y) = 1, one sees that the integral of the divergence is 0. The term with nabla_i nabla_j B_k is, by antisymmetry in i,j, a curvature term, and
it vanishes by Q^{ijkl}R_{ijkm} = 0. With s = r-2 and v = B/|B| (where B is not 0; elsewhere w = 0 or s = 0) this leaves
  int w [ L1|h1|^2 + L2|h2|^2 + s < x + y , L1 x + L2 y > ] = 0,   x = h1 v, y = h2 v.                                    (B2)
By (B1) the bracket is at least L1(4n/(n-1) + s)|x|^2 + L2(4/3 + s)|y|^2 - s(L1+L2)|x||y|, and it is >= delta |h|^2 with a delta > 0 if
  12(n^2-1)(4n/(n-1) + s)(4/3 + s) > s^2 (4n+2)^2    for 0 <= s <= r-2.
s^2/((a+s)(b+s)) increases with s, so s = 2.4 is enough: the left side is > 286 n^2 + 179 n - 108, the right side is
< 93 n^2 + 93 n + 24. True for n >= 2. So h = 0 where B is not 0. There |B| is locally constant on the leaf, and |B| is continuous. So on
almost every leaf B vanishes nowhere or everywhere, and in both cases it is parallel. The holonomy group
Sp(n)Sp(1) fixes no vector except 0, so B = 0 and V(y) = v does not depend on y. Here v is in L^r(X;H):
V_0(y) is a finite sum of the b(g) with bounded coefficients, and sigma(y) is in L^r(X;H) for almost every y. And b(g) = v - gv. []

*Checks.* (i) The constants in B.2 and (B1) were recomputed with exact fractions for n = 2, 3: check_q.py, all correct.
(ii) A barrier: L^p-cohomology of N in degree 1 is non-zero for p > 4n+2 (Pansu), so any such computation must fail there. For
r-harmonic functions the same algebra has, in the block u orthogonal to Hv, the condition
12(n^2-1)(6+r)(2/3+r) > (r-2)^2(4n+2)^2, and at r = 4n+2 right minus left is 64 (n^2-2n-2)^2 >= 0. So it does fail there, by a square.
(iii) r = 2 is the vanishing of H^1 for unitary representations, that is, property (T).
(iv) The range against the barrier 4n+2, by hand. The sufficient condition in B.3 holds up to r = 8.21 (n = 2; barrier 10), exactly 10
(n = 3; barrier 14), 11.29 (n = 4; barrier 18). For n >= 5: 4n/(n-1) <= 5 and 12(n^2-1)/(4n+2)^2 < 3/4, and (3/4)(5+s)(4/3+s) = s^2
at s = 20, so r < 22 <= 4n+2. So the method never claims anything at or beyond the barrier. Only r = 4.4 is used.
(v) Infinite measure is the whole point. For FINITE ergodic measure preserving X the vanishing holds for all exponents and all discrete
groups with property (T) (Lavy-Olivier; extended in arXiv:2007.15168, Theorem 1 and Corollary 2, for scalar L^p, which names Sp(n,1)).
For infinite X it fails for exponents above 4n+2 already for X = the group itself.
