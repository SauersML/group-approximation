# Draft of a proof: fixed points on L^p for Sp(n,1) and F_4(-20) up to explicit exponents

*17 December 2026. Written by an AI agent. It belongs to the open claim `sp-n-1-and-f4-have-fixed-points-on-explicit-l-p`; who has read it is said there. A Bochner formula with the parallel tensor that sees no curvature, and the passage from L^p to measure preserving actions on L^q by Marrakchi and de la Salle.*

"Part B", B.0 to B.3, (B1) and (B2) are the sections and formulas in the draft of the proof of `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four`, `research/artifacts/drafts-1217/quaternionic-lattices-have-fixed-points-on-l-r-beyond-four-draft.md`.

## Step 1. Fixed points for measure preserving actions, also with invariant sets of finite measure
Let N be the symmetric space of G, normalised to -4 <= K <= -1, and Ghat = G/centre (PSp(n,1), or F_4(-20), whose centre is trivial). Gamma_0 is a torsion-free cocompact lattice in Ghat, acting on a sigma-finite standard measure space (Y,nu)
and preserving nu. H is an equivariant measurable field of Hilbert spaces over Y (for the Theorem: H = C, trivial).
**Proposition.** For 2 <= r < r* every 1-cocycle b of Gamma_0 in L^r(Y;H) is b(g) = gv - v.
*Proof.* This is Part B of `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four` with three changes: (a) the full range of r, (b) invariant sets of finite measure, (c) F_4(-20). Part B is stated for Sp(n,1) and r <= 4.4, because `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four` needs no more.

(a) *All r < r*(n).* B.3 needs only the strict inequality 12(n^2-1)(4n/(n-1) + s)(4/3 + s) > s^2 (4n+2)^2 for s = r-2. Right side minus left side is 4 times
  (n+2)^2 s^2 - 4(4n-1)(n+1) s - 16 n(n+1),
because (4n+2)^2 - 12(n^2-1) = 4(n+2)^2. This polynomial has one positive root. A quarter of its discriminant is 4(4n-1)^2(n+1)^2 + 16n(n+1)(n+2)^2 = 4(n+1)(2n+1)^2(5n+1). So the root is
r*(n) - 2, and the inequality holds for 0 <= s < r*(n) - 2. [For the last line of the table: at s = 8 + 4 sqrt 5, where s^2 = 16s + 16, the polynomial is n(4s^2 - 12s - 16) + 4s^2 + 4s > 0.]

(b) *Invariant sets of finite measure.* Part B excludes them, only to have no invariant vectors in L^2 (B.0, B.1). Theorem 4.3 below doesn't exclude them, so they have to be dealt with.
Let T be the average of the translations by a finite symmetric generating set of Gamma_0 and the identity. By property (T), T^k converges in norm on L^2(Y;H), exponentially fast, to the
orthogonal projection E onto the invariant vectors. T is a contraction on L^infinity, hence so is E on the intersection of L^2 and L^infinity (take a limit almost everywhere). By interpolation T^k -> E in norm
on L^r, 2 <= r < infinity, where E is again the projection onto the invariant vectors along a Gamma_0-invariant complement, |E| <= 1. The cocycle Eb has values in invariant vectors,
so it is a homomorphism from Gamma_0 to a vector space, hence 0, as Gamma_0 has finite abelianisation. So b = (1-E)b.
In B.1 let P_t act on equivariant maps N -> (1-E)L^r(Y;H). E commutes with P_t, because E acts in Y and P_t in N. P_t(1-E) has norm at most 2 on L^infinity. On L^2 it decays exponentially, because the unitary
representation of Ghat induced from (1-E)L^2(Y;H) has no invariant vector. So it decays exponentially on L^r. As b, and so dV_0 and Delta V_0, have values in (1-E)L^r, the integral that defines sigma
converges. The rest of B.1, B.2 and B.3 uses nothing about invariant vectors.

(c) *F_4(-20).* d = 16, and the holonomy group is Spin(9). Let S_1,...,S_9 be the symmetric anticommuting involutions of R^16 that define it. For a unit vector v the projection to the octonionic line of v is
P_v = (1 + sum_i <S_i v,v> S_i)/2. The curvature tensor is -(I + S), where S is the tensor with the symmetries of a curvature tensor and S(u,v,v,u) = 3(|P_v u|^2 - <u,v>^2). [So K = -4 on planes in an
octonionic line and -1 on planes orthogonal to it.] Put Q = (-7 I + S)/4.
 - *Q sees no curvature.* Lambda^2 R^16 = so(9) + (an irreducible space of dimension 84). The curvature operator lives on the holonomy algebra so(9), so S = -1 on the second space. The trace of S on Lambda^2 is half
   the sum of S_ijji, (1/2) 16 * 3 * 7 = 168, so S = (168 + 84)/36 = 7 on so(9). Hence Q = 0 on so(9), the product of the operators Q and R is 0, and Q^{ijkl}R_{ijkm} = 0.
 - *Eigenvalues.* On symmetric matrices S acts by h -> 3(P(h) - h) with P(vv^T) = P_v, that is, P(h) = (tr h + sum_i tr(S_i h) S_i)/2. So P = 8 on the span of the S_i (h1) and P = 0 on the other trace-free
   matrices (h2). I acts by -1 on both. So L1 = (7 + 21)/4 = 7 and L2 = (7 - 3)/4 = 1.
 - *(B1).* For unit vectors u, v let u.v be the symmetrised product without trace. The pairs (|pi_1(u.v)|^2, |pi_2(u.v)|^2) are (1/16, 7/8) for u = v, (0, 1/2) for u orthogonal to v in its octonionic line, (1/16, 7/16) for u orthogonal
   to that line. [pi_1 = P/8 without trace. For the last two: |pi_1(u.v)|^2 = (1/16) sum_i <S_i u,v>^2, and those S_i v that are orthogonal to v form an orthonormal basis of the complement of the line, if S_9 is chosen with S_9 v = v.]
   So |h1 v|^2 <= |h1|^2/16 and |h2 v|^2 <= (7/8)|h2|^2.
 - *The condition of B.3* becomes 4*7*(16 + s)(8/7 + s) > 64 s^2, that is, 9s^2 - 120 s - 128 < 0, or s < (20 + 4 sqrt 33)/3 = r*(F) - 2.
 - Spin(9) fixes no vector of R^16 except 0, F_4(-20) has property (T), and B.1 holds for every such N.
 - *Test for Sp(n,1), from a reader.* u = exp(-(4n+2)t): both sides are 12(n^2-1)(2n+1)(r-1)|u'|^r, with h1 v = -(n-1)v, h2 v = -3(n+1)v, |h1|^2 = 4n(n-1), |h2|^2 = 12(n+1)^2.
 - *Test.* u = exp(-22t) in horospherical coordinates is harmonic. Both sides of the pointwise identity behind (B2) are 616(r-1)|u'|^r: on the left from div, on the right from h1 v = -v, h2 v = -21 v,
   |h1|^2 = 16, |h2|^2 = 504 (in units of |u'|).
The fixed vector v = V(y) is in L^r: V_0(y) is a finite sum of the b(g), and sigma(y) is in L^r(Y;H) for almost every y. []

## Step 2. From all isometric actions to measure preserving ones (Marrakchi-de la Salle, Theorem 4.3)
Let G be a topological group, 0 < p < q < infinity, and let G act continuously by affine isometries on an L^p space, c(g) = g.0. Then there are
a continuous measure preserving action of G on a space (Y,nu) and a cocycle b of G in L^q(Y,nu) for its linear action, with |b(g)|_q^q = |c(g)|_p^p for all g.
I have read the proof (Proposition 4.1, Lemma 4.2, Theorem 4.3); in short: by Banach-Lamperti one may assume that the linear part is
(dg mu/d mu)^{1/p} times a nonsingular change of variables of a space (Z,mu). On its Maharam extension Z x R_+ the functions
lambda^{-1/p} c(g) form a cocycle with values in C, and Y is the skew product Z x R_+ x C. With a radial Lipschitz function phi of compact support on C, b(g) is
the difference of h(z,lambda,w) = phi(w) and its translate, and the integral of |phi(w + lambda^{-1/p}a) - phi(w)|^q over lambda and w is a finite constant times |a|^p.
It is finite exactly because q > p. For q = p the question is open there (Question 4.5), and we don't use it. Y is standard and sigma-finite, being the product of Z, R_+ and C.

## Step 3. The Theorem
For p <= 2 it is property (T) (Bader-Furman-Gelander-Monod). Let 2 < p < r* and suppose that G acts on L^p without a fixed point. Then the orbit of 0 is unbounded (for 1 <= p < infinity a bounded orbit gives a
fixed point; quoted there from Bader-Furman-Gelander-Monod). Let Gamma_0 be a torsion-free cocompact lattice in G (Borel, Selberg). It meets the finite centre trivially, so it is one in Ghat as well. G = C Gamma_0 with C compact, so
the orbit of 0 under Gamma_0 is unbounded too. Choose q with p < q < r*. Step 2, for the group Gamma_0, gives a cocycle b in L^q(Y,nu), Y measure preserving, with |b(g)|_q unbounded. By Step 1 b(g) = gv - v,
so |b(g)|_q <= 2|v|_q. Contradiction. For any lattice Gamma in G: p_Gamma = p_G by their Theorem 8.6. []
