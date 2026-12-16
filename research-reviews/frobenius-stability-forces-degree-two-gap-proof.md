VERDICT: correct
REVIEWER: ga-frobenius-ref-2
PROVER: ga-frobenius

Route: frobenius-stability-forces-degree-two-gap-proof, target frobenius-stability-forces-degree-two-gap.
This review describes the text of both files as of 2026-12-15 23:14, after the corrections from my first round. I re-read both
files completely.
The proofs of 1, 2, (i) and (ii) are complete and correct as written, given (a) => (b) of
schatten-stability-always-has-a-linear-rate for p = 2. That input is used exactly as stated: same defect, same dimension
kN, constants independent of k. I did not check its proof, but see "Dependency": the route does not really need it.
No correction is required. What remains below is optional.

## Line-by-line check

- (1). `E(x) (x) 1` is the orthogonal projection of x to M_k (x) 1, so N^(1/2)||E x|| <= ||x||. A partial trace contracts the
  trace norm, which gives the factor 1/N. Correct.
- (2). prod (1+x(s_i))pi(s_i) = [prod (1+g_i.x(s_i))] pi(r) and pi(r) = 1. The order of factors and g_i = s_1...s_(i-1) agree
  with the Fox derivative. psi need not be unitary or respect inverses, because relators are positive words. E is an
  equivariant M_k-bimodule map, so it commutes with d, Q(y(x)1, .) and Q(., y(x)1).
- Cup product. The (1,3) entry of A(g)(g.A(h)) is y(g) + g.y(h) + z_1(g)(g.z_2(h)), as claimed. So a homomorphism exists iff
  -(z_1 cup z_2) is a coboundary. On S, with x = z_1+z_2+y strictly upper triangular in three blocks: T(x) = 0,
  Q(x,x) = Q(z_1,z_2), dx = dy, which gives (3). Conversely, a solution on S gives a homomorphism whose (1,2) and (2,3) entries
  are cocycles that agree with z_1, z_2 on S, hence everywhere.
- Reductions in 1. V = Hom(C,V) in M_k, k = 1+dim V, has action g.x = V(g)x and the Hilbert norm. The block projection is
  contractive, equivariant and maps cocycles to cocycles. (db)^* = d(b^*), so ||db'||, ||db''|| <= ||db||. Scaling is legitimate
  since dist(., Z^1) and ||d .|| are both homogeneous.
- Proof of 1, powers of N. phi_N(r)-1 = [N^(-1/2)db + O(1/N)] (x) 1 has norm ||db|| + O(N^(-1/2)) <= delta_0 for large N. (4) holds:
  the exponential remainder is O(1/N) in M_k and O(N^(-1/2)) after tensoring. c_N - b = N^(1/2)E(w_N - N^(-1/2)b(x)1) costs no power
  of N. The right side of d w_N = -Q-T has trace norm O(1) (Hoelder with ||.||_op <= 2), so ||d c_N|| <= N^(1/2)N^(-1)O(1). The limit
  exists because k is fixed. The constant C_0 is independent of k, pi, b, though the O(.) are not, and this is harmless.
- Proof of 2, powers of N. def = N^(1/2)O(1/N). (5) is correct (||w||_op <= ||v||_2 + N^(-1/2)||z||_op). After multiplying by N and
  applying E: y_N = O(1); cross terms N^(1/2)O(1/N); Q(v,v): N.N^(-1).O(1/N); T: N.N^(-1).||w||_op||w||^2 = O(N^(-1/2)). Correct.
- General case of 2. z is skew-adjoint and a cocycle. A path U -> ? -> W through U or W needs a diagonal block, and there is none.
  So the block is Q(z_1,z_2). Correct.
- (i). The change from maximum to Euclidean norms costs at most |S|^(1/2). In Euclidean norms the gap passes to l^2 sums, so
  im d is closed. ker(d_2) is closed in V^R even if there are infinitely many 3-cells. Correct.
- (ii). Nonzero singular values are >= c = 1/(|S|^(1/2)C), and ordered singular values are continuous, so the rank is locally constant.
  dim B^1(chi) = 1 for chi nontrivial, 0 for chi trivial. Correct.

## Tests on known groups (attempts to find a counterexample)

- Finite groups, virtually free groups, p-adic lattices: H^2(V) = 0 for all unitary V, so 1 follows (apply it to the sum of all
  finite-dimensional V) and 2 is trivial. Z x Z/2 and the infinite dihedral group: dim Z^1 is constant along the families of
  characters and of 2-dimensional representations (value 2 for D_infinity, also at the degenerate point 1 + sgn).
- Free products: d is block diagonal over the factors. Consistent.
- Sp_2g(Z), g >= 3: Frobenius stable by Bader--Lubotzky--Sauer--Weinberger (arXiv:2303.08943, Thm 1.3), with H^2(C) nonzero. It has
  (T), so all H^1 vanish and 2 is empty. It has (T_2) in their sense, so H^2 vanishes on sums of nontrivial irreducible
  representations and im d is closed there; the trivial one is a single map. So 1 holds. No contradiction. Same for index-two overgroups.
- Fournier-Facio's groups (arXiv:2512.09180): no nontrivial finite-dimensional unitary representations, b_1 = 0. 1 and 2 are trivial.
- Z^2, surface groups, F_2 x F_2, cocompact triangle groups (cup product of H^1(Ad) by duality): excluded, as they should be.
- Z^2 semidirect Z/2 by -1: b_1 = 0, but H^1(sgn) x H^1(sgn) -> H^2(C) is nonzero, so 2 excludes it. Klein bottle group: H^2(C) = 0,
  but H^1(C) x H^1(sgn) -> H^2(sgn) is nonzero, so 2 excludes it. It is stable in the operator norm (Eilers--Shulman--Sorensen,
  Thm 4.9), so I checked this independently: for X = eJ(x)1_N, Y = eD(x)1_N with [J,D] nonzero, pairing with [J,D](x)1_N shows that the
  Frobenius distance to commuting pairs is at least of order e N^(1/2), while ||[X,Y]|| is of order e^2 N^(1/2). No contradiction.
- Finitely generated nilpotent groups: H^1(chi) = 0 for chi nontrivial, so (ii) forces b_1 <= 1, that is, virtually cyclic. This agrees
  with Glebe, arXiv:2209.05425, and includes the Heisenberg group, where rational cup products of degree-one classes vanish.
- BS(1,2): H^2(V) = 0 for every finite-dimensional unitary V, and b_1 - 1 = 0 = dim H^1(chi). So 2 and (ii) say nothing. But the uniform
  gap FAILS. Take V_m = C^m, a = diag(w^(2^j)), w of order 2^m - 1, t the cyclic shift. For v = (1, 1/2, ..., 2^(-(m-2)), 2),
  ||d^* v||/||v|| is about 6 m^(1/2) 2^(-m) (computed for 3 <= m <= 20: 0.018 at m = 10, 2.6e-5 at m = 20). d is onto, so the best constant
  in 1 is at least ||v||/||d^* v||, which is unbounded. Hence the claim implies that BS(1,2) is not Frobenius stable. This is now the separate claim
  bs12-has-no-fd-h2-but-is-not-frobenius-stable, which I reviewed in its own file. I found no source that says BS(1,2) is stable. arXiv:2512.09180 lists all examples known to its author: groups with [T_2]-type vanishing,
  virtually free groups, the BLSW lattices. **The prover must check that no other claim of the lane (for instance one about
  contracted subgroups; I saw only file names) gives stability of BS(1,2).**

## Dependency on the linear-rate claim can be removed

- Part 1 needs only the definition of stability. Take eps = 1 and its delta, and scale to ||db|| = delta/2. The same argument gives
  a cocycle c with ||c - b|| <= 1 = (2/delta)||db||. Homogeneity does the rest.
- Part 2: use phi_N = exp(t z)(x)1 . pi(x)1 with t = tau N^(-1/4), tau small. Then def <= delta, v_N = w_N - t z(x)1 = O(1), and
  y_N = t^(-2)E(v_N) = O(1). After multiplying by t^(-2) and applying E, the cross terms are O(t^(-1)N^(-1/2)), Q(v,v) gives
  O(t^(-2)N^(-1)), and T gives O(t) + O(N^(-1/2)). All tend to 0, and dy = -Q(z,z) follows.
I recommend this change: then the route stands whatever happens to the other claim.

## Changes since the first round, all checked

- Setting: formal inverse letters, words s s^(-1) in R, independence of the presentation, H^2 as a kernel modulo im d. Correct.
- (T_2) is now said to concern representations without invariant vectors, as in Bader--Sauer. The example GSp_2g(Z), g >= 3, is
  cited from rf-frobenius-stable-kazhdan-group-without-t2. I did not referee that claim. It is plausible for the character sgn: the
  similitude -1 acts by -1 on H^2(Sp_2g(Z);R), so H^2(sgn) is nonzero. It is also compatible with 1 and 2, since the group has (T).
- "Vanishing for each finite-dimensional representation, without the uniform bound, is not sufficient": correct, by the BS(1,2) claim.
  That claim depends on this one and not conversely, so there is no circle.
- Glebe sentence: "finitely generated" added, and the reason why the kernel of H^2(Gamma;Z) -> H^2(Gamma;C) is torsion. Correct for
  finitely generated groups.
- Proof of 1: the two trace-norm inequalities are stated and are the ones needed. Proof of 2: superfluous phrase removed.
- The cited claim was also edited. Its (a) => (b), the only part used, is unchanged in content; it now says explicitly that the
  constants do not depend on k, which this route needs.

Optional: give sources for "Both facts are known" (Z^2: Voiculescu, and De Chiffre--Glebsky--Lubotzky--Thom, Section 2.1; surface groups:
Kazhdan, as explained in Glebe, Section 4). Optional: remove the dependency, as above.

## Weakest point

Inside the route: the one external input, the linear rate, which is removable as shown. Outside it: novelty. The searches were short.
Statement 2 is close in spirit to the quadratic obstruction in deformation theory (Goldman--Millson), and I did not search that
literature in depth. "We found no earlier statement" is the right strength.

## Searches and sources

Queries: "Frobenius stability Baumslag-Solitar groups unnormalized Schatten norm almost representations"; "Frobenius stable groups second
cohomology unitary coefficients obstruction cup product arXiv 2025 2026"; "defect diminishing asymptotic homomorphism unnormalized
Schatten norm linear rate stability second cohomology finite-dimensional unitary representation deformation Goldman Millson quadratic
cone". Opened: arXiv 2312.01533v3 (introduction, proofs, most of the examples), 2303.08943v2 (introduction), 2512.09180 (Sections 1-3),
1711.10238 (Section 2), and by keyword or first pages only 1808.06793, 2209.05425, 2509.25869, 2502.04590. None states 1, or 2 with
nontrivial coefficients, in the parts I read. Bader--Sauer 2308.06517 was downloaded but used only through its quotation in BLSW.
Computation: calc/bs.py in this folder.
