# Kirby 5.26 for Lean: no general position, no regular neighbourhoods, no duality, no van Kampen

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

nil-lead, 16 December 2026, 13:12. By hand; read by nobody else yet. It is the double of `self-dominations-give-degree-one-self-maps-proof`
(on main), with an explicit formula in place of the embedding lemma (Hirsch) and an explicit neighbourhood. Any dimension of X is allowed.

**Input (the only homotopy theory).** A finite simplicial complex K on a finite set I, X = |K| connected, continuous r, s : X -> X with r s ~ 1 and
r not injective on pi_1.

**1. The neighbourhood W in R^I.** tau(x) = max over non-faces s (nonempty subsets of I) of min_{i in s} x_i. So {i : x_i > c} is a face or empty iff tau(x) <= c.
W = {F <= 0}, F(x) = max( tau(x) - 1/3, 2/3 - max x, max_i (x_i - 2), max_i (-1 - x_i) ).
- W is compact, and {i : x_i > 1/3} is a face of K for x in W.
- At a point with F = 0 let v be +1 where x_i = 1/3 or 2, -1 where x_i = 2/3 or -1, else 0. Near the point F is strictly increasing along v.
- X -> W, p -> p / max p. W -> X, x -> ((x_i - 1/3)^+) / sum. Both composites are homotopic to 1 by straight lines (supports only shrink).
- Retraction of a neighbourhood {tau <= 1/3 + d, other three terms likewise} onto W: first x_i -> max(min(x_i, 1/3), x_i - (tau(x) - 1/3)^+), which is
  the identity where tau <= 1/3; the other three terms by similar clamping.
So r, s give maps of W with r s ~ 1; push s into int W.

**2. The shear.** Let n = |I|, D = [-1,1]^n, U = W x D in R^(2n), W inside (-R,R)^n. For small e > 0

    j(w, t) = ( s(w) + e t , w / R )

maps U into int U (e < distance from s(W) to the complement of W). It is injective: the second entry gives w, then the first gives t.
It is open on int W x int D: the image is {(u,v) : R v in int W, |u - s(R v)| < e}. So no immersion theory and no general position.
And j is homotopic to (w,t) -> (s(w), 0).

**3. The way back.** g_0(u,v) = (r(u), 0). Then g_0 j ~ 1 (first e t -> 0, then r s ~ 1, then straighten in D). Extend s and this homotopy to a
neighbourhood U+ of U with the retraction of 1, so that j+ : U+ -> U is still injective. With a function chi on U, 1 on j(U) and 0 off j+(U+), put
g(y) = H_{chi(y)}(y) near j(U), and g_0 elsewhere. So g j = 1 exactly, and g ~ r.

**4. The closed manifold.** M = {(u, z) in R^(2n) x R : |z| = -F_U(u)}, F_U(w,t) = max(F(w), |t| - 1). This is the double of U. It is compact, and
near each point it is a graph: in direction z if z != 0, in direction v if z = 0. One general lemma: a compact subset of R^(m+1) that is
locally {Phi = 0} with Phi continuous and strictly increasing along a fixed direction is a closed topological m-manifold. Here m = 2n.

**5. The map.** f = j^-1 with values in the upper half on the upper copy of j(U), and g with values in the lower half elsewhere.
- *Not injective on pi_1.* Lower half i : U -> M, folding k : M -> U, k i = 1, f i = i g. If c != 1 and g_*(c) = 1, then i_*(c) != 1 and f_* i_*(c) = 1.
- *Degree.* A point y inside the upper half has the one preimage j(y), and f is a homeomorphism near it. So f_* on H_m(M) = Z is an isomorphism as soon as
  H_m(M) -> H_m(M, M - y) is one for all y inside the upper half. Then f f has degree 1 and is still not injective on pi_1. No signs.

**6. H_m(M).** H_m(M) = H_m(M, M - A) for A = {F_U <= -d} in the upper half, because M - A shrinks to the lower half, which is X up to homotopy, and
H_m(X) = H_(m-1)(X) = 0 (dim X < m - 1). By excision it is H_m(R^m, R^m - A), and that is Z, restricting isomorphically to every point of A:
Hatcher 3.27 for a finite union of convex compact sets (A is one), by Mayer-Vietoris.
(nil-2: the induction must run over ALL finite families, connected or not, with two statements at once; see `incoming/hopf-spare/GroupApproximation/HopfDegreeOne/DegreeStatements.lean`, 3d. No relative groups needed.) nil-2 found Mayer-Vietoris and H_n(S^n) on main.

**7. The input.** G = G x H finitely presented, H perfect with H_2(H) = 0; X = presentation complex with k spheres. Schanuel, then correct on 2-cells.
This is now the only part with real homotopy theory: pi_2 of a 2-complex as the kernel of the free crossed module, and maps and homotopies built from words.

**Additions, 13:13.**
- *One field does all the pushing.* Let phi : R -> [-1,1] be continuous, +1 near 1/3 and near 2, -1 near 2/3 and near -1. For |F(x)| <= d and small |a| the function
  a -> F(x + a phi(x)) (phi in each coordinate) is strictly increasing with slope 1. So: the graph charts of 4, the retraction of a neighbourhood onto W in 1
  (go back along phi until F = 0), and the shrinking of M - A onto the lower half in 6 all come from this one lemma. In D use +1 near 1, -1 near -1.
- *H_m(X) = H_(m-1)(X) = 0 without cellular homology.* W is a finite union of N boxes. By Mayer-Vietoris (with slightly larger open boxes) its homology is 0 from
  degree N on. Take D = [-1,1]^(n') with n' as large as we like, and j(w, t_1, t_2) = (s(w) + e t_1, w/R, t_2/2). Then m - 1 = n + n' - 1 >= N.
- *One dimension is enough* for a "no" to Hopf's question. n' is free, so this gives all large dimensions anyway.
