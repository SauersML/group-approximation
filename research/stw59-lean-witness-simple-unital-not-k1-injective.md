---
rg: 2
id: stw59-lean-witness-simple-unital-not-k1-injective
kind: claim
title: A Lean-verified nontrivial simple unital C*-algebra that is not K1-injective (STW LIX)
distinct_from:
  stw59-simple-ah-non-k1-injective: that claim additionally asserts K1(A)=0 and v^2 in U0(A) (component order exactly two); the Lean development proves neither -- HasK1InjWitness only asks that v is not in U0(A) and diag(v,1) is in U0(M2(A)), and K1(A) is never computed. It also does not assert nuclearity or stable finiteness of A. This claim is the weaker, machine-checked statement; the two are independent routes to the same refutation of STW Problem LIX.
artifacts:
  - notes/lix-lane-reports/lix-lemma-two-lean-closure-2026-09-07.md
  - research/artifacts/stw59-simple-ah-k1-counterexample-manuscript-2026-09-05.md
---

There is a nontrivial, unital, separable, simple C\*-algebra `A` (Lean:
`GroupApproximation.LIX.LIXLimit`, the inductive limit of the STW LIX tower)
and a unitary `v` of `A` such that `v` is not null-homotopic in `U(A)` but
`diag(v,1)` is null-homotopic in `U(M2(A))`; hence `A` is not `K1`-injective.
This exact conjunction -- separable, nontrivial, unital, simple, not
`K1`-injective -- is the type of the named, hypothesis-free theorem
`GroupApproximation.NinetyNineProblems.exists_separable_simple_unital_not_k1Inj`
(carrier for the "separable" clause; see below), so nothing here rests on an
unnamed composite. This refutes STW Problem LIX
(`stw99-problem-lix-simple-k1-injective`), the same conclusion as
`stw59-simple-ah-non-k1-injective`, by an independent route: proved in
Lean 4 / Mathlib, mechanically checked, rather than reviewed on paper.

`stw59-twisted-section-parity-counterexample-proof` establishes the sibling
claim over the **integers**: an odd mapping-torus Chern number against an even
one, via Kunneth and Newton's identity on the projective factors. The Lean
route instead works over **F2**: the same finite twisted tower, but the
topological obstruction is a mod-2 top Stiefel-Whitney/Chern class computed
from a Thom class and a local-homeomorphism degree argument at one transverse
zero, using a vendored singular-cohomology development
(`GroupApproximation/ThirdParty/HamSandwich/SphereOddDegree/AlgebraicTopology`)
rather than any integral or K-theoretic machinery. The two routes are
mathematically independent verifications of the same finite bundle
obstruction, not restatements of each other; see the route node for the exact
chain of declarations.

Simplicity and separability of `A` are proved unconditionally
(`LIX.lixLimit_isSimpleCStar`, `LIX.lixLimit_separableSpace`, both
`#audit_closed_axioms`-clean). The witness unitary's existence is proved from
one topological input, `LIX.LemmaTwoHolds` -- at every stage of the tower, a
rank-`(2+m)` and a rank-`(3+m)`-minus-one bundle over `S^5 x (a product of
complex projective spaces)` are not Murray-von Neumann equivalent as
continuous fields -- and that input is now itself a theorem with no remaining
hypothesis, `GroupApproximation.CharClass.lemmaTwoHolds`. Assembled with the
rest of the C\*-side chain this closes
`GroupApproximation.NinetyNineProblems.not_problemLIX : ¬ ProblemLIX` and the
sharper `exists_separable_simple_unital_not_k1Inj`
(`Manuscript/NinetyNineProblems/ProblemLIX.lean`), both unconditional and both
carrying `#audit_closed_axioms`, landed at commit `aa9ba0148` -- confirmed an
ancestor of `origin/main` as of fetch `77e050e10`. See the route node for the
exact chain and for a correction: an earlier internal declaration,
`GroupApproximation.CharClass.not_problemLIX`, was removed at that same
commit to fix an import cycle and no longer exists.

**What is not claimed here.** `K1(A)` is not computed (not zero, not any
other group); the order of `v` in `U(A)/U0(A)` is not computed (not shown to
be exactly two); nuclearity and stable finiteness of `A` are not asserted.
None of these is part of the answer to Problem LIX -- see the route document's
scope note -- and none is proved by the cited declarations.

## Attempts

**A shorter proof for Lean, 2026-12-16 (agent pal-big): not found.** The existing Lean proof is about 106,000 lines long, most of them for mod-2 cohomology. The notes below were made on paper and nobody else has checked them.

*Without simplicity there is an easy example.* Let `D` be the Toeplitz algebra of the sphere `S^3`, an extension of `C(S^3)` by the compact operators `K`, and let `q in K` be a projection of rank one. In `C(T, D)` let `y(z) = 1 - q + z^(-1) q`.

- `y` becomes trivial in larger matrices. Some unitary over `C(S^3)` with values in `U(2)` has index 1, so `[q] = 0` in `K_0(D)`, and `[y] = 0` in `K_1(C(T,D))` by Bott periodicity.
- `y` is not in the identity component. Suppose that it is. Modulo `K` the path gives a map from `[0,1] x T` to the unitaries of `C(S^3)`, equal to 1 at both ends. As `S^3` is simply connected, this map is the exponential of a real function, which can be lifted to `D` and removed. What is left is a homotopy of loops in the unitaries of `K + C1` from `y` to 1, but the determinant of `y` has winding number -1.

*Why this does not become simple in the usual way.* In the usual construction one adds point evaluations, so that every nonzero element generates the whole algebra in the end. Finite-dimensional representations of `D` vanish on `K`, so the elements of `K` never do. If `D` is a unital subalgebra of a simple algebra `A`, then `M_2(A)` contains an isometry that is not unitary, so `A` cannot be stably finite.

*Why parity is hard to avoid.* For the unitary group of the endomorphism algebra of a vector bundle over a finite complex, the kernel of the map from its components to `K^1` is a torsion group, because rationally the components are determined by the Chern classes of mapping tori. So for limits of such algebras a divisibility argument is needed.

*An open route: indices in place of cohomology.* Let `g` be a unitary automorphism of `V = 1^3 + H` over `S^5 x Y` with `g e = s`, where `Y` is the product of the projective spaces and `H`, `e`, `s` are as in the existing proof. Compress the exterior powers of `g` to the Hardy space of `S^5` tensored with homogeneous polynomials of a large degree `k` on each projective space, and let `i_k` be the Fredholm index. Exterior multiplication by `e` is exact, and `g` carries it to exterior multiplication by `s`, whose Koszul complex has the constants as its only cohomology in the `S^5` direction. Comparing Euler characteristics, and taking a finite difference of order `d_i` of the dimensions of the polynomial spaces in the direction of each projective space, gives

`sum_j (-1)^j i_k(Lambda^j g) = 1` up to sign, for all large `k`.

What is missing is a proof, without cohomology or Bott periodicity for `S^5 x Y`, that this sum is even. If `Y` is a point, the sum is `-2 i(g)`, because `Lambda^2 g` is the conjugate of `g` times its determinant, the determinant is homotopic to 1, and the conjugate of `g` has index `-i(g)`. For general `Y` the same pairing changes the degree `k`, and the two terms no longer cancel or agree by themselves.
