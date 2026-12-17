---
rg: 2
id: skew-operators-in-all-directions-give-transitivity
kind: claim
title: "If bounded skew operators move every point of the unit sphere of a reflexive space in every direction at bounded cost, its isometry group is transitive; for a non-Hilbert example, a nonseparable or an approximate finite-dimensional one is enough"
---

Let `X` be a real Banach space with unit sphere `S`. A bounded operator `a` is *skew* if `x*(ax) = 0` for all `x` in `S` and all functionals `x*` of norm 1 with `x*(x) = 1`. Then the operators `exp(ta)` are isometries. For `c > 0` consider the condition

    (K)   sup { y*(ax) : a skew, |a| <= c }  >=  dist(y*, R x*)     for all x, y in S and all norming x*, y*.

**Theorem.**

1. If `X` is reflexive and satisfies (K), then the isometries act transitively on `S`, and `X` is uniformly smooth of power type 2.
2. If some reflexive space that is not a Hilbert space satisfies (K), then a separable one does.
3. Suppose there are `k, D > 0` such that for every `e > 0` there is a finite-dimensional space `X_e` with these properties. Its moduli of convexity and smoothness do not depend on `e`. Two unit vectors violate the parallelogram law by at least `D`. For all `x, y` in `S` some operator `a` with `|a| <= 1` satisfies `|z*(az)| <= e` for all `z` in `S`, and `y*(ax) >= k dist(y*, R x*)`. Then some separable space that is not a Hilbert space has a transitive isometry group.

**In words.** It is enough to look at small motions. And one may look in high finite dimensions, for balls that are not nearly round but have very many operators that are almost skew.

**Remark.** In part 3 it is not enough that the spaces are far from Euclidean. The spaces `l_p^n` with `p -> 2` and `n` growing fast are, but their ultraproduct is a Hilbert space. The defect must be visible on two vectors.

**Use.** `separable-transitive-banach-space-is-hilbert`. No example with (K) other than Hilbert spaces is known here.

**Status.** Proved by hand by an AI agent and read by another one. No human expert has read it. A web search of 17 December 2026 found nothing on skew operators in this problem; nothing is claimed about novelty.
