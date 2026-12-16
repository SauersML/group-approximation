---
rg: 2
id: surface-with-non-convex-universal-cover
kind: claim
title: Some smooth projective complex surface has a universal cover that is not holomorphically convex (OpenAI)
distinct_from:
  large-pi1-fourfold-with-non-stein-universal-cover: that is a fourfold whose universal cover contains no compact curve; this is a surface whose universal cover contains an infinite connected union of compact curves.
---

**ESTABLISHED (literature import)** by `surface-with-non-convex-universal-cover-citation`. The result is OpenAI's, not ours.

In a complex manifold `V` the *hull* of a nonempty compact set `K` is the set of all `v` with `|g(v)| <= sup_K |g|` for every holomorphic function `g` on `V`. `V` is *holomorphically convex* if all these hulls are compact.

**Theorem.** There is a smooth connected projective complex surface `X` with a connected nodal curve `Z` in it such that all irreducible components of `Z` are smooth rational curves and the image of `pi_1(Z)` in
`pi_1(X)` is infinite. In the universal cover of `X` a connected component above `Z` is closed, connected, not compact, and a locally finite union of compact rational curves. The hull of each of its points is not
compact. So the universal cover of `X` is not holomorphically convex.

Shafarevich's conjecture on holomorphic convexity, in its usual form for smooth projective varieties, is therefore false in dimension two.

**What it gives us.**

- *Why one curve is enough* (a lemma of the paper). A holomorphic function on the universal cover is constant on every compact curve, hence on the whole connected component above `Z`. So the hull of one point contains
  this closed set, which is not compact.
- *The group is not linear over the complex numbers.* The paper notes that `pi_1(X)` has no faithful finite-dimensional complex representation, because the conjecture holds for smooth projective varieties that have one
  (Eyssidieux, Katzarkov, Pantev and Ramachandran).
- The paper also notes that `X` is not special in the sense of Campana, by `special-kahler-groups-are-virtually-abelian`.
- The universal cover contains compact curves. In the fourfold of `large-pi1-fourfold-with-non-stein-universal-cover` it contains none, so the two counterexamples are of different kinds.

**What it does not say.** The introduction does not say whether `pi_1(X)` is residually finite. The conjecture stays true for smooth projective varieties whose group has a faithful finite-dimensional complex representation.

Source: OpenAI, *A surface counterexample to Shafarevich holomorphic convexity*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/A-surface-counterexample-to-Shafarevich-holomorphic-convexity-September-23-2026
