---
rg: 2
id: norm-models-lift-through-co-amenable-subgroups
kind: claim
title: "If a homomorphism from a countable group into the unitaries of a quotient B/J has a completely positive lift on a co-amenable subgroup, it has one on the whole group"
distinct_from:
  factorization-property-closed-under-amenable-extensions: that is about traces and the average norm, for normal subgroups; this is about lifts from any quotient, so also about the operator norm, for co-amenable subgroups that need not be normal.
---

A subgroup `H` of `G` is *co-amenable* if `G/H` has an invariant mean. Equivalently, for all finite `E` in `G` and `d > 0` there is a finite nonempty set `S` in `G/H` with `|gS \ S| <= d |S|` for all `g` in `E`.

**Theorem.** Let `G` be a countable group, `H` a co-amenable subgroup, `B` a unital C\*-algebra, `J` a closed two-sided ideal of `B`, and `u : G -> U(B/J)` a homomorphism. If the restriction of `u` to `H` lifts to a unital completely positive map `C*(H) -> B`, then `u` lifts to a unital completely positive map `C*(G) -> B`.

**Corollary 1 (matrix models).** Take for `B` the product of matrix algebras `M_(n_k)` and for `J` the sequences whose norms go to 0. If all operator-norm models of `H` lift to completely positive maps, so do all operator-norm models of `G`.

**Corollary 2 (lifting property).** If `C*(H)` has the lifting property, so does `C*(G)`.

**What it is for.** To find a model that doesn't lift, it isn't enough to add letters that normalize a free family, as long as these letters generate an amenable group. For example all operator-norm models of a free-by-amenable group lift.

**Amenability can't be dropped.** `C*(F_2 x F_2)` fails the local lifting property (Roydor, arXiv:2611.31147; Ioana, arXiv:2611.36797), and so does `C*(Z^2 x| F_2)` (Ioana, Spaas and Wiersma, arXiv:2006.01874), although the full group algebras of `F_2` and `Z^2` have the lifting property.

**Credit.** For normal `H` this is known. Buss, Echterhoff and Willett proved it for crossed products by amenable groups. Fournier-Facio and Willett (arXiv:2603.18456, Theorem 3.39) proved it for all extensions with an amenable quotient, for the lifting property and the local lifting property. The averaging in the proof is the usual one. We found the version for subgroups that aren't normal in no source, but we have not read all of them, and we do not claim that it is new.

**Status.** Proof in `norm-models-lift-through-co-amenable-subgroups-proof`, by an AI agent; the theorem and Corollary 1 read by one other. Corollary 2 was added afterwards. No human expert has read it.
