---
rg: 2
id: amalgams-of-symmetric-groups-need-not-embed-proof
kind: route
title: "Automatic continuity makes the amalgamated subgroup a Borel set"
target: amalgams-of-symmetric-groups-need-not-embed
requires: []
---
This is the proof of S. M. Corson ([note on Problem 21.15](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/03/solution-of-21.15.pdf)), in our words. With the topology of pointwise convergence `S` is a Polish group, that is, its topology is separable and comes from a complete metric. Two theorems are used.

- *Kechris and Rosendal 2007, Theorem 1.10, as quoted in the source:* `S` has ample generics, and every homomorphism from a Polish group with ample generics to a Polish group is continuous.
- *Lusin and Souslin (Kechris, Classical Descriptive Set Theory, Theorem 15.1):* the image of a Polish space under an injective continuous map to a Polish space is a Borel set.

**No embedding.** Let `B` be any subgroup of `S`, and let `φ : S *_B S → S` be an injective homomorphism. Let `φ_1` and `φ_2` be its restrictions to the two copies of `S`. They are injective, and they are continuous by the first theorem. So their images are Borel sets by the second theorem. In the amalgamated free product the two copies of `S` intersect exactly in `B`. As `φ` is injective,

`φ_1(B) = φ_1(S) ∩ φ_2(S)`, so `B = φ_1^-1(φ_1(S) ∩ φ_2(S))`.

This is the preimage of a Borel set under a continuous map, so `B` is a Borel set.

**A subgroup that is not a Borel set.** Let `C` be the group of all functions `x : N → Z/2` with the product topology. Let `U` be an ultrafilter on `N` that contains no finite set, and let `B_0` be the set of all `x ∈ C` with `{n : x(n) = 1} ∉ U`. The support of `x + y` lies in the union of the supports of `x` and `y`, and the union of two sets outside `U` is outside `U`. So `B_0` is a subgroup.

It is not a Borel set, not even measurable for the Haar measure `μ` of `C`. Indeed, whether `x` is in `B_0` does not change if finitely many values of `x` are changed. So if `B_0` is measurable, then `μ(B_0)` is 0 or 1 by Kolmogorov's law. But `x ↦ x + 1`, where 1 is the constant function, preserves `μ` and maps `B_0` onto its complement, since exactly one of a set and its complement is in `U`. So `μ(B_0) = 1/2`, a contradiction.

Finally, choose infinitely many disjoint pairs in `Ω`, one for every `n`, and let `x ∈ C` act by exchanging the points of the `n`-th pair for all `n` with `x(n) = 1`. This is an injective continuous homomorphism from the compact group `C` to `S`. If the image `B` of `B_0` were a Borel set, then its preimage `B_0` would be a Borel set. So `B` is not a Borel set. ∎
