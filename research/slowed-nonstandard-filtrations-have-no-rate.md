---
rg: 2
id: slowed-nonstandard-filtrations-have-no-rate
kind: claim
title: "A dyadic filtration that is not standard, slowed down and filled up with independent bits, cannot be matched with the standard one at a rate given in advance; with the skew products of amenable group actions that belong to it"
distinct_from:
  no-rate-for-nested-finite-equivalence-relations: "That page has an explicit pair on {0,1}^N with the same union, a continuum of hierarchies and actions that are pairwise far apart, and uses no filtration that is not standard. This page gets the existence of such a pair from Vershik's example of 1970, in one page, and for every filtration that is not standard."
---

**Status, 2026-12-16.** Proved in `slowed-nonstandard-filtrations-have-no-rate-proof`. Statement and proof were written by an AI agent and read by another. A second one has read an earlier version, without the part on actions. No human expert has checked them.

**Short from Vershik 1970 and 1973, shown here in the form needed for group actions.** The example, the reason why it is not standard, and the idea of slowing it down by a product with a standard sequence are A. M. Vershik's. Only the consequence for rates is added here. We found no earlier place where it is drawn.

Hierarchies, the standard hierarchy `𝓔`, matches and rates are defined in `no-rate-for-nested-finite-equivalence-relations`. An ergodic dyadic hierarchy is *standard* if some isomorphism carries `F_n` to `E_n` for all `n`.

**Theorem.** *Let `𝓖` be an ergodic dyadic hierarchy on `Y` that is not standard. Let `f` be a rate, and `u_0 = 0`, `u_(k+1) >= f(f(u_k + 1))` with `u_k - k -> ∞`. On `Y × {0,1}^ℕ` let `F_0` be equality and*

    F_n = G_(k+1) × E_(n-k-1)      for u_k < n <= u_(k+1).

*Then `𝓕` is an ergodic dyadic hierarchy, and no match of `𝓕` and `𝓔` has the rate `f`.*

The numbers `u_k` depend on `f` only, not on `𝓖`. If `𝓖` is standard, then so is `𝓕`.

**Actions.** Let `Λ` be the direct sum of countably many groups of order 2, and `A` an alphabet with 4 letters of equal weight. For numbers `u_k` as above let `π: Λ -> Λ`, `π(s)_k = s_(u_k)`. Let `S_0` be a free action, on `{0,1}^ℕ`, of an infinite, finitely generated amenable group `Γ` that has the orbits of `E_∞`. Then

    T_γ (x,ω) = ( S_0,γ x,  π(S_0,γ x - x) ω )      on {0,1}^ℕ × A^Λ

is a free ergodic action of `Γ`. *For every rate `g` the numbers `u_k` can be chosen such that no orbit equivalence of `T` and `S_0` satisfies the bound with `g` in the theorem for actions of `no-rate-for-nested-finite-equivalence-relations`. If `S_0` has entropy 0, then so has `T`.*

If `φ(t) -> ∞`, every `φ`-integrable orbit equivalence satisfies such a bound, with a rate `g` that depends only on `φ` and `Γ`; this is proved in `no-rate-for-nested-finite-equivalence-relations-proof`. *So for every such `φ` the numbers `u_k` can be chosen such that `T` is not `φ`-integrably orbit equivalent to `S_0`.* For `Γ = Z` and the dyadic odometer `S_0` this is a statement about two transformations.

So `T` is a skew product of `S_0` with a Bernoulli shift, and it reads the coordinates of `x` only at the sparse places `u_k`.

## What was known

- Dyadic filtrations that are not standard, and the criterion for standardness, are due to A. M. Vershik, *Decreasing sequences of measurable partitions and their applications*, Soviet Math. Dokl. 11 (1970), 1007-1011 (read by us in Russian, Dokl. Akad. Nauk SSSR 193 (1970), 748-751, on 17 December 2026; before that we knew it only from Vershik's survey, [arXiv:1705.06619](https://arxiv.org/abs/1705.06619)). Theorem 1 there says that such a filtration exists, and Theorem 2 is the criterion. The example, in Section 4, is the Bernoulli action with two letters of the group of all roots of unity of order `2^n`, `n = 1, 2, ...`, with the orbits of its finite subgroups. The reason is a count (Lemmas 3 and 4 there): the orbits of the automorphism group of the dyadic tree are too small in the cube. We take a direct sum of groups of order 2 instead, as Vershik does in the paper on the theory of these sequences (Section 3; see the next point), and the count is written out in the proof. A. M. Stepin (*On entropy invariants of decreasing sequences of measurable partitions*, 1971) observed that the entropy of such an action is an invariant of the filtration. We have not seen Stepin's paper.
- *Slowing down* (added on 17 December 2026). A. M. Vershik, *Four definitions of the scale of an automorphism*, Funct. Anal. Appl. 7 (1973), 169-181, Section 3.5, multiplies a dyadic sequence that is not standard by a standard one, and so gets, for all `r_1, r_2, ...`, a sequence of the type `(r_n)` that is not standard. From it Vershik builds a transformation, a skew product over one with discrete spectrum (Proposition 3.1.1 there). Up to the order of the digits the action `T` above is of this kind for `Γ = Z`, if `S_0` is the odometer. The same construction proves Theorem 3.5 in *Theory of decreasing sequences of measurable partitions* (St. Petersburg Math. J. 6 (1995), 705-761). Corollary 2 there says that no sequence `(n_k)` makes all dyadic sequences standard along it. We read these places in Russian. The step from there to the theorem above: a match does not carry one sequence onto the other, it only puts their members inside each other in turn, with exceptions.
- That slowing down does not change whether a filtration is standard is Lemma 10 of G. Ceillier and C. Leuridan, [arXiv:1208.0110](https://arxiv.org/abs/1208.0110).
- For the question about actions and its first answer see `no-quantitative-ornstein-weiss-theorem`.

## What is not claimed

The explicit map `ψ` of `{0,1}^ℕ`, the levels with `F_N = E_N`, the continuum of objects that are pairwise unmatched, and the explicit homeomorphism of the Cantor set are not obtained in this way. For them see `no-rate-for-nested-finite-equivalence-relations` and `uniqueness-theorems-without-a-rate`.
