---
rg: 2
id: zero-naive-entropy-is-disjoint-from-bernoulli-shifts
kind: claim
title: For every countable group, actions with zero naive entropy are disjoint from all Bernoulli shifts and from their factors
distinct_from:
  free-actions-with-zero-naive-entropy: that builds free actions with zero naive entropy; this says what zero naive entropy forbids.
  positive-naive-entropy-forces-finite-stabilizers: that bounds the stabilizers of actions with positive naive entropy; this is about joinings.
---
Let `Γ` be a countable infinite group. All actions preserve a probability measure on a standard space. For a partition `P` and a finite set `F ⊂ Γ` let `P^F` be the common refinement of the partitions `f^{-1}P`, `f ∈ F`. The naive entropy of a finite partition is

    h(P) = inf_F H(P^F)/|F|      (F finite and not empty),

and an action has zero naive entropy if `h(P) = 0` for all finite `P`. A Bernoulli shift is the action of `Γ` on `(B, β)^Γ`, for any probability space `(B, β)`. Two actions are *disjoint* if the product is their only joining.

**Theorem.** Let `Γ` be a countable infinite group. Nothing else is assumed about `Γ`.
1. Let an action of `Γ` on `X` be joined in any way with a Bernoulli shift. Let `P` be a finite partition of `X` and `Q` a finite partition of the shift that depends only on the coordinate at 1. Then the mutual information satisfies `I(P; Q) <= h(P)`.
2. An action with zero naive entropy is disjoint from every Bernoulli shift, and from every factor of a Bernoulli shift.
3. Every factor of a Bernoulli shift with more than one point has positive naive entropy.

**What this adds.** L. Bowen, *Zero entropy is generic* (arXiv:1603.02621, Entropy 18 (2016) 220), Theorem 8.1 (p. 25 of the arXiv version), compares five strengthenings of zero entropy for ergodic essentially free actions. Among them are (5) zero naive entropy, (3) disjointness from all actions with completely positive Rokhlin entropy, and (2) disjointness from all Bernoulli shifts. He shows that (5) implies (3) for every countable group, and that (3) implies (2) if `Γ` is sofic. His remark there: "If `Γ` is nonsofic then we do not know whether Bernoulli shifts over `Γ` have positive Rokhlin entropy. This is why we cannot say whether" (3) implies (2) "unconditionally". Part 2 gives that (5) implies (2) for every countable group, without a detour through Rokhlin entropy. It does not say whether (3) implies (2). This matters now that groups that are not sofic are known to exist.

**The converse is false.** Free groups have free actions that are disjoint from all Bernoulli shifts and have infinite naive entropy: `disjoint-from-bernoulli-but-infinite-naive-entropy`. That page quotes the definitions, and it says how we read (3).

For `Γ = Z` part 2 is a theorem of Furstenberg (1967), and for amenable groups it is classical. The same source asks whether zero naive entropy is closed under joinings. That is so: Bowen's survey *Examples in the entropy theory of countable group actions* (arXiv:1704.06349, Section 2) states as an exercise that there is a largest factor with zero naive entropy. The packing argument for it is written out for products in `free-actions-with-zero-naive-entropy-proof`, and it is the same for joinings.

## Proof

*Separated sets.* Let `E` and `F` be finite subsets of `Γ`, not empty. There is a set `F' ⊂ F` with `|F'| >= |F|/|E|²` for which the sets `f^{-1}E`, `f ∈ F'`, are pairwise disjoint. For this take a maximal `F' ⊂ F` with that property. For each `f ∈ F` there is an `f' ∈ F'` with `f^{-1}E ∩ f'^{-1}E` not empty, so `f ∈ E e'^{-1} f'` for some `e' ∈ E`. For given `f'` these are at most `|E|²` elements.

*A bound on information.* Let `λ` be a joining of `X` with the Bernoulli shift, `P` a finite partition of `X`, and `R` a finite partition of the shift that depends only on the coordinates in a finite set `E`. We choose the action on the shift so that `f^{-1}R` depends only on the coordinates in `f^{-1}E`. Let `F` be a finite set and `F' ⊂ F` as above. Then the partitions `f^{-1}R`, `f ∈ F'`, are independent. For independent `R_1, ..., R_m` and any `S` one has `I(S; R_1 ∨ ... ∨ R_m) >= Σ I(S; R_i)`. Since `λ` is invariant,

    |F'| · I(P; R) = Σ_{f ∈ F'} I(f^{-1}P; f^{-1}R) <= Σ_{f ∈ F'} I(P^F; f^{-1}R) <= H(P^F).

So `I(P; R) <= |E|² H(P^F)/|F|` for every finite `F`, and hence `I(P; R) <= |E|² h(P)`. For `E = {1}` this is part 1.

*Part 2.* If `h(P) = 0`, then `P` is independent of every such `R`. The partitions `R` that depend on finitely many coordinates generate all measurable sets of the shift, and `P` was any finite partition of `X`. So `λ` is the product. Now let `Y` be a factor of a Bernoulli shift `Z`, and let `λ` be a joining of `X` and `Y`. The relatively independent joining of `λ` and `Z` over `Y` is a joining of `X`, `Y` and `Z` in which `Y` is a function of `Z`. In it `X` and `Z` are independent, and hence so are `X` and `Y`.

*Part 3.* An action on a space with more than one point is not disjoint from itself, because the diagonal joining is not the product. By part 2 a factor of a Bernoulli shift with zero naive entropy is disjoint from itself. ∎

## State of checking

This is a short argument, written on 2026-12-16. No second reader has checked it, and there is no Lean version.

**Search** (2026-12-16): the sources of the two papers of Bowen and of P. Burton, *Naive entropy of dynamical systems* (arXiv:1503.06360), read for "disjoint", "joining" and "Pinsker"; two web searches. We found no earlier statement of part 2 for groups that are not sofic. The proof is so short that it may well be known. This is not a priority claim.
