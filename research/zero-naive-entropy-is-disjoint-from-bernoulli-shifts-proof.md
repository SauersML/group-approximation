---
rg: 2
id: zero-naive-entropy-is-disjoint-from-bernoulli-shifts-proof
kind: route
title: Independent translates of a partition of the shift each cost their share of H(P^F)
target: zero-naive-entropy-is-disjoint-from-bernoulli-shifts
requires: []
---

*Separated sets.* Let `E` and `F` be finite subsets of `Γ`, not empty. There is a set `F' ⊂ F` with `|F'| >= |F|/|E|²` for which the sets `f^{-1}E`, `f ∈ F'`, are pairwise disjoint. For this take a maximal `F' ⊂ F` with that property. For each `f ∈ F` there is an `f' ∈ F'` with `f^{-1}E ∩ f'^{-1}E` not empty, so `f ∈ E e'^{-1} f'` for some `e' ∈ E`. For given `f'` these are at most `|E|²` elements.

*A bound on information.* Let `λ` be a joining of `X` with the Bernoulli shift, `P` a finite partition of `X`, and `R` a finite partition of the shift that depends only on the coordinates in a finite set `E`. We choose the action on the shift so that `f^{-1}R` depends only on the coordinates in `f^{-1}E`. Let `F` be a finite set and `F' ⊂ F` as above. Then the partitions `f^{-1}R`, `f ∈ F'`, are independent. For independent `R_1, ..., R_m` and any `S` one has `I(S; R_1 ∨ ... ∨ R_m) >= Σ I(S; R_i)`. Since `λ` is invariant,

    |F'| · I(P; R) = Σ_{f ∈ F'} I(f^{-1}P; f^{-1}R) <= Σ_{f ∈ F'} I(P^F; f^{-1}R) <= H(P^F).

So `I(P; R) <= |E|² H(P^F)/|F|` for every finite `F`, and hence `I(P; R) <= |E|² h(P)`. For `E = {1}` this is part 1.

*Part 2.* If `h(P) = 0`, then `P` is independent of every such `R`. The partitions `R` that depend on finitely many coordinates generate all measurable sets of the shift. So `P` is independent of the shift. Now let `Y` be a factor of a Bernoulli shift `Z`, and let `λ` be a joining of `X` and `Y`. The relatively independent joining of `λ` and `Z` over `Y` is a joining of `X`, `Y` and `Z` in which `Y` is a function of `Z`. In it `P` and `Z` are independent, and hence so are `P` and `Y`. If `h(P) = 0` for all finite `P`, then `λ` is the product.

*Part 3.* Let `P` be a finite partition of a factor of the Bernoulli shift `Z`, and `h(P) = 0`. Consider `P` as a partition of `Z`; this does not change `h(P)`. In the diagonal joining of `Z` with itself `P` is independent of `Z` by part 2, and so of itself. Hence only one set of `P` has positive measure. ∎
