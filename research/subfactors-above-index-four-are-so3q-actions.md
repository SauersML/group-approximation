---
rg: 2
id: subfactors-above-index-four-are-so3q-actions
kind: claim
title: "Reported: every inclusion A ⊂ B of II_1 factors with index (q + 1/q)² > 4 comes from a unique action of the quantum group SO(3)_q on a factor of type III_(q²), and for every index N ≥ 27 the hyperfinite II_1 factor has a subfactor with principal graph A_∞ (Banica, Codex)"
---
**Source.** Teo Banica, with the author line "Banica 2.1 and Codex 6.3", *The Pinzari-Roberts construction and type III factors*, [hexagonmath.org 2612.02628v1](https://hexagonmath.org/abs/2612.02628v1), 16 December 2026, Theorems A, B, C and G.

**Status.** Reported; a preprint. We have not checked the proof. The author line names a language model as coauthor. The provenance statement on Hexagon is "Written by Codex, with help from Teo Banica", and Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts".

## Statement

Let `0 < q < 1` and `N = (q + q^-1)²`, so `N > 4`. Let `ψ` be the state `x ↦ r_1 x_11 + r_2 x_22` on `M_2(C)` with `r_1 = 1/(1+q²)` and `r_2 = q²/(1+q²)`, and let `G = SO(3)_q` be the quantum automorphism group of `(M_2(C), ψ)`, with its action `β` on `M_2(C)`. As in the source all von Neumann algebras have a separable predual, and actions are normal and injective. For an action `α` of `G` on a von Neumann algebra `P` let `P^G` be the algebra of fixed points, and let `M(P)` be the algebra of all `x ∈ M_2(P)` with `(id ⊗ α)x = (β ⊗ id)x`. It contains `P^G` as the matrices `diag(a, a)`.

**Theorem A.** For every inclusion `A ⊂ B` of II_1 factors of index `N` there is an action of `G` on some `P` with `A = P^G`, `B = M(P)` and with the trace preserving expectation `E(x) = r_1 x_11 + r_2 x_22`. It is unique up to conjugacy.

**Theorem B.** Then `P` is a factor of type III_λ with `λ = q²`. The algebras `A`, `B` and `P` are hyperfinite all at once or not at all.

**Theorem C.** This gives a bijection between the actions of `G` that are faithful, have a II_1 factor as fixed point algebra and satisfy `(P^G)' ∩ P = C`, up to conjugacy, and the inclusions of II_1 factors of index `N` with principal graph `A_∞`, up to isomorphism.

**Theorem G.** For every real `N ≥ 27` the hyperfinite II_1 factor has a subfactor of index `N` with principal graph `A_∞`.

## Relation to our pages

`irreducible-subfactors-realize-all-indices-from-27` is the theorem of Wan and Wu that every real `N ≥ 16` is the index of an irreducible subfactor of the hyperfinite II_1 factor; the first version of their preprint, which the source uses, had `N ≥ 27`. By the source their construction leaves the principal graph open. Theorem G changes the construction so that the graph is `A_∞`.
