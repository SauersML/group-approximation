---
rg: 2
id: whirly-actions-products-and-uniform-whirliness
kind: claim
title: "Reported: finite and countable independent products of whirly near-actions of a Polish group are whirly; a whirly transformation need not be uniformly whirly; the independent square of a uniformly whirly near-action need not be so (AI agents organized by Slutsky)"
---
**Source.** Contributed by Konstantin Slutsky: *Maximal spatial factors of independent products and uniform whirliness*, <https://hexagonmath.org/abs/2611.01257v1>, 28 November 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". The source says that GPT-6-Astra and GPT-6.1-sol developed the proofs, that Gemini 4 wrote the text, that Fable and GPT-6.2-sol reviewed it, and that Slutsky "claims no mathematical contributions".

**What we checked** (16 December 2026). We read the introduction with Theorems 1.1, 1.3 and 1.4 and Corollary 1.2, and the definitions. We did not check the proof.

## Statement

A *near-action* of a Polish group `G` on a standard probability space `(X, μ)` is a continuous homomorphism from `G` to the group of measure-preserving transformations modulo null sets. It is *spatial* if it comes from an action of `G` by a Borel map `G × X → X`. Every near-action has a largest spatial factor (Glasner and Weiss). A near-action is *whirly* if for every neighbourhood `U` of 1 in `G` and all sets `A`, `B` of positive measure some `g` in `U` has `μ(A ∩ gB) > 0`. This holds exactly when the largest spatial factor is trivial.

A near-action on a space without atoms is *uniformly whirly* if for every such `U` and all `α, β` in `(0, 1)` there is `c > 0` such that all `A`, `B` with measures `α` and `β` have `μ(A ∩ gB) ≥ c` for some `g` in `U`.

1. **Theorem 1.1.** The largest spatial factor of a finite or countable independent product of near-actions of a Polish group is the product of the largest spatial factors. So independent products of whirly near-actions are whirly.
2. **Theorem 1.3.** There is a transformation `T` that is rigid (some powers `T^n` with `n → ∞` tend to the identity) and whirly, whose powers have a Lévy group as closure, and that is not uniformly whirly.
3. **Theorem 1.4.** There is a uniformly whirly near-action of a Polish group whose independent square is not uniformly whirly.

By the source, 1 answers Problem 1 of Glasner and Weiss (2005), and 2 answers a question of Wu (2017).

## What it gives us

If it holds, independence cannot be dropped in 1: by Proposition 3.2 of the paper there is a near-action whose product with itself, taken relative to its largest spatial factor, has a strictly larger largest spatial factor.
