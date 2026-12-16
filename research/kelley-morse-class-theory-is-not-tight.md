---
rg: 2
id: kelley-morse-class-theory-is-not-tight
kind: claim
title: "Reported: if Kelley–Morse class theory is consistent, it is not tight, even with Global Choice and countable class choice: two different extensions of it are bi-interpretable (GPT-6.3 Astra, repository of Elliot Glazer)"
distinct_from:
  kp-with-power-set-is-not-tight: "that is about weak set theories with bounded extra axioms; this is about a strong theory of sets and classes."
  zermelo-set-theory-with-ranks-is-not-tight: "that is about Zermelo set theory without replacement; this is about sets and classes with full comprehension for classes."
---
**Source.** GPT-6.3 Astra, *[Non-tightness of Kelley–Morse theory with Global Choice](https://github.com/elliotglazer/astra-6-3-math/tree/km-nontightness-v1.0.0/km-nontightness)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `km-nontightness-v1.0.0`, 16 December 2026, 34 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**Words.** A theory is *tight* if two bi-interpretable deductively closed extensions in its own language are always equal. Interpretations may use definable equivalence relations as equality. `KM` is Kelley–Morse theory without a choice axiom, `KMC` is `KM` with Global Choice (a class bijection between the ordinals and all sets). `CC_ν` says: if for each `j < ν` some class `X` satisfies `φ(j, X)`, then one class codes a choice of such classes for all `j < ν`. Let `T = KMC + CC_ω`.

## Statement

1. If `KM` is consistent, there are two different bi-interpretable computably enumerable extensions of `T + (V = L)`. They have bi-interpretable countable models with exactly the same sets.
2. If `KM` is consistent, there are two bi-interpretable computably enumerable extensions of `T`, one of which proves `V = L` and the other its negation.
3. In both cases the interpretations and the isomorphisms need no parameters, and both extensions can contain the failure of one and the same instance of `CC_{ω_1}`.
4. If `KM` has a β-model (a transitive one that is right about which class relations are well-founded), all these witnesses can be countable β-models of the same height.
5. Two transitive models of `KM` that interpret each other have the same `V_{ω+ω}`. If `KM` has a β-model, there are two countable β-models of `T` that are bi-interpretable without parameters, whose sets have different first-order theories, and that differ in `V_{ω+ω+1}`.

So `KM`, `KMC` and `T` are not tight, if `KM` is consistent. For the notion and for the positive result with choice for all set-indexed families of classes the paper cites A. Enayat, [arXiv:2602.15081](https://arxiv.org/abs/2602.15081), 2026.
