---
rg: 2
id: derivator-k-theory-comparison-and-localization-fail
kind: claim
title: "Reported: the map from K_2(Z/4) = Z/2 to derivator K-theory is zero, and localization fails for derivator K-theory, so two conjectures of Maltsiniotis are false (Chen, Sun)"
---
**Source.** Contributed by Chen Chen and Zhenyu Sun: *Counterexamples to comparison and localization in derivator K-theory*, <https://hexagonmath.org/abs/2612.02758v1>, 16 December 2026, Theorem 1.1.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, and we know of no Lean proof. Hexagon marks the text "A mix of human-written and AI-generated text. Human understanding: all parts".

**What we checked** (16 December 2026). We read the introduction. We did not check the proof.

## Statement

Let `K_i(A)` be the algebraic K-groups of a ring `A`, and `K_i^der(A)` the K-groups of the triangulated derivator of its perfect complexes. There is a comparison map `ρ_i` from the first to the second. For a commutative ring `S` put `R_S = S[x, y]/(x, y)^2`.

**Theorem 1.1.**

1. For `A = Z/4` and for `A = R_(F_2)` the group `K_2(A)` has order two and `K_2^der(A) = 0`. So `ρ_2` is not injective.
2. Let `p` be a prime, `O` the ring of rational numbers with denominator prime to `p`, `B = R_O` and `R = R_Q`. Let `𝒜` be the kernel of `Perf(B) → Perf(R)`. Then `𝒜 → Perf(B) → Perf(R)` induces an exact sequence of triangulated derivators. The map `K_2^der(B) → K_2^der(R)` is injective with cokernel the multiplicative group of `F_p`, and the kernel of `K_1^der(𝒜) → K_1^der(B)` is all of `K_1^der(𝒜)`, which is the multiplicative group of `F_p` plus `Q/O`. So no connecting map makes the sequence exact at both `K_2^der(R)` and `K_1^der(𝒜)`.

G. Maltsiniotis (2007) conjectured that the comparison from the K-theory of an exact category to that of its derivator is a homotopy equivalence, and that every exact sequence of triangulated derivators gives a homotopy fibre sequence in K-theory. By the theorem both are false.

## What was known, by the source

- F. Muro and G. Raptis (2011) proved that the two conjectures cannot both hold. It was open which of them fails.
- Comparison is an isomorphism in degree zero (Maltsiniotis) and in degree one (Muro 2008), so degree two is the first place where it can fail.
