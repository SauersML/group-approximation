---
rg: 2
id: unitary-group-is-orbit-equivalence-universal
kind: claim
title: "Reported: every Polish group is a quotient of a closed subgroup of the unitary group, and isomorphism of II_1 factors is as complex as any orbit relation of a Polish group (Slutsky)"
distinct_from:
  fundamental-groups-of-ii1-factors-are-polishable: that is about which groups occur as an invariant of one factor; this is about the complexity of isomorphism between all factors.
---
**Source.** Contributed by Konstantin Slutsky: *Orbit equivalence universality of the unitary group and the classification of II1 factors*, <https://hexagonmath.org/abs/2611.00869v1>, 23 November 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source says that the results were obtained by AI agents, that Slutsky organized them and claims no mathematical contribution.

**What we checked** (16 December 2026). We read Theorems A and C, Corollaries B and D and the introduction. We did not check the proof.

## Statement

Let `U(H)` be the unitary group of a separable infinite-dimensional Hilbert space with the strong topology.

1. For every Polish group `G` there are a closed subgroup `R` of `U(H)` and a continuous open homomorphism from `R` onto `G`. One single `R` works for all `G` (Theorem A).
2. The orbit relation of every Borel action of a Polish group is Borel reducible to the orbit relation of some Borel action of `U(H)` (Corollary B).
3. Isomorphism of separable II_1 factors has the same Borel complexity as the universal orbit relation of `U(H)`. The same holds for II_∞ factors, for type III_λ with any fixed `λ` in `[0,1]`, for all separable factors and for all separable von Neumann algebras (Theorem C). So each of these problems is as complex as any orbit relation of a Polish group (Corollary D).

By the source, 1 and 2 answer a question of Gao and Pestov, and 3 confirms a conjecture of Törnquist. The upper bounds in 3 are due to Sasyk and Törnquist, as cited there.

## What it gives us

- If this holds, isomorphism of II_1 factors is not Borel reducible to any relation that is strictly simpler than the universal orbit relation of Polish group actions.
- See also `fundamental-groups-of-ii1-factors-are-polishable`.
