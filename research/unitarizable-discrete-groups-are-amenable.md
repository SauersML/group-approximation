---
rg: 2
id: unitarizable-discrete-groups-are-amenable
kind: claim
title: A discrete group is amenable if and only if all its uniformly bounded Hilbert space representations are similar to unitary ones
---

**ESTABLISHED (2026-12-16)** by citation, through `dixmier-unitarizability-via-openai`. This is a theorem of OpenAI, 23 September 2026, a preprint whose main theorem is on OpenAI's list of Lean proofs. It answers Dixmier's question of 1950 for discrete groups.

**Definitions.** Let `G` be a discrete group and `H` a complex Hilbert space. A homomorphism `π : G → GL(H)` is *uniformly bounded* if `|π| = sup_g ‖π(g)‖` is finite. It is *unitarizable* if there is a bounded operator `S` with bounded inverse such that every `S π(g) S⁻¹` is unitary. The group `G` is *unitarizable* if every uniformly bounded representation of `G` on every complex Hilbert space is unitarizable. No common bound on the operators `S` is assumed. The group `G` is *amenable* if there is a positive linear functional `m : ℓ^∞(G) → ℂ` with `m(1) = 1` and `m(L_g f) = m(f)` for all `g` and `f`, where `(L_g f)(x) = f(g⁻¹x)`.

**Statement.**

1. A discrete group is amenable if and only if it is unitarizable.
2. If `G` is discrete and not amenable, then for every `ε > 0` there is a representation `π` of `G` on a complex Hilbert space with `|π| ≤ 1 + ε` that is not similar to a unitary representation. If `G` is countable, the Hilbert space can be chosen separable.

**History, as told in the introduction of the source.** That amenable groups are unitarizable is due to Day and Dixmier (1950), after Sz.-Nagy (1947) for one operator. Dixmier asked for the converse (1950, §5, p. 221). Before this theorem the converse was known, among others, for groups containing a non-abelian free subgroup, for residually finite groups with positive first `ℓ²`-Betti number (Epstein and Monod 2009), and for groups `A ≀ G` with `A` infinite abelian (Monod and Ozawa 2010).

**Not covered.** Locally compact groups that are not discrete. The source says so itself. We have not searched whether that case is open.
