---
rg: 2
id: unitarizable-groups-are-amenable
kind: claim
title: "A discrete group is amenable if and only if each of its uniformly bounded representations on a Hilbert space is similar to a unitary one (OpenAI)"
distinct_from:
  kadison-similarity-holds: "that is about bounded homomorphisms of C*-algebras, where the answer is always yes; this is about uniformly bounded representations of groups, where the answer is yes only for amenable groups."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Unitarizability implies amenability for discrete groups*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Unitarizability-Implies-Amenability-for-Countable-Groups-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** A representation `π : G -> GL(H)` on a complex Hilbert space is *uniformly bounded* if `|π| = sup_g ||π(g)||` is finite, and *unitarizable* if
`S π(g) S^{-1}` is unitary for all `g`, for one bounded invertible `S`. A common bound on these `S` for all `π` is not assumed. A discrete group `G` is *amenable* if there is a positive linear functional `m` on `ℓ^∞(G)` with `m(1) = 1` that is invariant under left translations.
1. A discrete group is amenable if and only if every uniformly bounded representation of it on a complex Hilbert space is unitarizable.
2. For every non-amenable discrete group `G` and every `ε > 0` there is a representation `π` with `|π| <= 1 + ε` that is not unitarizable. If `G` is
   countable, it can be found on a separable space.

**The question it answers.** Dixmier's unitarizability problem. He asked it in 1950. That amenable groups are unitarizable was known (Day and Dixmier, after Sz.-Nagy for one operator). Representations that are not unitarizable
were known for groups with nonabelian free subgroups, for residually finite groups with positive first `ℓ^2`-Betti number (Epstein and Monod), and for the wreath products `A ≀ G` with `A` infinite abelian and `G` not amenable (Monod and Ozawa).

**What it gives us.** A test for amenability that uses single representations and no invariant mean.
- It applies to every non-amenable group, with or without free subgroups. For example Thompson's group `F` (`thompson-f-is-not-amenable`) has, for every `ε`,
  a representation with bound `1 + ε` that is not similar to a unitary one.
- Together with `kadison-similarity-holds` (this is Section 6 of the paper): for every non-amenable `G` and every `ε > 0`, some representation with bound `1 + ε` does not extend to a bounded homomorphism on the full
  group C*-algebra `C*(G)`. Such an extension would be similar to a `*`-homomorphism, and then `π` would be unitarizable.
- The page `properties-decided-prime-by-prime` uses it.

**What it leaves open.** Locally compact groups that are not discrete; the paper says that it does not treat them.
