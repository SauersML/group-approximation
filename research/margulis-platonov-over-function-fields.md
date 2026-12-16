---
rg: 2
id: margulis-platonov-over-function-fields
kind: claim
title: Over a global function field every noncentral normal subgroup of G(k) comes from the places where G is anisotropic (OpenAI)
---

**ESTABLISHED (literature import)** by `margulis-platonov-over-function-fields-citation`. The result is OpenAI's, not ours.

Let `k` be a global function field and `G` an absolutely almost simple, simply connected algebraic group over `k`. Let `A(G)` be the finite set
of places `v` at which `G` has rank `0`, let `H_A` be the product of the compact groups `G(k_v)` over `v` in `A(G)`, and let
`d: G(k) -> H_A` be the diagonal map. If `N` is a normal subgroup of the abstract group `G(k)` that is not contained in its centre, then
`N = d^-1(W)` for an open normal subgroup `W` of `H_A`. This holds in every characteristic `p > 0`, and also if `G` is anisotropic over `k`.

**What it gives us.**

- A complete list of the normal subgroups of a natural class of infinite groups. Every noncentral normal subgroup has finite index, since
  `W` is open in a compact group.
- If `A(G)` is empty, `G(k)` has no normal subgroup between a central one and the whole group, so `G(k)` modulo its centre is simple.
- Every finite quotient of `G(k)` is a quotient that the finitely many compact local groups already see. And `G(k)` modulo its centre
  embeds in the adjoint group, so it is linear, hence locally residually finite and sofic, also when it is simple.
- The same statement over number fields is OpenAI's *The Margulis--Platonov conjecture over number fields*, 23 September 2026. Together they
  cover all global fields.

**What it does not say.** It is about the rational points `G(k)`. It is not the congruence subgroup problem for `S`-arithmetic groups, which needs more.

Source: OpenAI, *The Margulis--Platonov conjecture over global function fields*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-Margulis-Platonov-conjecture-over-global-function-fields-October-5-2026
