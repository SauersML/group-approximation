---
rg: 2
id: margulis-platonov-holds-over-number-fields
kind: claim
title: "For a simply connected absolutely almost simple group over a number field, noncentral normal subgroups of the rational points come from finitely many compact local groups (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Margulis–Platonov conjecture over number fields*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Margulis-Platonov-conjecture-over-number-fields-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `k` be a number field and `G` an absolutely almost simple, simply connected algebraic group over `k`. Let `A` be the finite set of nonarchimedean places `v` at which `G` has rank zero, and let
`H` be the product of the compact groups `G(k_v)` over `v` in `A`. Every normal subgroup `N` of the abstract group `G(k)` that is not contained in the centre is the preimage in `G(k)` of an open normal
subgroup of `H`. If `A` is empty, then `N = G(k)`.

**The question it answers.** The Margulis--Platonov conjecture over number fields. The paper lists the cases known before: all isotropic groups, all inner forms of type A, and all
anisotropic groups except those of outer type A, trialitarian type D_4 and type E_6. The same statement over global function fields is a later paper of OpenAI: `margulis-platonov-over-function-fields`.

**What it gives us.** If `A` is empty, then `G(k)` modulo its centre is a simple group. It is linear over a field of characteristic zero, so its finitely generated subgroups are residually finite
(Malcev), and therefore it is sofic and MF (it embeds in the unitary group of `∏ M_n / ⊕ M_n`). Only the simplicity is new, and only for anisotropic groups of outer type A,
trialitarian type D_4 and type E_6; that `G(k)` is sofic and MF follows from linearity alone.
That every quotient of `G(k)` by a noncentral normal subgroup is finite was known before, by Margulis's normal subgroup theorem and strong approximation. The theorem says which finite
quotients occur: exactly those that come from `H`.
