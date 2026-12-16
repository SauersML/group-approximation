---
rg: 2
id: fp-residually-finite-infinite-2-group-exists
kind: claim
title: There is an infinite finitely presented residually finite group in which every element has order a power of 2 (OpenAI)
distinct_from:
  there-is-a-finitely-presented-infinite-torsion-group: that asks for any finitely presented infinite torsion group; here the group is also residually finite and all orders are powers of 2.
---

**ESTABLISHED (literature import)** by `fp-residually-finite-infinite-2-group-exists-citation`. The result is OpenAI's, not ours.

There is an infinite, residually finite group with a finite presentation in which the order of every element is a power of 2. By the
abstract it can be taken as `G = ker(St_12(R) -> St_12(F_2))`, a subgroup of finite index in the Steinberg group `St_12(R)` of
`fp-infinite-torsion-group-via-openai`, where `R` is a finitely presented graded algebra over the field with two elements. The orders are
not bounded.

**What it gives us.**

- A finitely presented infinite torsion group can be imitated by finite groups in the strongest sense. So "finitely presented, infinite,
  torsion" is no obstruction to being residually finite, sofic or MF.
- Every finite quotient of `G` is a 2-group, so `G` is residually a finite 2-group. The word problem of `G` is solvable, as for every
  finitely presented residually finite group.
- `St_12(R)` has property (T), by Corollary 1.2 of the companion paper as quoted in `fp-infinite-torsion-group-via-openai`. So `G`
  has it too, and `G` is not amenable although it has no free subgroup: one group that is finitely presented, residually finite, torsion and not amenable.
- By Zelmanov no bound on the orders is possible in such a group.

**What it does not say.** Whether such a group can have type `F_infinity`, or whether there is one for an odd prime: the introduction does not treat either question.

Source: OpenAI, *An infinite finitely presented residually finite 2-group*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/An-infinite-finitely-presented-residually-finite-2-group-October-5-2026
