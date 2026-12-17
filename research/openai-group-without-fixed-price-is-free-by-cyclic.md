---
rg: 2
id: openai-group-without-fixed-price-is-free-by-cyclic
kind: claim
title: "OpenAI's group without fixed price is an extension of a free group of rank 199 by Z, so a cyclic extension of a finitely generated free group need not have fixed price one"
distinct_from:
  usual-cost-rules-fail-together-with-fixed-price: item 6 there uses another map of the same group to Z, whose kernel is not finitely generated; here the kernel is free of rank 199.
  fpbs-rank-100-amalgam-has-no-fixed-price: that is the theorem of OpenAI on the group itself; this is about its structure, and about what follows for extensions by Z.
---

**Status.** Proved in `openai-group-without-fixed-price-is-free-by-cyclic-proof`, given the theorem of OpenAI, [*A group without fixed price*](https://github.com/openai/math/tree/main/preprints/A-group-without-fixed-price-October-5-2026), 5 October 2026 (not refereed). Written by an AI agent and read by another one, who had found the same kernel independently.

**In plain words.** The cost of an action says how many connections per point are needed to join all points of every orbit. OpenAI found a group for which this number depends on the action. The same group can be built in a simple way: take a free group with 199 generators and add one element that acts on it by an automorphism. So this construction, which also gives the groups of many 3-manifolds, does not by itself fix the cost.

## Statement

Let `A` be the free group on `a, b_1, ..., b_99`, let `w = a b_1 a b_2 a ... b_99 a` (with 100 letters `a`), `J = <b_1, ..., b_99, w>` and `Γ = A *_J (J x <t>)`, the group of OpenAI. Let `ψ : Γ -> Z` be the homomorphism with `ψ(a) = ψ(t) = 1` and `ψ(b_i) = 0`.

1. The kernel `F` of `ψ` is free of rank 199, on `b_1, ..., b_99` and `c_k = t^k a t^(-k-1)`, `0 ≤ k ≤ 99`. So `Γ = F ⋊ <t>`.
2. The automorphism of `F` given by conjugation with `t` has infinite order in `Out(F)`.
3. Every free measure-preserving action of `F` on a probability space has cost 199, but `Γ` does not have fixed price one.

**What this decides.** `fpbs-bounded-cost-outer-cyclic-extension-price-one` and `fpbs-normal-subgroup-bounded-cost-fixed-price-one` are false also for finitely generated `N`, even for free `N`.

**What stays open.** The same for the group `N` of a closed surface. This includes the groups of closed hyperbolic 3-manifolds, up to finite index: `fpbs-hyperbolic-3-manifold-groups-fixed-price-one`.

## Credits

The group and its cost are due to OpenAI. That it is an extension of a free group of finite rank by `Z`, with this same map `ψ`, is a remark of D. Goel, *Hyperbolic groups break Abért-Nikolov's (2012) cost multiplicativity at every index*, preprint, 13 December 2026, https://doi.org/10.5281/zenodo.25185506, page 1; the rank 199, the calculation and the outer order are written out here. Theorem A of this preprint says much more: for every `L > 1` there is a torsion-free hyperbolic group `F_r ⋊ Z` with `r` finite whose free actions have exactly the costs in an interval `[1, c]` with `c > L`. We read that statement and did not check its proof; nothing here uses it.

## Attempts

There were none; the proof is a direct calculation. For surface groups in place of `F` it says nothing: the relation that removes one generator at a time has no counterpart there that we know of.
