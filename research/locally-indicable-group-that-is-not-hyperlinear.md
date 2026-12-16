---
rg: 2
id: locally-indicable-group-that-is-not-hyperlinear
kind: claim
title: There is a countable locally indicable group that is not hyperlinear
distinct_from:
  left-orderable-group-that-is-not-hyperlinear: that group contains a nontrivial finitely generated perfect subgroup, so it is not locally indicable; this one is locally indicable, which is a stronger property than left-orderable.
---

**Theorem.** There is a countable group G₀ that is not hyperlinear and in which every nontrivial finitely generated subgroup maps onto ℤ. In particular G₀ is not sofic. Some finitely generated subgroup of G₀ has the same properties.

**In short.** Every nontrivial finitely generated subgroup of G₀ maps onto ℤ, G₀ has no torsion, and it acts faithfully on the real line by homeomorphisms that preserve the order; still, no matrices imitate it. The criterion used here can never give a bi-orderable group (reason below).

**What it says.** A group is *locally indicable* if each of its nontrivial finitely generated subgroups has a homomorphism onto ℤ. Such a group can be ordered from the left, and by a theorem of Higman its group rings over fields have no zero divisors. So strong finiteness of this kind, a map onto ℤ at every finite stage, does not make a group approximable by matrices. The left-orderable example before it contains a nontrivial finitely generated perfect subgroup, and its proof uses that; a locally indicable group has no such subgroup.

**How it is proved.** The criterion `nonhyperlinear-by-copies-of-a-perfect-group` uses a finitely generated perfect group A that contains many commuting copies of itself. It is enough that A lies in the commutator subgroup of a larger group P, not necessarily finitely generated, whose copies still lie in A. Such a pair A ≤ [P,P] is built from Thompson's group F. The group G₀ lies in an HNN extension, and a lemma on groups acting on trees shows that this extension is locally indicable.

**The next border: orders that are invariant from both sides.** Every bi-orderable group is locally indicable. The criterion can never apply to a bi-orderable group with c ≠ 1, for this reason. It needs an element σ whose square commutes with A and which moves A to a second copy that commutes with A. In a bi-ordered group, if σaσ⁻¹ > a, then conjugating by σ gives σ²aσ⁻² > σaσ⁻¹ > a, and the same with <. So if σ² commutes with a, then σ does. The second copy is A itself, and the relation z_o x = c x z_o with z_o = z, which commutes with x, gives c = 1. This does not show that bi-orderable groups are hyperlinear; whether they are, or are sofic, stays open here.

**Credit.** The criterion `nonhyperlinear-by-copies-of-a-perfect-group` and the idea of the lemma on trees are due to ga-cite-exist. For left orders in place of maps to ℤ, a lemma of the same shape is due to Antolín, Dicks and Šunić ([arXiv:1503.01736v1](https://arxiv.org/abs/1503.01736), abstract: a graph of groups whose edge groups are left relatively convex in the vertex groups). The simplest choice of the edge groups is due to the referee ga-actions-ref-23.

**Earlier work.** We have not searched the literature yet; one web search on 2026-12-16 (excerpts only) gave no locally indicable group that is known not to be sofic.
