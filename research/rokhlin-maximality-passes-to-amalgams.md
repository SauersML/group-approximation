---
rg: 2
id: rokhlin-maximality-passes-to-amalgams
kind: claim
title: "An amalgam of two Rokhlin-maximal groups along an amenable subgroup is Rokhlin-maximal; the same holds for every graph of groups with amenable edge groups"
distinct_from:
  bernoulli-rokhlin-maximality-passes-to-subgroups: "That treats subgroups and overgroups of finite index. This treats amalgams, HNN extensions and graphs of groups."
  rokhlin-maximality-closed-under-local-embeddings: "That treats local embeddings, so unions and limits. An amalgam does not embed locally into its two parts."
  rokhlin-maximality-ascends-co-amenable-subgroups: "That goes up from one co-amenable subgroup. In an amalgam the two parts are in general not co-amenable."
  bernoulli-rokhlin-deficit-has-a-finitary-witness: "That says that a failure is a finite object. This uses such a witness and shows that gluing creates none."
  rokhlin-permanence-toolkit-certifies-only-sofic-groups: "That says that the operations known before lead from sofic groups only to sofic groups. This adds an operation, for which the same is true."
  loss-is-the-largest-knot: "That says what is lost when two finite p-groups are glued. This says that the entropy of coin tossing is never lost when the common subgroup is amenable."
---

**Slogan.** Entropy = vertices minus edges, and a tree has one vertex more than edges.

## The statement

Let `G` be a countable group. For a finite probability space `L` of Shannon entropy `h` let `L^G` be the Bernoulli shift, independent coins at the elements of `G`. The *Rokhlin entropy* of an ergodic action is the least Shannon entropy of a generating partition, as an infimum. For `L^G` it is at most `h`. B. Seward proved that for infinite `G` it is `min(h, s(G))`, where `s(G)` is the supremum of the finite Rokhlin entropies of free ergodic actions of `G`. We call `G` *Rokhlin-maximal* if `G` is finite or `s(G) = oo`; that is, coins over `G` cannot be written with less information than they have. This is the property of the earlier pages named above, for all alphabets at once.

All sofic groups are Rokhlin-maximal. No finite models are used below, except to see this.

**Theorem.** *Let `G_1` and `G_2` be Rokhlin-maximal groups with a common amenable subgroup `A`, finite or infinite. Then `G_1 *_A G_2` is Rokhlin-maximal.*

**Corollary.** *Rokhlin-maximal groups are closed under free products, under HNN extensions over amenable subgroups, and under all graphs of groups with amenable edge groups. They are also closed under direct products with sofic groups.*

The corollary uses three closure properties that were known here before: subgroups, increasing unions, and extensions with amenable quotient. The proof page contains short proofs of what is used, so it can be read alone. Quotients by finite normal subgroups are in `rokhlin-maximality-descends-along-finite-normal-quotients`.

**An entropy inequality.** Let `G = G_1 *_A G_2` with `G_1`, `G_2` Rokhlin-maximal and `A` amenable. For a finite partition `c` of `L^G` that depends on finitely many coins let `r_i(c)` be the Rokhlin entropy of the `G_i`-process of `c`, and `r_A(c)` the Kolmogorov-Sinai entropy of its `A`-process, all relative to one independent Bernoulli shift. *Then*

    r_1(c) + r_2(c) - r_A(c) >= h - H(l | c),

*where `l` is the coin at 1.* For free groups the left side is L. Bowen's formula for the f-invariant.

## What it says and what it does not

- *Where a failure must sit.* Suppose that a group acts on a tree with amenable edge stabilizers and is not Rokhlin-maximal. Then the stabilizer of some vertex is not Rokhlin-maximal.
- *No new group.* The same closure properties are known for sofic groups. So as long as no Rokhlin-maximal group is known that is not sofic, the theorem covers no group that soficity does not cover. For the operations known before see `rokhlin-permanence-toolkit-certifies-only-sofic-groups`.
- *Border.* The common subgroup has to be amenable: the proof needs the chain rule for the entropy of the edge group. For edge groups that are not amenable, and for direct products of two Rokhlin-maximal groups, nothing is claimed.

## Credit

Subgroups, overgroups of finite index, local embeddings, infinite co-amenable subgroups, finite normal quotients and the finite witness are on the earlier pages named above. Rokhlin entropy, the formula `min(h, s(G))` and subadditivity are due to B. Seward, *Krieger's finite generator theorem for actions of countable groups* I, II ([arXiv:1405.3604](https://arxiv.org/abs/1405.3604), [arXiv:1501.03367](https://arxiv.org/abs/1501.03367)), and A. Alpeev and B. Seward, III ([arXiv:1705.09707](https://arxiv.org/abs/1705.09707)). The statements that the proof uses were read in II and III. The formula for free groups, and that it goes down when a partition is refined by translates, is due to L. Bowen. Entropy inequalities for functions of independent coins on graphs are in E. Csoka, V. Harangi and B. Virag, *Entropy and expansion* ([arXiv:1811.09560](https://arxiv.org/abs/1811.09560), seen in excerpts). For sofic groups the closure under amalgams over amenable subgroups is due to G. Elek and E. Szabo and to L. Paunescu. The theorem was found twice, independently and within one hour, by the two authors of this page; the proof here is the shorter one. In about seven web searches, seen as excerpts, we found nothing on `s(G)` for free products or amalgams.
