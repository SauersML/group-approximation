---
rg: 2
id: one-set-paradox-in-every-nonamenable-group
kind: claim
title: Every nonamenable group has a subset A with cov(A) < pack(A) < infinity, fewer translates to cover the group than pairwise disjoint ones (Protasov's Problem 4)
distinct_from:
  positive-l2-betti-gives-one-set-paradox: that proves it for groups with a free subgroup of rank 2 and for finitely generated groups with positive first L2-Betti number and cyclic subgroups of unbounded order; this asks it for all nonamenable groups.
  two-translates-three-disjoint-iff-free-subgroup: that settles the smallest case, two covering and three disjoint translates; this allows any finite numbers.
  marker-routed-paradoxical-transport-must-collide: that shows that a local rule which moves markers without collisions lives on subshifts without invariant measures; this asks for one very simple family of such subshifts over every nonamenable group.
---

**OPEN.** For A ⊆ G let cov(A) be the least number of right translates of A that cover G, and pack(A) the supremum of the numbers of pairwise disjoint right translates. The claim is: *every nonamenable group G has a subset A with cov(A) < pack(A) < ∞.*

**The printed question.** Protasov, *Packings and coverings of groups: some results and open problems*, Mat. Stud. 33 (2010), 115–119 ([pdf](http://matstud.org.ua/texts/2010/33_2/115-119.pdf)), Problem 4: "Is a group G amenable provided that pack(S) ⩽ cov(S) for every subset S of G with finite pack(S)?" (He uses left translates; inversion exchanges the two.) It makes no difference if pack(A) = ∞ is allowed: a set with cov(A) < pack(A) can be changed into one with cov(A) < pack(A) < ∞ (`positive-l2-betti-gives-one-set-paradox`, item 2). We found no answer in web searches on 2026-12-16.

**Why it is a natural question.** In an amenable group pack(A) ≤ cov(A) whenever cov(A) is finite. So a positive answer would be a new description of amenability, "Tarski's theorem with one piece": *a group is amenable if and only if no subset has more disjoint copies than are needed to cover.* Tarski's theorem itself allows several pieces, each moved by its own elements.

**Equivalent form.** For finite sets D, K ⊂ G let X(D,K) be the compact space of all A ⊆ G for which the translates Ad (d ∈ D) are pairwise disjoint and AK = G. It is a subshift of finite type. The question is whether X(D,K) is nonempty for some D, K with |K| < |D|.

**A neighbour.** If pack(A) > cov(A) = k, one can cut G into k disjoint pieces of translates of A, each with more than k disjoint translates. Whether the absence of such partitions forces amenability is asked in [arXiv:1303.4612](https://arxiv.org/abs/1303.4612), Problem 10.11.

**Known.**
- Yes for every group with a free subgroup of rank 2, and yes for every finitely generated residually finite group with positive first L²-Betti number, among them torsion groups (`positive-l2-betti-gives-one-set-paradox`).
- cov(A) = 2 < 3 ≤ pack(A) is possible only in groups with a free subgroup of rank 2, and then pack(A) = ∞ (`two-translates-three-disjoint-iff-free-subgroup`).
- The property passes from a subgroup to the whole group (take the union of the sets rA, r in a set of representatives of the left cosets, and then make the packing number finite) and from a quotient to the group (take the preimage).

**First cases to try.** Free Burnside groups of large odd exponent; nonamenable groups of piecewise projective homeomorphisms without free subgroups; nonamenable torsion-free groups all of whose proper subgroups are cyclic.

## Attempts

**1. Matching with cosets of a cyclic subgroup (2026-12-16).** Fix a cyclic subgroup H of order q and a finite set Y. If |EYH/H| ≥ |E|/r for all finite E ⊂ G, with r fixed and |Y| small compared with q^(1/r), the criterion in `positive-l2-betti-gives-one-set-paradox` gives the set A. *Where it stops:* nonamenability gives sets S with |ES| ≥ t|E|, but the bounds we know give this only with |S| much larger than t. The spectral bound for the pair (Y, H) gives at best |EYH/H| ≥ |Y||E|/q, since the operator "convolve with Y, then average over H" has norm at least |Y|^(−1/2). That is too weak by a power of q. For H normal the inequality is false for every fixed r and Y once q is large, as E = H shows. *What would revive it:* one infinite cyclic subgroup H and one finite set Y in a nonamenable group with β(G) = 0 and no free subgroups, for which |EYH/H| ≥ c|E| holds with some c > 0.

**2. Random sets (2026-12-16).** The local lemma and independent transversals (Haxell's theorem) give thin sets that meet all translates of a finite set. *Where it stops:* a construction that is invariant in distribution can never give |K| < |D|, because then an invariant probability measure would live on X(D,K). One can first use nonamenability to give every g its own private set of d candidates in gK⁻¹, and then choose an independent transversal. But the private sets force d ≤ |K|, the conflict graph has degree at least |D| − 1, and Haxell's theorem needs d to be at least twice the degree, so d ≥ 2(|D| − 1). So this again gives |K| ≥ |D| when |D| ≥ 2. *What would revive it:* a conflict graph that is a union of complete graphs, as for D = H a subgroup; this is attempt 1.

The two notes were read by the referee ga-actions-ref-20, who found them sound after small corrections.
