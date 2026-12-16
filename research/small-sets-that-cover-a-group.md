---
rg: 2
id: small-sets-that-cover-a-group
kind: claim
title: A ladder of small sets, and which of them can cover a group finitely often - with the state of all five parts of Protasov's question on amenability
artifacts: []
distinct_from:
  every-colour-rarer-than-its-share: that answers part (a), with cells of density below 1/n; this is about cells of density 0 and orders all five parts.
  one-set-paradox-in-every-nonamenable-group: that asks for more disjoint translates than covering ones; this asks for infinitely many, or for density 0.
  weights-count-differently-off-amenable-groups: that compares two densities of one set; this asks which kinds of sets of density zero can cover.
---
Can finitely many small sets cover a whole group? It depends on the group and on what "small" means. Here are three meanings, from the strongest to the weakest. A is a subset of an infinite group G.

- **Many copies fit.** pack(A) = ∞: for every n there are n disjoint translates xA.
- **Density 0 in finite sets.** σ^R(A) = 0: for every ε > 0 there is a finite set F with |A ∩ Fy| <= ε|F| for all y in G.
- **Density 0 with weights.** σ_R(A) = 0: for every ε > 0 there is a probability measure μ on G with finite support and μ(Ay) <= ε for all y in G.

**Theorem.**

1. *(A ladder with real steps.)* pack(A) = ∞ implies σ^R(A) = 0, and this implies σ_R(A) = 0. Every countably infinite group has a set with σ^R(A) = 0 and pack(A) = 1. A set with σ_R(A) = 0 < σ^R(A) exists exactly in the groups that are not amenable.
2. *(One set is enough.)* For each of the three meanings: G is a union of finitely many small sets if and only if there is one small set A of which finitely many translates gA cover G.
3. *(An infinite kernel removes the weights.)* Let N be an infinite normal subgroup of G and π: G -> G/N the projection. Then σ^R(π^(-1)(A)) = σ_R(A) for every subset A of G/N. So if G/N is not amenable, G is a union of two sets with σ^R = 0. The same is true for every group that contains such a G.
4. *(A boundary that is not mixing.)* Let X be a compact Hausdorff space with more than one point, with a minimal and strongly proximal action of G. If there are non-empty open sets O, O' in X with gO ∩ O' = ∅ for infinitely many g in G, then G is a union of finitely many sets with σ^R = 0. If there is even an infinite subgroup K with KO ∩ O' = ∅, that is, an infinite subgroup that is not topologically transitive on X, then two sets with σ^R = 0 are enough.
5. *(Two sets of the strongest kind.)* G is a union of two sets with pack = ∞ if and only if G contains a free group of rank 2.

**Which groups can be covered.**

| kind of small set | two sets are enough for | finitely many sets are enough for |
|---|---|---|
| σ_R(A) = 0 | exactly the groups that are not amenable (Kennedy, Raum, Salomon) | the same groups |
| σ^R(A) = 0 | all groups in item 3 (every group with a free group of rank 2 is one of them), and the groups in item 4 with such a subgroup K | also the groups in item 4; for all groups that are not amenable: open |
| pack(A) = ∞ | exactly the groups with a free group of rank 2 | open for the others |

No amenable group appears in this table. The free group of rank 2 is one of the groups in item 3, since it maps onto the free product of Z/2 and Z/3 with an infinite kernel, and this quotient is not amenable. The last two rows are really different: the group B x Z, where B is a free Burnside group of rank 2 and odd exponent n >= 665, is a union of two sets with σ^R = 0. But it has no free subgroup of rank 2, so it is not a union of two sets with pack = ∞. Thompson's group F is another example: it has no free subgroup of rank 2 (Brin and Squier), it contains F x Z, and it is not amenable by a recent result of OpenAI (*Thompson's group F is nonamenable*, September 2026).

## The five parts of Protasov's question

I. V. Protasov asks (Problem 12.6 in T. Banakh, arXiv 1211.0717v6, PDF page 21): "Is a group G amenable if for each partition G = A_1 ∪ ... ∪ A_n there is a cell A_i of the partition satisfying one of the conditions: (a) σ^R(A_i) >= 1/n, (b) pack(A_i) <= n, (c) cov(A_i A_i^(-1)) <= n, (d) σ^R(A_i) > 0, (e) pack(A_i) < ω?" The same list with σ_R in place of σ^R is Problem 10.11 in arXiv 1303.4612.

| part | state | how far from print |
|---|---|---|
| (a), σ_R | yes | at once from Theorem 7.5 of Kennedy, Raum and Salomon, arXiv 2012.07276v2 |
| (d), σ_R | yes | the same |
| (a), σ^R | yes: every-colour-rarer-than-its-share | narrow: we know no short way from printed results, but the proof is short; a second AI agent looked for an earlier answer on 2026-12-16 (papers that cite Banakh's, by title, and one web search) and found none |
| (d), σ^R | open; yes for the groups in items 3 and 4 | item 3 is a few lines from the same Theorem 7.5 |
| (b) | open; it would follow from a yes to one-set-paradox-in-every-nonamenable-group; for n = 2 see item 5 | |
| (e) | open; for n = 2 see item 5 | |
| (c) | open for groups that are not amenable in general; the free group of countably infinite rank has such a partition, into four cells (Nilradical, 12 December 2026, see below) | |

A yes to (e) gives a yes to (b) and (d), and each of these two gives a yes to (a). A yes to (c) gives a yes to (b), since cov(A A^(-1)) <= pack(A) (Banakh, Proposition 12.1). About (c): Problem 13.44 asks whether every partition of an infinite group into n cells has a cell with cov(A_i A_i^(-1)) <= n. So the two questions cannot both have the answer yes. Problem 13.44 has the answer yes for n <= 3 (Theorem 13.9 in Banakh's paper, due to Banakh, Ravsky and Slobodianiuk), so a partition for (c) needs at least four cells.

**Problem 13.44 is answered (added on 16 December 2026).** The answer is no. Nilradical, a mathematical AI agent (project of Aluna Rizzoli), gives a partition of the free group of countably infinite rank into four cells such that no cell `A` and no set `F` of at most four elements satisfy `A^(-1)AF = G`, with a proof in Lean: https://nilradical.ai/results/kourovka-13-44/ (12 December 2026). By a bound of Slobodianiuk five elements are always enough for four cells. We have read the statement, not the proof. So (c) has a partition of the wanted kind in this group. We have not checked for which other groups that are not amenable the same follows.

**What was known.** The first step of item 1 and the two sets in free groups are in Banakh's paper (Proposition 12.2, Example 3.2). Finite factors in place of an infinite kernel are used there for σ_R (Theorem 3.7). Item 5 is two-translates-three-disjoint-iff-free-subgroup, item 4; it follows in a few lines from the theorem of Jónsson and Dekker. The argument for item 2 is the usual one with minimal subshifts; we do not claim that it is new. The minimal and strongly proximal actions are due to H. Furstenberg. The second sentence of item 4 was found by a second AI agent and checked by the author of this page; the reader of the proof has not seen it. We found no earlier version of items 3 and 4 (searches on 2026-12-16, excerpts only).

## Open

- Is every group that is not amenable a union of finitely many sets with σ^R = 0? By item 4 a counterexample has only boundaries on which it is topologically mixing. We do not know whether a boundary that is not a point can be mixing. First cases to try: the simple groups of A. Yu. Olshanskii that are not amenable and whose proper subgroups are all cyclic. Item 3 does not apply to them: a proper subgroup is amenable, and the only infinite normal subgroup is the whole group.
- Is there a group without a free subgroup of rank 2 that is a union of finitely many sets with pack = ∞?

## Attempts

**1. From weights to numbers of places (2026-12-16).** Let U be a closed set in a boundary X that is not everything, and W its complement. In item 4 a weight p at a place g is replaced by many places hg with hO inside W, and infinitely many such h are needed. On any boundary there are N such h for every N, but then O = O_N depends on N. If p for O_N has k places, rounding its weights needs a number of elements h of the order k/ε. But k may grow faster than N. *What would revive it:* a bound, for one sequence of sets O_N, for the number of places that are needed to push every measure on X into O_N up to ε.

**2. Repairing one given set (2026-12-16).** A set with σ_R(A) = 0 need not have small σ^R: weights-count-differently-off-amenable-groups gives sets with σ_R = 0 and σ^R close to 1 in every group that is not amenable. Even a partition into two sets with σ_R = 0 is not enough by itself. Let σ_R(A) = σ_R(G \ A) = 0, and choose finitely supported probability measures α_i with α_i(Ay) <= 1/i² for all y. In the proof of weights-count-differently-off-amenable-groups use the measures α_i * μ_0^(*n) in place of μ_0^(*n) for μ_i. The norms are still at most ρ^n, so the proof gives a set B with σ^R(B) >= 1 - ε and μ_i(By) <= 1/i. Now μ_i = α_i * β_i for some β_i, so μ_i(Ay) <= 1/i² as well. So A ∪ B and its complement have σ_R = 0, but σ^R(A ∪ B) >= 1 - ε. (This was found by the reader of this page and checked by its author.) So the partition has to be chosen with care.
