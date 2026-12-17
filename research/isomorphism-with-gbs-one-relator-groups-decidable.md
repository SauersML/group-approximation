---
rg: 2
id: isomorphism-with-gbs-one-relator-groups-decidable
kind: claim
title: "There is an algorithm that decides, for two one-relator presentations of which the first gives a generalized Baumslag-Solitar group, whether the groups are isomorphic; and a torsion-free, not cyclic two-generator one-relator group with trivial centre is generalized Baumslag-Solitar exactly if a power of a is conjugated by t to a power of a, where t has exponent sum zero in the relator"
---

A *generalized Baumslag-Solitar group* (GBS group) is a finitely generated group that acts on a tree, without inversions, such that all stabilizers of vertices and edges are infinite cyclic. Examples are the groups `BS(m,n)` and the groups of torus knots.

**Theorem 1.** Let `G = ⟨a, t | r⟩` be torsion-free, not cyclic, with trivial centre, and let the sum of the exponents of `t` in `r` be 0. Then `G` is a GBS group if and only if `t a^j t⁻¹ = a^i` in `G` for some integers `i, j ≠ 0`. In this case `r` is conjugate to a word in `a` and `tat⁻¹`.

Every two-generator one-relator group has such a basis `a, t` of the free group. If the centre is not trivial and the group is not cyclic, it is always a GBS group (Pietrowski, 1974; again Kropholler, 1990).

**Theorem 2.** There is an algorithm with the following property. The input is two finite presentations with one relator each. It decides whether the first group is a GBS group, and if it is, whether the two groups are isomorphic.

Route: `isomorphism-with-gbs-one-relator-groups-decidable-proof`.

## Where this stands in the isomorphism problem

It is not known whether the isomorphism problem for one-relator groups is decidable. (Wikipedia, *One-relator group*, revision 1388796648 of 30 November 2026; survey of M. Linton and C.-F. Nyberg-Brodda, arXiv:2501.18306, Sections 1.8.2 and 2.8.3.) One fixes a class and asks for an algorithm that compares a group of the class with an arbitrary one-relator group. Known classes:

- groups with torsion (Dahmani and Guirardel, since these groups are hyperbolic);
- groups with nontrivial centre (Pietrowski);
- cyclically pinched groups (Rosenberger, 1994);
- groups with negative immersions (Linton, arXiv:2202.11324);
- groups without Baumslag-Solitar subgroups: O. Kharlampovich and A. Miasnikov (arXiv:2610.25305, Corollary 4.1), who use the theorem of OpenAI (September 2026) that these groups are hyperbolic.

Theorem 2 adds the GBS groups. **What is left** are two groups that both contain a Baumslag-Solitar subgroup and are in none of the classes above. (Some cyclically pinched groups contain such a subgroup and are not GBS groups, for example `⟨a, b, c | a² = [b,c]²⟩`.)

## What is ours and what is not

The proof is short and puts known results together. That the relation in Theorem 1 is sufficient is contained in Linton, arXiv:2211.04371, Proposition 3.18, and his Lemma 3.17 derives from the relation that `r` is conjugate to a word in `a` and `tat⁻¹`. Recognizing GBS groups among one-relator groups is close to A. Minasyan and M. Valiunas, arXiv:2404.15479, Proposition 6.1 and Remark 9.2; they decide with Howie's algorithm whether the group is a *unimodular* GBS group. The comparison of two GBS groups is a theorem of M. Clay and M. Forester. They report that G. Levitt solved the isomorphism problem for GBS groups with two generators; every one-relator GBS group that is not cyclic is of this kind. We add that every one-relator GBS group falls under their theorem, and the necessity in Theorem 1.

Searched on 16 December 2026: four web searches (mostly excerpts), the passages on this subject in the five arXiv papers named above and in arXiv:2612.13546, the titles of OpenAI's preprints, and this repository. We found no statement of Theorem 2.

## The next question

Let a one-relator group contain a Baumslag-Solitar subgroup without being a GBS group. Is there a canonical splitting, which one can compute, whose pieces are GBS groups and groups that are hyperbolic relative to cyclic or GBS subgroups? The general isomorphism problem for GBS groups is open (Ascari, Casals-Ruiz and Kazachkov, arXiv:2507.16482 and 2508.02306, decide cases), so one also needs to know which GBS groups can occur as pieces. For the whole group the answer is above: only those whose graph has at most one cycle.
