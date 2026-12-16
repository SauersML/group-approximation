---
rg: 2
id: amenable-centralizer-of-co-amenable-in-finite-cd
kind: claim
title: "In a group of finite rational cohomological dimension the centralizer of every co-amenable subgroup is amenable; so Belegradek's question on two commuting co-amenable subgroups is equivalent to Kropholler's question on amenable groups of finite cohomological dimension"
distinct_from:
  amenable-groups-of-finite-cd-are-virtually-solvable: that is the open question that P. Kropholler raised; here another printed question is shown to be equivalent to it, and nothing is said about its answer
---

A subgroup `K` of a group `G` is *co-amenable* if `G/K` has a `G`-invariant finitely additive probability measure. Two subgroups *commute* if every element of one commutes with every element of the other. `cd_Q` and `hd_Q` are the cohomological and the homological dimension over the rational numbers; `hd_Q <= cd_Q <= cd`.

**Theorem 1.** Let `K` be a co-amenable subgroup of `G` whose centralizer is not amenable. Then for every `r` the group `G` contains `r` non-amenable subgroups that commute with each other.

**Theorem 2.** Let `E_1, ..., E_r` be subgroups of `G` that commute with each other, and suppose that no `E_i` is locally finite modulo its centre. Then `hd_Q(G) >= r`.

A group that is locally finite modulo its centre is amenable. So the two theorems together give:

**Corollary 1.** *If `hd_Q(G)` is finite, the centralizer of every co-amenable subgroup of `G` is amenable. If moreover `G` contains two commuting co-amenable subgroups, then `G` is amenable.*

Route: `amenable-centralizer-of-co-amenable-in-finite-cd-pf`.

## The printed question

I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256, Question 11.9:

> Is there a group that contains two commuting co-amenable subgroups, has finite cohomological dimension, and is not virtually solvable?

The background is a theorem of P.-E. Caprace and N. Monod (arXiv:0901.1022, Corollary 2.2): if a group with two commuting co-amenable subgroups acts by isometries on a proper CAT(0) space, it fixes a point at infinity or preserves a flat. For amenable groups this was known before (M. Burger and V. Schroeder; S. Adams and W. Ballmann). Caprace and Monod give examples that are far from amenable. Belegradek asks for examples that can be groups of manifolds.

**Corollary 2.** *The question has the same answer as this one: is there an amenable group of finite cohomological dimension that is not virtually solvable?*

Indeed, by Corollary 1 a group as in the first question is amenable. Conversely, in an amenable group `G` the trivial subgroup and `G` itself are co-amenable, and they commute.

The second question is open. In print it is asked with the opposite sign: "Is every amenable group of finite cohomological dimension virtually solvable?" (D. Degrijse, arXiv:1609.07635, who says that P. Kropholler brought it to his attention); see `amenable-groups-of-finite-cd-are-virtually-solvable`. For elementary amenable groups the answer is known: those of finite cohomological dimension are virtually solvable (J. Hillman; J. Hillman and P. Linnell). So an example for Belegradek's question must be amenable and not elementary amenable. As far as we know, no such group of finite cohomological dimension has been found.

**For manifolds.** If `X` is a Hadamard manifold and `Γ` a discrete torsion-free group of isometries of `X`, then the cohomological dimension of `Γ` is at most the dimension of `X`. So if `Γ` has two commuting co-amenable subgroups, it is amenable. For such groups the theorem of Caprace and Monod does not go beyond the older one.

## Remarks

**Finite dimension is needed.** This is the example of Caprace and Monod. Let `B` be a group that is not amenable and let `G` be the restricted wreath product of `B` with `Z`. The sum of the copies of `B` with negative index and the sum of the copies with index `>= 0` commute, and both are co-amenable in `G` (N. Monod and S. Popa). Here `hd_Q(G)` is infinite, in agreement with Corollary 1.

**Linear groups.** *If `G` is a subgroup of `GL_d` over a field, the centralizer of every co-amenable subgroup of `G` is amenable*, without any condition on the dimension of `G`. For countable groups this follows from R. Tucker-Drob, arXiv:1407.7474, Theorem 13, i and xiii: if `c` commutes with `K`, then `gK -> gcg^{-1}` carries the mean on `G/K` to a conjugation-invariant mean on `G`; it is concentrated on the inner radical, which is normal and amenable, so `c` lies in it. At the end of the route there is a direct proof.

## What is old

- The first step of the proof of Theorem 1 is a classical fact: if a non-amenable group acts with an invariant mean, almost every stabilizer is not amenable. Tucker-Drob (Lemmas 4.1 and 4.2 there) uses it for several subgroups at once, and finds in the same way families of commuting non-amenable subgroups in certain inner amenable groups (Theorem 9 there).
- For a direct product `E_1 x ... x E_r` Theorem 2 follows from Degrijse's formula for `hd` of a product over a field (Lemma 2.2 there) and the fact, used in his Corollary 2.3, that `hd` is 0 only for locally finite groups. What is added here is that the groups may have elements of their centres in common.

New, as far as we know, are Theorem 1 as stated, Corollary 1 and Corollary 2. All of it is short, and an expert may know it.

## Status

The proof was written by AIs. One AI referee, who did not write the first version, read it twice; see `research-reviews/amenable-centralizer-of-co-amenable-in-finite-cd-pf.md`. The referee found the first version right, named older sources that we had missed, and proposed the short proof of Theorem 2 and the proof for linear groups that are used now. So for these two parts the referee is the author, and they were checked by the author of the first version. Lemma 1, Theorem 1, the corollaries and the citations were checked by the referee independently. No human expert has reviewed it, and it is not formalized.

**Searched** on 2026-12-16: this graph (titles), and by web search: commuting co-amenable subgroups and finite cohomological dimension, Belegradek's question, centralizers of co-amenable subgroups, invariant means and stabilizers, amenable groups of finite cohomological dimension, dimension of products of groups. We found no earlier answer. We did not have a full list of the papers that cite the survey.
