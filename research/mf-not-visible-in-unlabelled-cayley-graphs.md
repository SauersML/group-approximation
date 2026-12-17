---
rg: 2
id: mf-not-visible-in-unlabelled-cayley-graphs
kind: claim
title: "Two finitely presented sofic groups have the same unlabelled Cayley graph, and exactly one of them is MF"
distinct_from:
  soficity-not-visible-in-unlabelled-cayley-graphs: "That pair differs by a finite central kernel, it is about soficity, and it needs a preprint of Thom. Here both groups are sofic, the property is MF, and no preprint is used."
  symmetric-double-weak-mf: "Its finite-lamp version gives the MF half for the untwisted group, with another proof. Here the twisted partner is not MF and has the same Cayley graph."
  wreath-sofic-not-mf: "There the lamps commute, and one group is sofic and not MF. Here the lamps are free, so that the untwisted group is MF; only the twist kills MF."
---

**Definition.** A countable group is *MF* if it embeds in the unitary group of some algebra `prod_n M_(d_n)(C) / directsum_n M_(d_n)(C)`, that is, bounded sequences of matrices modulo sequences whose operator norm tends to `0` (Carrion, Dadarlat and Eckhardt, https://arxiv.org/abs/1210.4050, Definition 2.7; Shulman, https://arxiv.org/abs/2603.13564, Definition 3; they fix the sizes `d_n` in different ways, which gives the same groups).

**In plain words.** A group is *MF* if it can be imitated by finite matrices whose mistakes are small in the operator norm. Can one see this in the network of steps of the group, without labels? No. There are two groups with exactly the same network. Both can be imitated by permutations of finite sets. Only one of them can be imitated by matrices in the operator norm.

**The two groups.** Let `t` be multiplication by 2 and

`V = Z[1/2]^3 x| (SL_3(Z) x <t>)`,   `P = Z^3 x| SL_3(Z) < V`,   `A = (Z/2)^3 x Z/2`.

Let `P` act on `A` through a finite quotient: a translation `v` in `Z^3` maps `(a,s)` to `(a, s + <v,a>)`, and `g` in `SL_3(Z)` maps `(a,s)` to `(g^(-T) a, s)`. Put

`E_1 = V *_P (P x A)`   and   `E_2 = V *_P (A x| P)`.

In `E_1` the group `P` commutes with `A`; in `E_2` it acts on `A` as described. Let `c = (0,1)` in `A`; it commutes with `P` in both groups.

**Theorem.**

1. `E_1` and `E_2` are finitely presented and sofic, and for suitable finite generating sets their unlabelled Cayley graphs are isomorphic.
2. `E_1` is MF.
3. Every homomorphism from `E_2` to the unitary group of an algebra `prod_n M_(d_n)(C) / directsum_n M_(d_n)(C)` maps `c` to `1`. So `E_2` is not MF.

**So** MF is not visible in unlabelled Cayley graphs, and it is not invariant under quasi-isometry, not even for finitely presented sofic groups. Both groups act simply transitively on the vertices of the same locally finite graph, so they are uniform lattices in its automorphism group. So MF is not shared by all uniform lattices in one and the same locally compact group, and it is not invariant under measure equivalence.

**Other meanings of the word.** There are stronger properties: that the full group C*-algebra, or the reduced one, embeds in an algebra as above. Some authors call a group MF only if matrices approximate the norm of the reduced algebra and also its trace (Schafhauser, https://arxiv.org/abs/2306.02498, Definition 1.1). `E_2` has none of these properties, by part 3. For the full algebra `E_1` fails too: `C^*(V)` is not a finite C*-algebra, that is, it contains an isometry that is not unitary (Eckhardt's Theorem 3.1, cited below), and it lies in `C^*(E_1)`. For the reduced algebra, with or without the trace, we do not know whether `E_1` has the property.

**The largest MF quotient of `E_2`** is `E_2/<<c>>`: this quotient is `V *_P ((Z/2)^3 x| P)`, and it is MF.

**Why the network does not see the twist.** At every place of `V/P` there hangs one copy of `A`, and all copies are free from each other. The network shows at each vertex a cluster of 16 points, the coset of a copy of `A`. Whoever walks with `P` around such a cluster turns it in `E_2` and does not turn it in `E_1`. But the turn is only a matter of the names of the 16 points.

**Why matrices see it.** In `E_2`, a certain corner of `A` is fixed by the smaller group `t P t^(-1)`, but moved by `P`. In a matrix algebra `P` and `t P t^(-1)` have equally many fixed vectors, because they are conjugate. One set of fixed vectors contains the other, so they are equal. So the corner must be fixed by `P` too, and hence it is zero. To use this for matrices that make small mistakes one needs a spectral gap for `P`, and `P` has Kazhdan's property (T).

**What was known.** The mechanism "a group and a smaller conjugate of it have the same fixed vectors" is step (3.3) of the proof. It is Theorem 3.1 of C. Eckhardt, https://arxiv.org/abs/2608.28772, with this group `P` as Example 3.2, and Theorem 4.3 there gives groups that are not MF. Step (3.2), conjugation on matrices with the Hilbert-Schmidt norm, is also the method of his proof of Theorem 4.3. It is also used on many pages here, for instance in `wreath-sofic-not-mf`. That a twisted amalgam of this kind is not MF is `sign-free-compression-amalgam`, for the lamps `(Z/2)^(P/tPt^(-1))` permuted by `P`; part 3 is a variant of it. A smaller pair with the same graph, in which one group is a central extension of an MF group by a group of order two, is in `mf-passes-down-but-not-up-along-finite-kernels`. F. Fournier-Facio, in the appendix to https://arxiv.org/abs/2610.09524, Theorem A.8, treats semidirect products `A x| G` with a countable Boolean group `A`: if `P` in `G` has property (T), `t P t^(-1)` is a proper subgroup of `P`, and the two have different fixed points in `A`, then `A x| G` is not MF. There all of `G` acts on `A`. In `E_2` only `P` acts on `A`, and the conjugates of `A` are free from each other. Also, in our `A` the groups `P` and `t P t^(-1)` have the same fixed points, only `1` and `c`; the difference shows only in the characters of `A`. Similar criteria are in the manuscript of this repository, "Non-MF groups" (`non_mf_groups_exist.tex`, public since 13 August 2026, at first with another example; so is a complete Lean proof that groups exist that are not MF, and a Lean proof was registered at Palomar on 24 August 2026), credited there (p. 25). That free lamps are compatible with MF is `free-generalized-wreath-over-residually-finite-group-is-mf`. What we add is the twist by a finite quotient of `P`, which the Cayley graph does not see. The title index of this repository and about five short web searches on 16 December 2026 gave no earlier pair of this kind; no priority is claimed. A. Timar asked the corresponding question for soficity (https://arxiv.org/abs/1103.4968, Question 2: if a Cayley graph of a group is approximable by finite graphs, is the group sofic?); our pair does not answer it, since both groups are sofic. For MF we found no printed question.

**Open.** Are there two groups with the same unlabelled Cayley graph of which exactly one is hyperlinear? What we tried, and a pair under a hypothesis of stability, is on `hyperlinearity-not-visible-in-unlabelled-cayley-graphs`. (Thom's preprint https://arxiv.org/abs/2612.24298 announces a proof by A. Dogon that the Deligne extension of `Sp(16,Z)`, with infinite cyclic kernel, is not hyperlinear. Then its quotient `E` with central kernel `Z/m` is not hyperlinear for some `m`, and `E` and `Sp(16,Z) x Z/m` are such a pair.) Is there a pair of torsion-free groups, or of hyperbolic groups, that are quasi-isometric and of which only one is MF? Our proof needs elements of finite order in `A` and the conjugation by `t`, so it says nothing about these.

**Status.** Written proof by an AI agent, checked by one AI reader; the definition in the statement, the remarks on other meanings and on lattices, the references and missing words were added after the review, as it proposed. A second AI reader read these additions, and its corrections are included. No human expert and no proof assistant has checked it.
