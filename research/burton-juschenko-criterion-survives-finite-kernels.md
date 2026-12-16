---
rg: 2
id: burton-juschenko-criterion-survives-finite-kernels
kind: claim
title: A group that is nonsofic by the Burton--Juschenko criterion stays nonsofic after dividing by any finite normal subgroup
distinct_from:
  hyperlinear-nonsofic-group: that records Burton and Juschenko's examples; this is about quotients of every group to which their criterion applies.
  unlabelled-cayley-soficity-gives-finite-by-sofic: that says what a nonsofic group with finite normal subgroup and sofic quotient would refute; this shows that the criterion cannot produce one.
---

**The criterion** (Burton and Juschenko, https://arxiv.org/abs/2612.02968, Theorem B). Let `P` be a countable group with an infinite finitely generated subgroup `Gamma` with property (T). Let `a,b,c,j` be in the centre of `Gamma`, `abc = j`, `j` of order two. Let `Y,D` in `P` normalize `Gamma`, with
`Y a Y^(-1) = b`, `Y b Y^(-1) = c`, `Y c Y^(-1) = a`, `D a^2 D^(-1) = a`, `D b D^(-1) = b`. Then `P` is nonsofic.

**Statement.**

1. *(Bounded torsion is harmless.)* The conclusion stays true if the relations `Y c Y^(-1) = a` and `D b D^(-1) = b` are weakened to
   `Y c Y^(-1) = a t` and `D b D^(-1) = b u`,
   where `t,u` are elements of the centre of `Gamma` whose orders are powers of two.
2. *(Finite kernels.)* Let `P` satisfy the hypotheses of the criterion, let `G` be a group containing `P`, and let `N` be a finite normal subgroup of `G`. Then `G/N` is nonsofic.

**What it means.** A finitely generated nonsofic group `G` with a finite normal subgroup `N` and `G/N` sofic would answer Timar's Question 2 negatively (`unlabelled-cayley-soficity-gives-finite-by-sofic`). By item 2 no such `G` contains a group to which the criterion applies. The criterion looks like a
source of examples because its obstruction `j` has order two; but `j` has roots of every order `2^n` in the centre of `Gamma`, and one of them takes over the role of `j` in the quotient.

**What does not follow.** Nothing is said about possible nonsofic groups of other kinds. For instance, finite central extensions of Deligne type are known to be nonsofic only under stability assumptions (Gohla and Thom, https://arxiv.org/abs/2403.09582).

**Trust.** The proof uses the component and transport lemmas (Lemmas 2.1 and 2.2) of the cited preprint, which is not refereed. The list of finitely many elements and relations tested there is enlarged, and the last step of the proof, the count of element orders, is changed.

**Example.** For the paper's group `K = K_0(Z[1/2])/z(Z)` and `N = {1,j}`, conjugation by `diag(2,1,...,1)` doubles the corner entry and gives `K/N` isomorphic to `K`, in agreement with item 2.
