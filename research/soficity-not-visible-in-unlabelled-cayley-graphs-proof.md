---
rg: 2
id: soficity-not-visible-in-unlabelled-cayley-graphs-proof
kind: route
title: Forget the central extension in Thom's nonsofic quotients of Deligne's group
target: soficity-not-visible-in-unlabelled-cayley-graphs
requires:
  - unlabelled-cayley-soficity-gives-finite-by-sofic
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
---

**The input** is item 2 of `thom-deligne-extensions-nonsofic-in-genus-at-least-5`. Thom, https://arxiv.org/abs/2612.24298, Remark after Corollary C: *for `g >= 5` and every `m >= 3`, the quotient `E_g/mZ` is also non-sofic*, where `Z` is the infinite cyclic kernel of `E_g -> Sp(2g,Z)`. Section 5.2 there also shows that `E_g/mZ` is finitely presented and has property (T).

**Item 1.** The image of the kernel in `G = E_g/mC` is a central subgroup `N` of order `m`, and `G/N = Sp(2g,Z)`. By the statement of `unlabelled-cayley-soficity-gives-finite-by-sofic`, `G` and `Sp(2g,Z) x N` have isomorphic unlabelled Cayley graphs for suitable finite generating sets. `G' = Sp(2g,Z) x Z/m` is residually finite, finitely presented, and has property (T), since `Sp(2g,Z)` has these properties and `Z/m` is finite.

**Item 2.** `G'` is residually finite, so its Cayley graph is a limit of Cayley graphs of finite quotients of `G'`, for the images of the generating set. The Cayley graph of `G` in item 1 is the same unlabelled graph. Question 2 of Timar reads: *Suppose that a Cayley graph of a group Γ is approximable by a sequence of finite graphs. Is Γ then sofic?* Cayley graphs are unlabelled in that paper; labelled ones are called Cayley diagrams.

**Item 3.** A finitely generated group is quasi-isometric to each of its Cayley graphs, so `G` and `G'` are quasi-isometric. Let `X` be the common Cayley graph and `Aut(X)` its automorphism group with the topology of pointwise convergence, a locally compact second countable group in which vertex stabilizers are compact and open. `G` and `G'` act simply transitively on the vertices of `X`. So both embed in `Aut(X)` as discrete
subgroups, since they meet a vertex stabilizer trivially, and `Aut(X)` is the product of either group and a compact vertex stabilizer, so both are uniform lattices. Two lattices in the same locally compact second countable group are measure equivalent (Gromov; Furman, Ann. of Math. 150 (1999), 1059--1081). QED
