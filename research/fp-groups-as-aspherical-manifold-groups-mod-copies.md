---
rg: 2
id: fp-groups-as-aspherical-manifold-groups-mod-copies
kind: claim
title: "Every finitely presented group has the same finite quotients, and the same finite-dimensional linear representations, as the group of some closed aspherical 4-manifold"
distinct_from:
  closed-aspherical-n-manifold-generated-by-copies: that is the case of the trivial group, with four copies; here one kills copies and gets any finitely presented group one likes, and a sharper look at the same 4-manifold shows that one copy per relator is enough
  belegradek-osin-rips-construction: that gives a hyperbolic group over a given group; here the group on top is that of a closed aspherical manifold, which is not hyperbolic
---

**Statement.** Let `Gamma` be a finitely presented group, let `E` be a nontrivial group with a finite aspherical 2-complex, and let `n >= 4`.

1. There are a closed aspherical smooth `n`-manifold `M` and a homomorphism `q` from `pi_1(M)` onto `Gamma` whose kernel is the smallest normal subgroup that contains certain finitely many subgroups isomorphic to `E`. If `Gamma` has a presentation with `m >= 1` relators, none of them trivial in the free group, then `m` copies of `E` are enough. For `Gamma = 1` one copy is enough: **every nontrivial group with a finite aspherical 2-complex is a subgroup of the group of some closed aspherical `n`-manifold, and the only normal subgroup there that contains it is the whole group.**
2. For a suitable `E`, every homomorphism from `pi_1(M)` to a finite group, or to `GL_k(K)` for a field `K`, factors through `q`. So `pi_1(M)` and `Gamma` have the same finite quotients, the same profinite completion, and the same linear representations.
3. Given the preprint of Sandhu and Thom (arXiv:2610.24836), for another choice of `E` every homomorphism from `pi_1(M)` to a sofic group factors through `q`. This `M` has the property in part 2 too, since finite groups and finitely generated linear groups are sofic.

Route: `fp-groups-as-aspherical-manifold-groups-mod-copies-pf`.

*Part 2 from part 1.* Take for `E` one of the finitely presented torsion-free simple groups of M. Burger and S. Mozes (*Lattices in product of trees*, Publ. Math. IHES 92 (2000)); it acts freely and cocompactly on a product of two trees. An infinite finitely generated simple group has no nontrivial homomorphism to `GL_k(K)`, by Malcev. So the copies of `E` die in every such homomorphism, and with them the kernel of `q`. *Part 3 from part 1:* take the group `E` of Step 5 of the proof.

**In plain words.** The finite coverings of a space are its finite pictures. One could hope that a closed manifold whose universal covering is contractible is so special that its finite pictures follow some rule. They do not: whatever finite pictures a finitely presented group has, some closed aspherical 4-manifold has exactly the same.

**Consequences.**

- *No algorithm decides whether a closed aspherical 4-manifold, given by a triangulation, has a connected finite covering other than itself.* M. Bridson and H. Wilton proved this for finitely presented groups (*The triviality problem for profinite completions*, Invent. Math. 202 (2015), Theorem A), and the manifold `M` can be constructed by an algorithm from a presentation of `Gamma`. The same holds in every dimension `n >= 4`.
- *There is one closed aspherical 4-manifold for which no algorithm decides which loops lift to loops in all finite coverings.* Take for `Gamma` the group that Bridson and Wilton extract from the work of A. Slobodskoi (Section 2 there).
- *In part 2, dimension 4 is best possible.* Closed aspherical manifolds of dimension 1, 2 and 3 have infinite residually finite groups (J. Hempel and geometrization), so `Gamma = 1` is not possible there.
- *Example.* For `Gamma = Z`: a closed aspherical 4-manifold whose finite quotients are exactly the finite cyclic groups.

**What was known.** For hyperbolic groups in the place of manifolds this is the observation of I. Belegradek and D. Osin (*Rips construction and Kazhdan property (T)*, Groups Geom. Dyn. 2 (2008)): over every finitely presented group there is a hyperbolic group with the same finite-dimensional representations, if there is a nontrivial hyperbolic group without finite quotients. Bridson and Wilton (Theorem 9.6) derived that then no algorithm finds out whether a hyperbolic group has a nontrivial finite quotient. The hypothesis holds since September 2026 (`hyperbolic-group-without-finite-quotients`). The reflection group trick of M. W. Davis gives closed aspherical manifolds that retract onto a given group with a finite aspherical complex, but it adds finite quotients, since the group of the manifold maps onto a subgroup of finite index in an infinite Coxeter group.

**Status** (2026-12-16): read in full by two AI referees, one after the other, who did not write it: both "correct". The first found that one circle is enough where the first version killed two, which lowers the number of copies from `m + 1` to `m`, and proposed the exact text. The second read the pages after these changes and asked only for changes of wording. No human expert has reviewed it, and it is not formalized. It uses the construction of `closed-aspherical-n-manifold-generated-by-copies`, which two AI referees have read; both reviews give a wrong value for `H_1(P)` in a remark that the proof does not use.

**The idea.** Write `Gamma` as a free group with some loops killed, and kill each loop by gluing in a copy of `E`. This gives a group `H` with a finite aspherical 2-complex. The closed 4-manifold `P` of the earlier page contains four copies of `H`, which looks bad: there one would expect a free product, or something else that is large, after killing the copies of `E`. But already when one circle dies, the walls between the four copies become simply connected. What is left is four copies of the 4-manifold `V` of `H`, connected along so much of their boundary that their groups become one and the same.

**Searched** on 2026-12-16: this graph (index of titles: aspherical, manifold, profinite, algorithm, undecidable), and the web by four searches (closed aspherical manifolds with the profinite completion of a given finitely presented group; undecidability of finite coverings of closed aspherical manifolds; Kan--Thurston theorem and closed aspherical manifolds; the reflection group trick with a prescribed quotient). We found no earlier statement of this kind for manifolds. MathSciNet was not searched.
