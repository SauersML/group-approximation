---
rg: 2
id: fg-hidden-parts-have-only-abelian-finite-quotients-proof
kind: route
title: The large group acts on a finite characteristic quotient through a finite group, in which the hidden subgroup must die
target: fg-hidden-parts-have-only-abelian-finite-quotients
requires:
  - rf-groups-that-are-whole-hidden-parts
  - sofic-radical-soficization
---

**1.** Let `N/L` be a finite quotient. As `N` is finitely generated, it has only finitely many subgroups of index `[N : L]`. Their intersection `C` is a characteristic subgroup of finite index in `N`, and `C <= L`. So `C` is normal in `G`, and `G` acts by conjugation on the finite group `N/C`. This is a homomorphism from `G` to the finite group `Aut(N/C)`. Finite groups are sofic, so it kills `N`. So `N` acts trivially on `N/C` by conjugation, that is, `N/C` is abelian. Hence `N/L` is abelian.

**2.** *Only if.* Let `N` be finitely generated and solvable, and `N = R(G)`. The group `N/N''` is finitely generated and metabelian, so it is residually finite (P. Hall, 1959). By 1 all its finite quotients are abelian, so it is abelian. So `N' = N''`. As `N` is solvable, `N' = 1`.
*If.* A finitely generated abelian group is residually finite, and it is a whole hidden part by `rf-groups-that-are-whole-hidden-parts`.

**3.** Let `J = H ∩ K`. A homomorphism from `G/J` to a sofic group gives one from `G`, so it kills `H/J`. And `(G/J)/(H/J) = G/H` is sofic (`sofic-radical-soficization`). So `R(G/J) = H/J`.

**The other form of the main question.** Let `R` be countable with trivial center. If `R = R(G)`, let `Q` be the group of automorphisms of `R` induced by conjugation in `G`. It contains `Inn(R)`, and `G -> Q` carries `R` onto `Inn(R)`. Conversely let `G -> Q` be a surjection with kernel `K` that carries `R(G)` onto `Inn(R)`. By 3 its image, which is isomorphic to `R`, is the whole hidden part of a quotient of `G`.
