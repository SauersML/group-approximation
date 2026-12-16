---
rg: 2
id: bs12-has-no-fd-h2-but-is-not-frobenius-stable
kind: claim
title: The Baumslag--Solitar group BS(1,2) has zero second cohomology in every finite-dimensional unitary representation, but it is not Frobenius stable
distinct_from:
  frobenius-stability-forces-degree-two-gap: that is the general necessary condition; this is an example in which each single vanishing holds and the uniform bound fails.
  rf-frobenius-stable-group-not-virtually-t2: that group also has vanishing for all finite-dimensional unitary coefficients, and it is stable.
---
**Statement.** Let `B = BS(1,2) = < a, t | t a t^(-1) = a^2 >`. Then:

1. `H^2(B; V) = 0` for every finite-dimensional unitary representation `V` of `B`.
2. `B` is not Frobenius stable: there are unitary matrices `a_n, t_n` of the same size with
   `||t_n a_n t_n^(-1) - a_n^2|| -> 0` in the unnormalized Frobenius norm, that stay at a distance
   bounded below from all pairs of unitary matrices of that size satisfying the relation exactly.

`B` is residually finite, amenable and has cohomological dimension 2. In the abelianization the relator is
`-a`, so `H_2(B; Z) = 0`, `H_1(B; Z) = Z` and `H^2(B; Z) = 0`. So the known obstructions that come from integral or rational second cohomology do not apply.

**What it shows.** Vanishing of second cohomology in each finite-dimensional unitary representation
does not give Frobenius stability, even for residually finite groups. One needs at least a bound that
is uniform over all of them (`frobenius-stability-forces-degree-two-gap`).

**No conflict with `contracted-subgroups-give-frobenius-stability`.** In `B` the letter `t^(-1)` contracts `Z[1/2]`, but
that theorem does not apply. It needs a subgroup `H` with property (T) (hypothesis 1) whose conjugates generate the group
(hypothesis 5). `B` is amenable and torsion-free, so its only subgroup with property (T) is trivial. The same holds for
every `BS(1,m)` with `m` not 0.

**Limits.** The proof given here is not explicit: the matrices in 2 come from the general theorem. A referee found
explicit ones; they are in section C of the review of the route. For the operator norm, M. Dadarlat,
arXiv:2007.12655 (2020), lists the stability of the remaining Baumslag--Solitar groups, `BS(1,2)` among them, as
unknown; nothing is claimed about that norm here.
In print, De Chiffre--Glebsky--Lubotzky--Thom, arXiv:1711.10238, show that `BS(2,3)` is not Frobenius
stable. We found no statement about `BS(1,2)` and this norm in arXiv and web searches on 2026-12-15.
