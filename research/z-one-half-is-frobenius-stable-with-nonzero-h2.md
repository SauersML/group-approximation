---
rg: 2
id: z-one-half-is-frobenius-stable-with-nonzero-h2
kind: claim
title: The residually finite abelian group Z[1/2] is stable in every bi-invariant metric on unitary groups, and has nonzero second cohomology in a unitary representation without invariant vectors
distinct_from:
  rf-frobenius-stable-kazhdan-group-without-t2: that is a finitely presented group with property (T) and uses the theorem of Bader--Lubotzky--Sauer--Weinberger; this is an elementary example that is not finitely generated and does not have (T).
---
**First of all: with degree one included, the integers already answer Question E.** Question E of F. Fournier-Facio,
arXiv:2512.09180v2, asks for a (finitely presented) residually finite Frobenius stable group that does not have `(T_2)`.
In the definition of Bader and Sauer (arXiv:2308.06517, Definition 1.1) `(T_2)` asks that the cohomology in degrees 1 and 2
vanishes for unitary representations without invariant vectors. So it implies Kazhdan's property (T). The group `Z` is finitely
presented, residually finite and free, hence Frobenius stable, and it does not have (T). In this reading the question has
that easy answer. This page is about the harder reading, in which the cohomology in degree 2 itself must not vanish.

**Statement.** Let `A = Z[1/2]` as an additive group.

1. `A` is residually finite.
2. Let `d_n` be a bi-invariant metric on `U(m_n)` for each `n`. Every sequence of maps
   `phi_n : A -> U(m_n)` with `d_n(phi_n(x+y), phi_n(x) phi_n(y)) -> 0` for all `x, y` is
   pointwise close to a sequence of homomorphisms. In particular `A` is Frobenius stable.
3. There is a unitary representation `V` of `A` on a separable Hilbert space such that
   `V^A = 0` and `H^2(A; V)` is not zero. Here `H^2` is ordinary (not reduced) cohomology.

So a residually finite Frobenius stable group can have nonzero second cohomology in a unitary
representation without invariant vectors.

**Relation to the printed question.** In the harder reading the group `A` answers only the version of
Question E without "finitely presented", since it is not finitely generated. It fails `(T_2)` in degree 2 and not
only in degree 1. The finitely presented answer with (T) is
`rf-frobenius-stable-kazhdan-group-without-t2`. We found no earlier answer in arXiv, Semantic
Scholar, OpenAlex and web searches on 2026-12-15.

**In Lean.** The statement is checked by Lean: `dyadic_frobeniusStable_with_nonzero_second_cohomology` in
`GroupApproximation/Stability/DyadicFrobeniusStable.lean` for items 1 and 3 and the Frobenius metric, and
`isStable_unitary_of_biinvariant` in the same file for all bi-invariant metrics in item 2. It uses no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound` (commit 2a555609a, 2026-12-16).
An independent AI reader compared the Lean statement with this page and with the printed question. No human has read it.
