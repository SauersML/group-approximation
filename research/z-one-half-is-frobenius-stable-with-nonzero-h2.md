---
rg: 2
id: z-one-half-is-frobenius-stable-with-nonzero-h2
kind: claim
title: The residually finite abelian group Z[1/2] is stable in every bi-invariant metric on unitary groups, and has nonzero second cohomology in a unitary representation without invariant vectors
distinct_from:
  rf-frobenius-stable-kazhdan-group-without-t2: that is a finitely presented group with property (T) and uses the theorem of Bader--Lubotzky--Sauer--Weinberger; this is an elementary example that is not finitely generated and does not have (T).
---
**Statement.** Let `A = Z[1/2]` as an additive group.

1. `A` is residually finite.
2. Let `d_n` be a bi-invariant metric on `U(m_n)` for each `n`. Every sequence of maps
   `phi_n : A -> U(m_n)` with `d_n(phi_n(x+y), phi_n(x) phi_n(y)) -> 0` for all `x, y` is
   pointwise close to a sequence of homomorphisms. In particular `A` is Frobenius stable.
3. There is a unitary representation `V` of `A` on a separable Hilbert space such that
   `V^A = 0` and `H^2(A; V)` is not zero. Here `H^2` is ordinary (not reduced) cohomology.

So a residually finite Frobenius stable group can have nonzero second cohomology in a unitary
representation without invariant vectors.

**Relation to a printed question.** F. Fournier-Facio, arXiv:2512.09180v2, Question E, asks for a
(finitely presented) residually finite Frobenius stable group that does not have `(T_2)`. The group
`A` answers only the version without "finitely presented", since it is not finitely generated. It
fails `(T_2)` in degree 2 and not only in degree 1. The finitely presented answer with (T) is
`rf-frobenius-stable-kazhdan-group-without-t2`. We found no earlier answer in arXiv, Semantic
Scholar, OpenAlex and web searches on 2026-12-15.
