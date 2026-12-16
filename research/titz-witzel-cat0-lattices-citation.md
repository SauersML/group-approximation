---
rg: 2
id: titz-witzel-cat0-lattices-citation
kind: route
title: Import Titz Mite-Witzel Theorem A and Corollary B and derive freeness, torsion-freeness and the Brown identification
target: titz-witzel-simple-kazhdan-cat0-lattices-exist
requires: []
---

**Citation.**  T. Titz Mite and S. Witzel, *Non-residually finite
C2-tilde-lattices*, arXiv:2509.05054v2 (v2 of 2026-08-20; v1 September
2025), abstract, Theorem A, Corollary B, Proposition 4.3 and Appendix A
as displayed in the introduction, read from the PDF on 2026-08-22.
Corollary B is deduced there from their companion normal subgroup
theorem ([LW26, Theorem A] in their numbering; J. Lécureux and S. Witzel,
arXiv:2605.06163).  The earlier single
example is T. Titz Mite and S. Witzel, *A C2-tilde-lattice that is not
residually finite*, arXiv:2310.03662.  Property (T) is asserted in
Theorem A itself for the uniform lattices and passes to the finite-index
subgroups `Gamma^`.

**Derivations.**  `Gamma = pi_1(Y)` acts on the universal cover `X` by
deck transformations: freely, and cocompactly since `Y` is a finite
complex.  `X` is a connected non-positively curved chamber complex, so
by Cartan--Hadamard (their Theorem 2.1) it is CAT(0) and contractible.
A group acting freely and cocompactly on a contractible, locally finite,
finite-dimensional complex is of type `F`, hence torsion-free (finite
cohomological dimension) and finitely presented, and satisfies

```text
H^k(Gamma, Z Gamma) = H^k_c(X)                                      (TW1)
```

(Brown, *Cohomology of Groups*, Ch. VIII: cohomology with group-ring
coefficients of a group of type F equals the compactly supported
cohomology of any free cocompact contractible model).  All of this
passes to the finite-index subgroups `Gamma^` (free restriction of a
free action, cocompact by finite index, (T) and non-residual-finiteness
by finite index and simplicity respectively; an infinite simple group is
not residually finite).

**Presentations (added 2026-12-15).**  Section 4.1, Appendix A and the
introduction of arXiv:2509.05054v2 were read again for this part, in the
TeX source.

*Which groups.*  Proposition 4.3 presents `bar Gamma_1^2`, and Appendix A
presents `bar Gamma_i^3`.  By the introduction,
`bar Gamma_i^q = Gamma_i^q x| C_2` acts regularly on the special vertices
of `X_i^q`, and `Gamma_i^q` preserves types and is regular on the special
vertices of each type.  A generator `g_i` takes the base vertex `v` to a
neighbour of the other special type (their Lemma 4.2), so `g_i` is not
trivial.  All five lists contain relators `g_i^2` (`g_1^2` at `q = 2`,
`g_17^2` in all four lists at `q = 3`), so all five extensions have
torsion.  They are not simple, because `Gamma_i^q` is an infinite normal
subgroup of index 2.

*Numbers at `q = 3`.*  The common list in Appendix A has 17 relations, and
the four lists that follow have 63, 64, 64 and 61.  That makes 80, 81, 81
and 78, of which 54 have length 4 in each case.  The number 64 is the one
in the introduction.

*What was checked.*  The referee compared the printed relations with the
complexes, by computer: Appendix A with the four complexes `Y_i^3`, taken
from the TeX source (recorded in the review of this route), and Proposition
4.3 with `Y_1^2`, whose triangles were read from their Figure 4 (recorded in
the review of `simple-titz-witzel-cstar-fail-llp-proof`).  In each case the relations of
length 4 are apartments in links of the vertices `u_j` and, with the
relations of length 2, generate all such apartments.  By Lemma 4.2 of the
paper the lists therefore present the extensions.

*Indices at `q = 3`.*  The introduction gives
`[Gamma_i^3 : Gamma^_i^3] = 4, 4, 8, 8`.  With the index 2 of `Gamma_i^3`
in `bar Gamma_i^3` this makes 8, 8, 16, 16.

*Corollary 4.4.*  It is obtained in the paper from Proposition 4.3 by the
Reidemeister--Schreier procedure for the index-two subgroup `Gamma_1^2`,
with `h_i = g_1 g_i`.  Take the transversal `{1, g_1}`, which is allowed
since `g_1` is not in `Gamma_1^2`.  Let `i -> i'` be the involution of
`{1, ..., 15}` with `g_i g_i' = 1`: it exchanges 3 and 6, 5 and 8, 7 and
9, 12 and 14, and fixes the other indices.  The subgroup has the
generators `h_i` and `a_i = g_i g_1^-1`, with `a_1 = 1`.  The relations of
length 2 say that `a_i = h_i'^-1` and `h_1 = 1`.  Each relation
`g_a g_b g_c g_d` of length 4 gives two relators,

```text
h_a'^-1 h_b h_c'^-1 h_d       and       h_a h_b'^-1 h_c h_d'^-1,     h_1 = 1.
```

So the 13 relations of length 4 give 26 relators in `h_2, ..., h_15`, and
these present `Gamma_1^2`.  The relation `g_1 g_7 g_8 g_2` gives
`h_7 h_5^-1 h_2`, which is the seventh relator in the printed list, and
`h_9^-1 h_8 h_2^-1`.  In place of the latter the printed list has
`h_9^-1 h_7 h_3^-1` a second time, which comes from `g_1 g_7 g_7 g_6` and
is already the sixth relator.  The other 25 printed relators agree, up to
cyclic permutation, with 25 of the 26; the script
`research/artifacts/tree-lattices/titz_witzel_cor44_check.py` makes the
comparison from the TeX source.  This is why we call the eighth relator a
likely misprint.
