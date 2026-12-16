---
rg: 2
id: titz-witzel-simple-kazhdan-cat0-lattices-exist
kind: claim
title: Torsion-free simple Kazhdan CAT(0) lattices on exotic C2-tilde buildings exist, with an explicit finite presentation at q = 2
distinct_from:
  simple-kazhdan-kac-moody-lattices-exist: those are the Caprace--Remy twin building lattices, NON-uniform, with torsion root subgroups and no cocompact CAT(0) model (km-lattices-admit-no-cocompact-npc-model); these are UNIFORM lattices on single exotic C2-tilde buildings, torsion-free, acting freely cocompactly — the cocompactness that unlocks every Brown-type cohomological shortcut the Kac--Moody family provably lacks.
  km-lattices-admit-no-cocompact-npc-model: that fence shows Kac--Moody lattices never admit cocompact CAT(0) models; this records the literature family that DOES: the first known simple CAT(0) groups with property (T).
---

**Literature fact (Titz Mite--Witzel, *Non-residually finite
C2-tilde-lattices*, arXiv:2509.05054v2, August 2026; introduction read
from the PDF on 2026-08-22).**  Theorem A (verbatim content): there are
five finite triangle complexes `Y_i^q` (`q = 2, 3`) whose universal
covers `X_i^q` are exotic buildings of type `C~_2` (thickness `q + 1`)
and whose fundamental groups `Gamma_i^q = pi_1(Y_i^q)` are NOT residually
finite; the finite residual `Gamma^_i^q = (Gamma_i^q)^(infinity)` has
FINITE INDEX; the buildings are pairwise non-isomorphic and the groups
pairwise not quasi-isometric; "Since the `Gamma_i^q` are uniform building
lattices they are CAT(0)-groups and have Kazhdan's property (T)."
Corollary B (verbatim content): the five groups `Gamma^_i^q` are "simple
CAT(0) groups that have property (T) and are not quasi-isometric to a
proper direct product" — the first known.  (Here `Gamma^` is the finite
residual, written with a check in the paper, where a hat means the full
automorphism group of the building.)  The construction wraps a
non-residually-finite lattice on a product of two trees (Radu's at `q = 2`,
the Janzen--Wise lattice at `q = 3`; such lattices were first studied by
Wise and by Burger--Mozes) inside an irreducible exotic building.

**Explicit presentations (corrected 2026-12-15; proofs in the citation
route).**  The presentations by geometric generators printed in the paper
belong to larger groups, the extensions
`bar Gamma_i^q = Gamma_i^q x| C_2` that act regularly on the special
vertices of the building:

- 15 generators and 24 relations of lengths 2 and 4 for `bar Gamma_1^2`
  (their Prop. 4.3);
- 40 generators for each `bar Gamma_i^3` (their Appendix A; at `q = 3` the
  extension is not unique, and this is the one chosen there), with 80, 81,
  81 and 78 relations of lengths 2 and 4 for `i = 1, 2, 3, 4` in the
  printed lists; the introduction says 64.  The referee compared
  these lists with the complexes `Y_i^3`: they present the extensions.

These extensions have torsion and are not simple.  An earlier version of
this file gave these numbers as if they were for the simple groups.

- At `q = 2`, `Gamma^_1^2 = Gamma_1^2`, and this simple group has the
  presentation of their Cor. 4.4, with 14 generators `h_2, ..., h_15` and
  26 relators, once a likely misprint in v2 is corrected: the eighth
  relator repeats the sixth, `h_9^-1 h_7 h_3^-1`, and should be
  `h_9^-1 h_8 h_2^-1`.
- At `q = 3` the paper prints no presentation of the simple groups
  `Gamma^_i^3`.  They have index 8, 8, 16, 16 in `bar Gamma_i^3`, so the
  Reidemeister--Schreier procedure gives finite presentations of them.

**Derived facts used downstream (proofs in the citation route).**  Each
`Gamma_i^q` acts FREELY and cocompactly on the contractible (CAT(0),
Cartan--Hadamard) 2-dimensional locally finite complex `X_i^q`, hence is
torsion-free of type `F` with `H^2(Gamma, Z Gamma) = H^2_c(X_i^q)`; the
same holds for the finite-index simple subgroups `Gamma^`.  So these are
finitely presented, torsion-free, simple, Kazhdan, non-residually-finite
CAT(0) groups with every cohomological handle available, unlike the
Kac--Moody candidates.  They were candidates for
`non-rf-kazhdan-group-with-llp-full-c-star-algebra`.  If one of two recent
preprints is right they are not, because they contain `F_2 x F_2`
(`simple-titz-witzel-full-cstar-algebras-fail-llp`).  The
fence-exclusion theorem `twin-lattices-exclude-known-llp-fences` applies
verbatim (single locally finite, complete CAT(0) polyhedral complex, proper
cocompact cellular action), and torsion-freeness closes even its char-p residual
risk: no infinite torsion module can embed at all.  That theorem concerns
some of the obstructions known when it was written, and says nothing about
the later one, `F_2 x F_2`.
