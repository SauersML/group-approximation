---
rg: 2
id: non-rf-kazhdan-group-with-llp-full-c-star-algebra
kind: claim
title: Some non-residually-finite Kazhdan group has a full C*-algebra with the local lifting property
artifacts:
  - research/artifacts/lifting-program-2026-08-21.md
distinct_from:
  sl3-z-weakly-ucp-stable: that asks for stability of a residually finite lattice, to be consumed through an HNN extension; this asks for a LIFTING property of the full C*-algebra of a non-residually-finite Kazhdan group, consumed directly with no auxiliary construction.
  no-published-unconditional-codense-stable-host: that records that no published stable host with a co-dense Kazhdan subgroup exists; this is a different hypothesis type (LLP) on a different class (non-RF Kazhdan groups) and needs no subgroup structure at all.
---

**Update (2026-12-15).** Ioana (https://arxiv.org/abs/2611.36797) and, independently, Roydor (https://arxiv.org/abs/2611.31147), both unrefereed preprints, show that the full C*-algebra of every group containing `F_2 x F_2` fails the LLP (`f2xf2-full-cstar-algebra-fails-llp`). So a candidate must not contain `F_2 x F_2`. This excludes the second candidate below, the Deligne lattice, and Deligne's finite covers: in the universal cover of `Sp_4(R)` the two factors of `SL_2(Z) x SL_2(Z)` still have commuting preimages, and free subgroups lift. It also excludes the unit group of the binary Leavitt algebra (`leavitt-llp-permanence-fence`). The five simple Titz--Witzel groups contain `F_2 x F_2` too (`simple-titz-witzel-groups-contain-f2-x-f2`), given the preprints from which these groups come. So they are excluded as well, if one of the two LLP preprints is right (`simple-titz-witzel-full-cstar-algebras-fail-llp`). For the Kac--Moody candidates it is not recorded here whether they contain `F_2 x F_2`; that has to be checked first. The sentences below that say that no published mechanism reaches a candidate were written in August 2026. The claim stays open, and `non-hyperlinear-from-llp-non-rf-kazhdan` remains a valid implication.

OPEN CLAIM.  There is a finitely generated group `Gamma` with Kazhdan's
property (T), not residually finite, such that `C^*(Gamma)` has
Kirchberg's local lifting property.

By `llp-non-rf-kazhdan-group-is-non-hyperlinear` such a `Gamma` is not
hyperlinear, so this claim alone reaches the goal
(`non-hyperlinear-from-llp-non-rf-kazhdan`).  Its negation is equally
interesting: it says every non-residually-finite Kazhdan group fails LLP,
a sweeping extension of Ioana--Spaas--Wiersma.

## Attempts

- **Status in the literature (April 2026).**  Fournier-Facio--Willett
  arXiv:2603.18456v2 Question 1.9 asks for ANY infinite property (T) group
  (even relative (T) with respect to an infinite subgroup) with the
  (L)LP; none is known.  Their Remark 3.8: all known (L)LP failures have
  (relative) (T).  Their new (L)LP classes -- 3-manifold groups, limit
  groups, one-relator groups with torsion / negative immersions /
  nontrivial centre / small cancellation, chordal right-angled Artin
  groups, `BS(n,m)`, the Baumslag--Gersten group -- are all a-T-menable
  (their discussion after Question 1.8), and their permanence theorems
  (subgroups, increasing unions, free products, amalgams over finite
  subgroups, graphs of groups with finite edge groups, central
  extensions, amenable extensions) never create property (T) from
  non-(T) inputs except possibly through central extensions of a group
  that already has (T).  This claim therefore asks for a positive answer
  to their Question 1.9 by a non-residually-finite group; the two open
  questions differ only by residual finiteness, and for simple Kazhdan
  groups they coincide.
- **Fences (Ioana--Spaas--Wiersma arXiv:2006.01874, abstract level).**
  `C^*(SL_n(Z))`, `n >= 3`, and `C^*(Z^2 rtimes SL_2(Z))` fail LLP; the
  (stronger) lifting property LP fails for every Kazhdan `Gamma` with
  `H^2(Gamma, R) != 0` or `H^2(Gamma, Z Gamma) != 0`, for every Kazhdan group
  admitting a p.m.p. action with non-vanishing second real cohomology, and
  for every non-finitely-presented Kazhdan group.  Since LLP passes to
  subgroups (`llp-non-rf-kazhdan-group-is-non-hyperlinear`), a candidate
  must avoid all these as subgroups; in particular Olshanskii-type
  infinitely presented quotients are fenced at the LP level and their LLP
  is open only because LLP is weaker than LP.
- **Flagged candidates: simple Kac--Moody lattices**
  (`simple-kazhdan-kac-moody-lattices-exist`, source-verified Caprace--Remy
  corollary: 2-spherical generalized Cartan matrix, `q > 1764^n` gives
  finitely presented simple Kazhdan `Lambda/Z(Lambda)`; explicit instance
  the `(2,4,6)` matrix `(KM2)`).  Compact-hyperbolic types have no affine
  sub-Kac--Moody subgroups, so the obvious `Z^2 rtimes SL_2(Z)`-type
  relative-(T) subgroups are absent; `H^2(Gamma, R) = 0` for every
  triangle-of-finite-groups colimit, hence for these lattices
  (`triangle-colimit-rational-h2-vanishes`, 2026-08-23), so the
  trivial-coefficient clause of ISW Corollary E cannot decide LP there;
  the group-ring clause is exactly the end cohomology of the Levi
  development (`km-group-ring-h2-is-development-end-cohomology`).
  By `kac-moody-lattice-is-non-hyperlinear-or-llp-failure` each of them is
  a forced witness: non-hyperlinear, or an LLP failure of a new kind.
  These groups are generated by finitely many finite root subgroups, so
  `C^*(Gamma)` is a quotient of the free product of finite-dimensional
  algebras `C^*(*_i U_(alpha_i))`, which HAS LLP (Pisier: LLP is preserved
  by free products); LLP is not preserved by quotients in general, so the
  question is whether the Kac--Moody relations destroy it.
- **Second flagged candidate: the Deligne lattice itself.**  Let
  `Gamma~_4` be the pullback of `Sp_4(Z)` to the universal cover of
  `Sp_4(R)`.  It is finitely generated, has property (T) (the Deligne
  class is primitive, so the abelianization is finite), and is
  non-residually finite (Deligne) — a member of this hole's class, so
  LLP of `C^*(Gamma~_4)` would make `Gamma~_4` itself the witness with
  no corollary needed.  This hypothesis is formally INCOMPARABLE to
  `sp2g-z-full-c-star-algebra-has-llp` (LLP does not pass to quotients,
  so neither implies the other), and the subgroup fences must be
  rechecked upstairs: at `g >= 3` the preimage of the Siegel `SL_g(Z)`
  is a `Z`-extension whose class has finite order (`K_2(Z) = Z/2`), so
  whether a straight `SL_3(Z)` sits inside depends on whether the
  `K_2`-double-cover class dies on a congruence subgroup — unrecorded;
  at `g = 2` the same Klingen/Siegel audit as downstairs applies.  The
  extension also has its own C*-structure: by Packer--Raeburn as recorded
  in Fournier-Facio--Willett Prop. 3.35 / Cor. 3.36 (read at source),
  `C^*(Gamma~_4)` fibres over the dual circle with fibres the twisted
  algebras `C^*(Sp_4(Z); c_theta)`, and LLP of ALL fibres implies LLP of
  `C^*(Gamma~_4)`.  The `theta = 0` fibre is
  `sp2g-z-full-c-star-algebra-has-llp` itself, so that sufficient
  condition is formally stronger than the downstairs hole; its virtue is
  that for `theta notin {0, pi}` the twisted fibres have NO
  finite-dimensional representations at all (Deligne invisibility), so
  the only known LLP-refutation mechanism (Ioana--Spaas--Wiersma Theorem
  A, which consumes exact finite-dimensional projective representations)
  is vacuous on the twisted circle — no obstruction landscape exists
  there in either direction.  And Fournier-Facio--Willett Question 1.12
  (does LLP of `C^*(Lambda)` pass to twisted algebras `C^*(Lambda;
  sigma)`?), if answered positively, collapses the two candidates into
  one: LLP of `C^*(Sp_4(Z))` would then reach the goal by two independent
  mechanisms (Dogon's Corollary 1.9 downstairs, and this hole's
  non-RF corner upstairs).  The
  constant-class Ioana--Spaas--Wiersma attack is refuted outright
  (`sp4-metaplectic-class-pointwise-coboundary-limit`, compactness of the
  coboundaries), and upstairs the pulled-back metaplectic classes are
  coboundaries anyway (the extension is the point of `Gamma~_4`), so no
  recorded refutation mechanism reaches this candidate — one more sense
  in which the extension is the softer target.
- **The refutation mechanism is vacuous for simple candidates.**  Every
  finite-dimensional projective unitary representation of an infinite
  simple group has scalar image: the image in `PU(d)` is a quotient of a
  simple group, so trivial or faithful, and a faithful one would make the
  group finitely generated linear, hence residually finite (Malcev) —
  impossible for an infinite simple group.  A scalar-valued projective
  representation realizes only coboundary cocycles, so condition (3) of
  Ioana--Spaas--Wiersma Theorem A can never hold with a nontrivial class:
  the only known direct LLP-refutation method for group C*-algebras is
  vacuous at every infinite simple group.  (Consistently, for
  Connes-embeddable groups LLP implies the factorization property
  (Ozawa, as quoted by Ioana--Spaas--Wiersma p. 2), which with (T) and
  Kirchberg forces residual finiteness — the same dichotomy as
  `llp-non-rf-kazhdan-group-is-non-hyperlinear` seen from the C*-side.)
  For the Kac--Moody candidates the subgroup risk is now CLOSED as well:
  `twin-lattices-exclude-known-llp-fences` (Bridson semisimplicity +
  properness + the flat torus theorem) shows a twin building lattice
  normalizes no free abelian subgroup with infinite `GL_k(Z)`-image, so
  no `Z^2 rtimes F_2` standard pair, no `Z^2 rtimes SL_2(Z)`, no Sym^2
  pair and no `SL_n(Z)` (`n >= 3`) embeds.  Every known LLP-refutation
  route — direct Theorem A and subgroup permanence alike — is therefore
  unavailable for the ISW `Z^k`-pair and expander-containing families (the twin-lattice fence does NOT exclude the property-(T) examples of Ozawa and Thom nor the char-`p` ring pairs; 2026-08-21 audit) at the simple Kazhdan Kac--Moody lattices; the
  hole is open there with no published mechanism pointing either way.
- **SHARPEST CANDIDATES OF 2026-08-22, now excluded if one of the two LLP
  preprints named at the top is right (2026-12-15): the Titz--Witzel simple CAT(0)
  Kazhdan lattices** (`titz-witzel-simple-kazhdan-cat0-lattices-exist`,
  arXiv:2509.05054v2, source-verified).  Torsion-free, finitely
  presented, simple (corrected 2026-12-15: the presentation with 15 generators
  and 24 relations at `q = 2`, given here before, is that of an extension by a
  group of order 2, which has torsion and is not simple),
  uniform on single exotic `C~_2`-buildings.  Sharper than the
  Kac--Moody candidates on every differing axis: the LP question is
  DECIDED (fails, `titz-witzel-lattices-fail-lp`, via the free cocompact
  action and ISW Corollary D), so a positive LLP answer here closes the
  goal AND separates LLP from LP; torsion-freeness closes even the
  char-p residual risk that the Kac--Moody bullet leaves open; and the
  dichotomy is `titz-witzel-lattice-is-non-hyperlinear-or-llp-failure`.
  The Kac--Moody candidates remain the non-uniform/no-cocompact-model
  counterpoint (their LP fork `compact-hyperbolic-km-lattices-fail-lp`
  stays open).
- **Thom's groups are on the wrong side.**  Thom's hyperlinear Kazhdan
  groups without the factorization property (Groups Geom. Dyn. 4 (2010))
  are non-RF Kazhdan and hyperlinear, hence by the theorem their full
  C*-algebras FAIL LLP: every such example is a new LLP counterexample,
  and the construction principle behind them (central extensions /
  hyperlinear profiles) is a source of fences, not candidates.
- **The concrete C*-shape of the positive question.**  The full group
  C*-functor is a left adjoint, so it preserves colimits: for a rank-three
  2-spherical Kac--Moody lattice, `C^*(Lambda)` IS the colimit, in the
  category of C*-algebras, of the FINITE-DIMENSIONAL algebras
  `C^*(P_J)` of the rank `<= 2` parabolic subgroups over the triangle
  diagram of the Dynkin nerve.  For a TREE of finite groups the same
  colimit is an iterated amalgamated free product over finite-dimensional
  subalgebras, which has the LLP (arXiv:2403.12224: `A *_C B` has LLP for
  LLP `A, B` and finite-dimensional `C`).  The triangle closure is a
  colimit with NON-injective legs (the edge groups generate an infinite
  virtually free subgroup on the partial amalgam side that surjects onto
  a finite subgroup of the third vertex algebra), i.e. a quotient, where
  no LLP permanence exists.  So the positive question is exactly: **is
  there an LLP permanence theorem for developable, nonpositively curved
  triangles (simple complexes) of finite-dimensional C*-algebras?**  The
  geometry that might power it — links are generalized polygons with
  large girth, the complex is CAT(0) — is the same geometry that proved
  `twin-lattices-exclude-known-llp-fences`.
- **The finite-face/Boca shortcut is now quantitatively closed
  (2026-08-24).**  For the relator extension
  `E=P_1*_(P_0)P_3 ->> P_13`,
  `explicit-finite-face-ucp-section-is-edge-equivariant` gives a global
  averaged ucp section that fixes either `P_1` or `P_3` exactly.  But
  `kernel-relator-forces-two-edge-ucp-section-gap` proves that a length-`L`
  nontrivial kernel word forces distance at least `2/L^2` from the canonical
  lift on one of its letters.  Thus a Boca gluing proof cannot leave the two
  tree faces canonical and repair only the finite third face.  The surviving
  target is simultaneous three-face matrix-order balancing, formulated
  precisely in `triangle-relator-extension-admits-local-ucp-sections` via
  approximate local right inverses and
  `point-norm-approximate-ucp-sections-close-to-exact`.  Nor is the balance a
  formal operator-system colimit: the elementary `Z^2` cross in
  `operator-system-face-colimit-need-not-have-concrete-group-order` already
  separates the universal colimit order from the concrete group order.
- **Even a perturbative three-face repair is closed (2026-08-24).**
  `three-face-ucp-balancing-needs-macroscopic-tree-motion` upgrades the
  finite-face holonomy estimate to the full finite Fourier system formed by
  all three face algebras.  For a length-`L` kernel cycle, every ucp map into
  `C^*(G_0)` moves at least one canonical `P_1`/`P_3` letter by `2/L^2`, hence
  moves an entry of the `P_12` or `P_23` tree face by that amount.  The witness
  is the explicit positive prefix Gram matrix of the closed cycle.  Therefore
  a successful LLP proof must be genuinely nonperturbative already on this
  first finite system: the ideal correction cannot be confined to the third
  face and cannot be small on both tree faces.  Macroscopic simultaneous
  balancing remains logically possible and is exactly what the finite
  relator-reservoir route asks to construct.
- **No known positive LLP theorem reaches a Kazhdan group.**  LLP is known
  for nuclear algebras, `C^*(F)` (Kirchberg), free products and amalgams
  over finite-dimensional subalgebras, and is inherited by quotients only
  under lifting of the kernel; every one of these mechanisms produces
  groups without (T).  Any positive answer needs a new LLP permanence
  statement for quotients of free products of finite groups, i.e. a
  C*-algebraic input, not a stability input -- which is the point of this
  node.
