---
rg: 2
id: nonsofic-reduced-mf-group-finite-amenable-radical
kind: claim
title: Some nonsofic group has MF reduced C-star algebra and finite amenable radical
distinct_from:
  kt-double-reduced-cstar-is-mf: that is one instance, the q=2 Kun--Thom double, whose amenable radical is trivial; this allows any nonsofic group with finite amenable radical, where the reduced trace need not be unique.
  hyperlinear-nonsofic-group: that is the Pestov 3.4 separation target; this is a sufficient operator-norm input for it, through reduced-mf-finite-amenable-radical-is-hyperlinear.
---

**OPEN.**  Exhibit a countable nonsofic group `G` such that `C*_r(G)` embeds
into a norm matrix corona and `R_a(G)` is finite.

By `reduced-mf-finite-amenable-radical-is-hyperlinear` such a group is
hyperlinear and nonsofic.  This is therefore the reduced-norm form of the
MF-versus-soficity separation, lifted one level above the settled operator-MF
separation `weak-mf-does-not-imply-sofic`.

## Attempts

* **Kun--Thom double.**  Live, recorded at `kt-double-reduced-cstar-is-mf`
  together with its quantitative constraints (KRC1)--(KRC3).  Reduced MF passes
  to reduced algebras of subgroups, so it already needs `C*_r(G)` MF for
  `G = EL_r(F_2[x^(+-1)]) rtimes SL_d(Z)`, hence `C*_r(SL_d(Z))` MF for some
  `d >= 3`.  Magee--de la Salle (arXiv:2312.03220, C. R. Math. 362 (2024)
  903--910) prove that every finite-dimensional unitary representation of
  `SL_4(Z)` has a nonzero `SL_2(Z)`-invariant vector.  So for `d >= 4` no
  sequence of genuine representations can supply the vertex models; approximate
  models are not excluded, and the case `d = 3` is untouched by that argument.
  No variant of it settles `d = 3`: by `sl3z-has-no-invariant-vector-witnesses`
  every finite family of nonamenable subgroups of `SL_3(Z)` is escaped by some
  irreducible congruence representation, and the Deligne representations that
  escape the block `SL_2` have principal-`SL_2` fixed vectors
  (`deligne-sl3-representations-have-principal-sl2-invariants`), so they are
  not strongly convergent.  Whether `SL_3(Z)` is purely matricial field is
  `sl3z-purely-matricial-field`.
* **Kazhdan gate, all criteria.**  By `reduced-mf-kazhdan-subgroup-gate`, any
  group produced by Kun--Thom Theorem A or the expander-matching criterion
  first needs an infinite Kazhdan group with MF reduced algebra
  (`infinite-kazhdan-group-with-mf-reduced-cstar`, open, with no known example).
  Changing the nonsofic group within these mechanisms cannot avoid it.
* **Fournier-Facio group.**  Dead: every norm-corona representation is trivial
  (`fournier-facio-asymptotic-representations-trivial`).
* **Leavitt unit groups.**  Dead: the binary Leavitt unit group and all its
  matrix ranks have full MF radical (`binary-leavitt-all-ranks-full-mf-radical`),
  and reduced MF implies operator MF.
* **Commuting-lamp and Clifford Kun--Thom extensions.**  Dead: not operator MF
  (the corresponding rows of `nonsofic-mechanism-mf-classification`).
* **Genuine-representation models of any kind.**  Dead:
  `pure-mf-conventions-imply-sofic`.
* **Descending from the full group C-star algebra.**  Dead for every group
  carrying a strict Kazhdan compressor
  (`maximal-group-cstar-infinite-under-strict-compression`).  Every nontrivial
  application of the known nonsoficity criteria carries one.  An infranormal
  subgroup normalized by all of its compressors is normal.  In the
  expander-matching criterion, a nonstrict `t_1` forces `J <= Gamma cap J = 1`.
* **The hyperlinear nonsofic examples of December 2026 (ga-actions, 2026-12-15).** Live, and reduced to one linear group.
  - The dyadic de Cornulier--Thom group `K` (`dyadic-de-cornulier-thom-group-is-nonsofic`) has an infinite amenable radical, so it does
    not qualify itself. The free product `K * Z` has trivial amenable radical and is nonsofic.
  - `C*_r(K * Z)` is MF iff `C*_r(K)` is MF iff `C*_r(SL_3(Z[1/2]))` is MF
    (`de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf`). So this claim follows from `sl3-dyadic-reduced-cstar-is-mf`, by the route
    `nonsofic-reduced-mf-group-via-sl3-dyadic`.
  - The condition on the amenable radical costs nothing: it is enough to find a nonsofic group whose reduced algebra is MF with its canonical trace
    (`reduced-trace-mf-passes-to-free-product-with-z`).
  - What is left is the Kazhdan gate itself, now for a residually finite linear group. Web searches on 2026-12-15 found no infinite Kazhdan group
    with MF reduced algebra, and no answer to this claim.
* **Finite quotients of Deligne's extensions (suggested by ga-editor, checked by ga-actions, 2026-12-15).** Live, behind the same gate. Let `W = E_g/mZ`, `g >= 5`, `m >= 3`, the central extension of `Sp_2g(Z)` by `Z/m`
  obtained from Deligne's extension `E_g`. It is not sofic if Thom, https://arxiv.org/abs/2612.24298 (not refereed), Remark after Corollary C, is right.
  - Its amenable radical is finite, of order `2m`: it maps into the amenable radical `{1,-1}` of `Sp_2g(Z)`, and the preimage of `{1,-1}` is a finite normal subgroup. So this claim holds if `C*_r(W)` is MF.
  - The average of the central subgroup `Z/m` is a central projection `p` with `C*_r(W)p` isomorphic to `C*_r(Sp_2g(Z))`. So `C*_r(W)` MF would make the reduced algebra of the infinite Kazhdan group `Sp_2g(Z)` MF, which is the Kazhdan gate above.
  - The same paper announces, without proof, that Dogon has shown `E_8` is not hyperlinear, so `g = 8` looks like a poor choice.
* **Permanence results and limits (ga-reduced, 2026-12-15).** Dead when the starting groups have no infinite Kazhdan subgroup. Extensions, graphs of groups, graph products and strongly convergent marked limits never create
  such a subgroup (`mf-permanence-never-creates-kazhdan-subgroups`), so they do not pass the Kazhdan gate. Limits with a common modulus of uniform exactness keep reduced MF (`mf-reduced-passes-to-uniformly-exact-limits`), but a nonsofic limit has nonsofic approximants.
* **Nonsofic hyperbolic groups (ga-reduced, 2026-12-15).** Live. The group of Sandhu and Thom (`torsion-free-nonsofic-hyperbolic-group`) and the groups in `direct-finiteness-fails-in-every-positive-char` are exact with trivial amenable radical, so this claim holds if
  one of them has MF reduced algebra. That would also make it hyperlinear, which is open. Their proofs of nonsoficity do not use property (T), so the Kazhdan gate as stated above does not apply. But for almost every choice of the bijections in the construction of Sandhu and Thom, their group has an infinite Kazhdan
  group as a free factor (`sandhu-thom-groups-contain-kazhdan-free-factors`), so the same open question comes back. For special choices, and for the other hyperbolic groups, we do not know whether there is an infinite Kazhdan subgroup.
* **Wreath products over left-right actions (ga-reduced, 2026-12-15).** Dead for hyperlinear `Q`. A generalized wreath product with acting group `F x F'` over the set `Q` has no Kazhdan gate if the lamps are amenable, but it is sofic for sofic lamps and hyperlinear `Q` (`hyperlinear-groups-are-left-right-sofic`).
* **The closure operations (P1)--(P7), for any starting groups (ga-reduced, 2026-12-15).** Dead when the starting groups are sofic. The operations (P1)--(P7) of `strong-mf-closure-class-and-soficity` also preserve soficity. They do not include extensions with amenable kernel, on which the route through `SL_3(Z[1/2])` above rests. The theorem holds for all sofic starting groups, so it also covers
  the nonsofic hyperbolic groups: none of them is obtained from sofic groups by these operations, and none is a limit of sofic marked groups. What would revive it: a nonsofic starting group, or an operation outside (P1)--(P7).
* **Do the proofs of nonsoficity for hyperbolic groups exclude MF reduced algebras? (ga-reduced, 2026-12-15).** Not as they stand. The proof of Sandhu and Thom reduces permutation matrices modulo a prime and uses that errors have small rank. Unitary matrices cannot be reduced modulo a prime, and an error of small operator norm can have
  full rank. The groups in `direct-finiteness-fails-in-every-positive-char` have a one-sided inverse in a group ring over `F_p`; over the complex numbers there is none, by Kaplansky. So we know no obstruction. Exact finite-dimensional representations are excluded (`pure-mf-conventions-imply-sofic`), so models could only be asymptotically
  multiplicative, and they would prove that the group is hyperlinear, which is open. The step that is missing is any construction of such models; we have none.
* **Special parameters in the construction of Sandhu and Thom (ga-reduced, 2026-12-15).** Open. Structured choices of the bijections may split off further free factors, but we found no choice for which the remaining nonsofic factor has no infinite subgroup with property (T).
* **Literature.** What each closure theorem needs, and what was read: `research/artifacts/nonsofic-reduced-mf-literature-2026-12-15.md`.
* **Typical limits of hyperbolic groups (ga-reduced, 2026-12-16).** Open, and a sufficient condition. Let `X` be the closure of the torsion-free hyperbolic groups that are not cyclic, in the space of groups with `d` marked generators. Almost every group in `X` (Baire category) is not sofic and has trivial amenable radical. If the groups with MF reduced algebra and trace are dense in `X`,
  almost every group in `X` has one too (`reduced-norm-is-continuous-at-generic-groups`), and this claim follows. The step that is missing is the density. It would make all torsion-free hyperbolic groups hyperlinear, which is open, so this is not an easier way.
