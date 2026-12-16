---
rg: 2
id: sl6z-has-nonsofic-doubles-and-mixing-actions-proof
kind: route
title: Expansion of a dense free subgroup modulo every integer, stability, and the Howe-Moore transfer
target: sl6z-has-nonsofic-doubles-and-mixing-actions
requires:
  - dense-gap-subgroup-of-stable-group-gives-nonsofic
  - thom-sl-and-sp-over-z-flexibly-p-stable
  - howe-moore-lattice-nonsofic-action-transfers-to-mixing
  - howe-moore-property-for-simple-lie-and-p-adic-groups
  - paunescu-class-is-measure-equivalence-invariant
---

**The subgroup.** By Aka, Gelander and Soifer, *Homogeneous number of free generators*, https://arxiv.org/abs/1205.1140, `SL(d,Z)` for `d >= 3` contains a free subgroup of rank at most 4 that is dense in the profinite topology (Theorem 1 there). Let `C` be such a subgroup with a free basis, and `S` the basis with inverses. `C` is Zariski dense in `SL_d`, because it is onto `SL(d,Z/p)` for every prime `p`. `C != SL(d,Z)`, because `SL(d,Z)` is not free.

**Condition (G).** Let `Y` be a finite `SL(d,Z)`-set. By the congruence subgroup theorem (Bass, Lazard and Serre; Mennicke) the action factors through `G_m = SL(d,Z/m)` for some `m`. `C` is onto `G_m`. By Bourgain and Varju, *Expansion in SL_d(Z/qZ), q arbitrary*, Invent. Math. 188 (2012), 151--173, Theorem 1, https://arxiv.org/abs/1006.3365, the Cayley graphs of `G_m` for the image of `S` are a family of expanders when `m` runs through all integers. So there is `k > 0`, independent of `m`, such that in the regular representation of `G_m`, and
hence, with `k` smaller by a factor that depends only on `|S|`, in every representation of `G_m`, every vector `v` has distance at most `(1/k) max over s in S of ||s v - v||` from the invariant vectors. The same step is Lemma 3.2 of Bowen and Burton, https://arxiv.org/abs/1906.02172. This is (G) with constants that do not depend on `Y`.

**Items 1 and 2.** `SL(d,Z)` is finitely presented and, for `d >= 6`, flexibly stable by `thom-sl-and-sp-over-z-flexibly-p-stable`, item (i). Apply `dense-gap-subgroup-of-stable-group-gives-nonsofic`.

**Item 3.** `SL(d,R)` is a connected noncompact simple real Lie group with finite centre, so it has the Howe--Moore property (`howe-moore-property-for-simple-lie-and-p-adic-groups`), and `SL(d,Z)` is a lattice in it. By item 2 `SL(d,Z)` has an action that is not sofic. By `paunescu-class-is-measure-equivalence-invariant` every lattice in `SL(d,R)` has one. By the dichotomy in `howe-moore-lattice-nonsofic-action-transfers-to-mixing` each of these lattices has an essentially free, mixing action that is not sofic. QED
