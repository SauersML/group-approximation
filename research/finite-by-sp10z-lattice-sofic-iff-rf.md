---
rg: 2
id: finite-by-sp10z-lattice-sofic-iff-rf
kind: claim
title: For g >= 5, a group with a finite normal subgroup whose quotient is a finite-index subgroup of Sp(2g,Z) is sofic only if it is residually finite (given Section 2 of Thom's preprint)
distinct_from:
  finite-by-sl6z-lattice-sofic-iff-rf: that is the same statement for SL(d,Z), d >= 6; this is for Sp(2g,Z), where long and short roots have to be treated together.
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that is about the quotients of the universal cover extension of the full group Sp(2g,Z), also with infinite kernel; this is about all extensions with finite kernel, of all finite-index subgroups.
  deligne-class-norm-bounded-below-in-genus-at-least-5: that is a norm bound for Deligne's classes; this gives the same for every class on a finite-index subgroup that does not vanish on a smaller one.
---

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). Let `g >= 5`. Let `W` be a group with a finite normal subgroup `N` such that `W/N` is isomorphic to a subgroup of finite index in `Sp(2g,Z)`. Then `W` is sofic if and only if `W` is residually finite.

**Trust.** The proof uses Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), imported as `thom-uniform-lifts-along-kazhdan-subgroups`. The other published inputs are finite presentability and property (T) of `Sp(2g,Z)`, property (T) of the stabilizers of isotropic summands (Section 3 of the preprint, by de Cornulier), the theorem of Tits that the root elements with entries in `mZ` generate a subgroup of finite index (for `Sp(2g,Z)` and for `SL(5,Z)`), bounded elementary generation of `Sp(2g,Z)`, and Lavrenov's centrality theorem. The main theorem of the preprint is not used as a black box. The proof here follows the proof of that theorem, with the changes made for `SL(d,Z)` in `finite-by-sl6z-lattice-sofic-iff-rf-proof`.

**Examples.** For Deligne's extensions of `Sp(2g,Z)` by `Z/m`, `m >= 3`, this gives back Thom's result that they are not sofic. By Hill's theorem there are such groups with central kernel `Z/n` for every `n >= 2`, over finite-index subgroups: `hill-extensions-over-sp10z-are-nonsofic`.

**What does not follow.** Nothing is said about `g = 2, 3, 4` or about approximation by unitary matrices. Infinite central kernels are treated in `central-extensions-sofic-iff-virtually-split`; other infinite kernels are not.

This is not a priority claim. Thom's preprint announces, without proof, stability for arithmetic subgroups of relative rank at least three.

## Attempts

**Smaller g.** The method stops at `g = 4` at property (T) of two families of groups. The pointwise stabilizer `P_U` of an isotropic summand of rank 3 has the block `Sp(2(g-3),Z)`, which is `SL(2,Z)` for `g = 4`. The transport step uses a coordinate summand `E` of rank 5 and the subgroup of `SL(E)` that fixes a basis vector and a dual vector; for `g = 4` the largest `E` has rank 4, and the middle block is again `SL(2,Z)`. Neither group has (T), so facts (c) and (d) of `thom-uniform-lifts-along-kazhdan-subgroups` do not apply. The algebraic lemma `deep-trivial-symplectic-root-words-commute` holds for `g >= 3`. What would revive it: the same as for `SL(5,Z)`, see `finite-by-sl6-number-ring-lattice-sofic-iff-rf`.
