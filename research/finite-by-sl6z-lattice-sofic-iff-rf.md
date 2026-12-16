---
rg: 2
id: finite-by-sl6z-lattice-sofic-iff-rf
kind: claim
title: For d >= 6, a group with a finite normal subgroup whose quotient is a finite-index subgroup of SL(d,Z) is sofic only if it is residually finite (given Section 2 of Thom's preprint)
distinct_from:
  stable-finite-actions-extension-sofic-iff-class-norm-vanishes: that turns soficity over a stable base into the vanishing of a norm on finite actions; this shows that for finite-index subgroups of SL(d,Z), d >= 6, the norm can only vanish if the extension is residually finite.
  gohla-thom-stable-base-nonsofic-extension: that needs a cosystolic inequality for the base and assumes stability; this uses neither and is about SL(d,Z).
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that is about the central extensions of Sp(2g,Z) from the universal cover; this is about all finite extensions of finite-index subgroups of SL(d,Z).
  sl3z-nonsofic-action-or-fp-sofic-non-rf-kazhdan: that is an alternative for d = 3 without a preprint; this decides the alternative for d >= 6, given the preprint.
---

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). Let `d >= 6`. Let `W` be a group with a finite normal subgroup `N` such that `W/N` is isomorphic to a subgroup of finite index in `SL(d,Z)`. Then `W` is sofic if and only if `W` is residually finite.

**Trust.** The proof uses Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), imported as `thom-uniform-lifts-along-kazhdan-subgroups`. The other published inputs are property (T) of the block groups in Section 3 of the preprint (de Cornulier), the theorem of Tits that the elementary matrices with entries in `mZ` generate a subgroup of finite index, bounded elementary generation of `SL(d,Z)`, and van der Kallen's centrality theorem. The main theorem of the preprint is not used as a black box. The proof here follows the proof of that theorem, with changes that are needed because a finite-index subgroup contains only the root elements with entries in an ideal `qZ`.

**What it says about classes.** Let `Upsilon` have finite index in `SL(d,Z)`, `d >= 6`, let `A` be a finite abelian group and `alpha` a class in `H^2(Upsilon, A)`. If `alpha` does not vanish on any subgroup of finite index, then the central extension given by `alpha` is not sofic. By `finite-actions-with-vanishing-class-norm-make-extension-sofic` there is then `eps > 0` such that `alpha` has normalized Hamming norm at least `eps` on every finite `Upsilon`-set. The proof gives no value for `eps`.

**What does not follow.** Nothing is said about `d = 3, 4, 5` or about approximation by unitary matrices. Infinite central kernels are treated in `central-extensions-sofic-iff-virtually-split`; other infinite kernels are not. The same over the ring of integers of any number field: `finite-by-sl6-number-ring-lattice-sofic-iff-rf`. The analogous statement for `Sp(2g,Z)`, `g >= 5`, is `finite-by-sp10z-lattice-sofic-iff-rf`.

**Literature.** Two web searches on 2026-12-15 found no statement of this. The closest results are listed in `hill-extensions-over-sl6z-are-nonsofic`. This is not a priority claim.

## Attempts

Why the method stops at `d = 5`, and what would revive it, is recorded in `finite-by-sl6-number-ring-lattice-sofic-iff-rf`, which contains this claim as the case of the field of rational numbers.
