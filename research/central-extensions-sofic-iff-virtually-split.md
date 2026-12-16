---
rg: 2
id: central-extensions-sofic-iff-virtually-split
kind: claim
title: For finite-index subgroups of SL(d,Z), d >= 6, and of Sp(2g,Z), g >= 5, a central extension by any countable abelian group is sofic exactly when it splits over a subgroup of finite index (given Thom's preprint)
distinct_from:
  finite-by-sl6z-lattice-sofic-iff-rf: that is about finite kernels over SL(d,Z) and is used here; this allows every countable central kernel.
  finite-by-sp10z-lattice-sofic-iff-rf: that is about finite kernels over Sp(2g,Z) and is used here; this allows every countable central kernel.
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that is about Deligne's extension of the full group Sp(2g,Z) and its quotients by mZ, and is used here; this decides all central extensions of all finite-index subgroups.
  central-cyclic-quotient-can-destroy-soficity: that is a quotient of a residually finite Kazhdan group which is not a central extension of a lattice of the kind treated here.
---

**Setting.** Let `Upsilon` be a subgroup of finite index in `SL(d,Z)` with `d >= 6`, or in `Sp(2g,Z)` with `g >= 5`. Let `A` be a countable abelian group, and let `1 -> A -> W -> Upsilon -> 1` be a central extension with class `c` in `H^2(Upsilon,A)`. The extension *splits virtually* if `c` restricts to `0` on some subgroup of finite index in `Upsilon`.

**Statement** (given Thom's unrefereed preprint, see Trust).

1. `W` is sofic if and only if the extension splits virtually. If `A` is finitely generated, this holds if and only if `W` is residually finite.
2. Let `A` be finitely generated and let `R` be the intersection of all finite-index subgroups of `W`. Then `R` is contained in `A`, the group `W/R` is residually finite, and every homomorphism from `W` to a sofic group factors through `W/R`.
3. For `Sp(2g,Z)`: let `v` be the image of `c` in `H^2(Upsilon, A ⊗ Q)`, which is isomorphic to `A ⊗ Q`. If `v` is not `0`, then `W` is not sofic.
4. Let `d >= 4`, let `Upsilon` have finite index in `SL(d,Z)`, and let `W` be a central extension of `Upsilon` by a torsion-free countable abelian group. Then the extension splits virtually, so `W` is sofic. This item does not use Thom's preprint.

**Trust.**
- All items use the theorem of Li and Sun on the cohomology of congruence groups in low degrees (Sci. China Math. 62 (2019), 2287--2308, Theorem 1.8 in the numbering of https://arxiv.org/abs/1901.00719), together with the congruence subgroup theorem. Item 4 uses nothing else that is not standard.
- For `SL(d,Z)`, items 1 and 2 depend on `finite-by-sl6z-lattice-sofic-iff-rf`, and so on Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed).
- For `Sp(2g,Z)`, the case `v = 0` depends in the same way on `finite-by-sp10z-lattice-sofic-iff-rf`. The case `v != 0`, which is item 3, depends on Corollary C of the same preprint, that Deligne's group `E_g` is not sofic, and on `sofic-quotients-by-finite-normal-subgroups-are-sofic`.

**What is Thom's and what is only announced.** Corollary C of the preprint and the remark after it treat `E_g` and its quotients `E_g/mZ`, over the full group `Sp(2g,Z)`. For `W = E_g`, item 2 and its proof are also there (end of Section 5.2). General central kernels and finite-index subgroups are not treated there. The section "Work in preparation" of the preprint announces, without proof, stability for arithmetic subgroups of relative rank at least three over number fields, with `d >= 4` for `SL` and `g >= 3` for `Sp`. It also announces separate work of Alon Dogon, *Non hyperlinear central extensions and flexible stability for symplectic groups*, on flexible Hilbert--Schmidt stability of `Sp(16,Z)` and on non-hyperlinearity of `E_8`. One web search on 2026-12-15 did not find that paper. The announcements do not mention general central kernels, but the work may contain them. This is not a priority claim.

**What does not follow.** Nothing is said about `d = 3`, about `d = 4, 5` with torsion in `A`, about `g <= 4`, about infinite kernels that are not central, or about hyperlinearity. For other lattices or other Kazhdan groups, virtual splitting is sufficient for soficity if the base is residually finite, but it is not shown to be necessary.

## Attempts

**Direct proof for infinite kernels.** The first plan was to run the proof for finite kernels with an infinite central kernel `A`. It breaks at the choice of `q`: a commutator of a lifted root element with an element that commutes with it modulo `A` lies in `A`, and a power of the root element removes it only if `A` has finite exponent. For Deligne's group Thom avoids this with the unique lifts of one-parameter subgroups to the covering group (Section 5.2 of the preprint). The proof here needs no such lifts, because the second rational cohomology leaves only Deligne's class.

**Kernels that are not central.** For a finitely generated virtually abelian normal subgroup on which `Upsilon` acts through an infinite group, the theorem of Li and Sun, which allows finite-dimensional coefficients, should give the same reduction to finite kernels. This was only sketched and is not claimed.

**Smaller rank.** See the attempts recorded in `finite-by-sl6-number-ring-lattice-sofic-iff-rf` and `finite-by-sp10z-lattice-sofic-iff-rf`.
