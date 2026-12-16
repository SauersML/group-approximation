---
rg: 2
id: simple-lie-group-of-rank-six-is-sofic-iff-linear
kind: claim
title: A connected simple Lie group of real rank at least 6, considered as a discrete group, is sofic if and only if it is linear (given Thom's preprint)
distinct_from:
  double-covers-over-z-inverse-p-are-nonsofic: that treats the covers of SL(d,R) and Sp(2g,R) and the arithmetic groups in them; this reduces all simple Lie groups of large rank to these two.
  metaplectic-groups-over-local-fields-are-nonsofic: that is the statement for covers of SL(d) over p-adic fields.
---

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). Let `G` be a connected Lie group whose Lie algebra is simple and of real rank at least 6. The following are equivalent.

1. `G` is linear: it has an injective continuous homomorphism into some `GL(n,C)`.
2. `G` is sofic as a discrete group.
3. Every finitely generated subgroup of `G` is residually finite.

If `G` is not linear, then it contains a finitely generated group that is not sofic and is a central extension of a congruence subgroup of `SL(6,Z[1/p])` or `Sp(12,Z[1/p])`, for any prime `p` (`Sp(10,Z[1/p])` may occur in rank 5).

**Rank 5.** The same holds for real rank 5, except perhaps if the Lie algebra is `so(p,5)`, `p >= 5`.

**Examples of groups that are not sofic.** The universal cover of `SL(n,R)`, `n >= 6`; every nontrivial connected cover of `Sp(2n,R)`, `n >= 5`, and of `SU(p,q)`, `p, q >= 5`; the universal cover of `Spin(p,q)`, `p, q >= 6`, and of the split real group of type `E_6`, `E_7` or `E_8`.

**What is classical.** Linear groups are sofic, by Malcev's theorem. For groups that are not linear, the method of Deligne gives finitely generated subgroups that are not residually finite. What is added here is that "not residually finite" can be sharpened to "not sofic". Part of this is Thom's. Let `Pi` be the fundamental group of the simply connected algebraic form and `D` the kernel of the map from the universal cover to `G`. If `Pi/(D cap Pi)` is infinite or of order at least 3, then `G` contains groups of finite index in those of his Corollary C and of the remark after it. The new cases are those where this quotient has order 2.

**Trust.** Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), and its Corollary C if `Pi` is infinite and `D cap Pi = 0`, used through `double-covers-over-z-inverse-p-are-nonsofic` and `finite-by-sp10-z-inverse-n-lattice-sofic-iff-rf`. The rest is the classification of real simple Lie algebras and their fundamental groups.

**What does not follow.** Nothing is said about real rank at most 4, or about hyperlinearity. This is not a priority claim. Web searches on 2026-12-15, by the author and by the referee, found nothing on the soficity of nonlinear Lie groups beyond what follows from Thom's preprint.

## Attempts

**so(p,5).** The group `Spin(5,5)` contains `SL(5,R)` but not `SL(6,R)` in the way needed. It is split of type `D_5`. A theorem for finite extensions of `S`-arithmetic lattices of type `D_5` would settle this case.
