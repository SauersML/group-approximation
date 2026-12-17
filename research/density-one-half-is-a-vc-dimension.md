---
rg: 2
id: density-one-half-is-a-vc-dimension
kind: claim
title: "Gromov's critical density 1/2 is the exponent of the VC dimension of all kernels, and a smaller exponent for finite simple targets would give hyperbolic groups that are not residually finite"
distinct_from:
  dimension-of-a-target-bounds-its-last-map: "that bounds the number of relators by the dimension, for every class; this computes the dimension for the class of all groups and draws a consequence for finite quotients"
  density-random-simple-quotient-first-moment-diverges: "that shows that the expected number of finite simple quotients is infinite, so counting quotients cannot work; this counts the finitely many traces of their kernels on words of one length"
---

**Setting** as in `dimension-of-a-target-bounds-its-last-map`: `F` is free on `M >= 2` generators, `q = 2M-1`, `l` is odd, and `v_l(Φ)` is the dimension of a set `Φ` of proper normal subgroups of `F`.

**Theorem 1.** Let `Φ` be the set of all proper normal subgroups of `F`. Then `v_l(Φ) = q^((1/2 + o(1)) l)`.

So the critical density `1/2` of random groups is the exponent of a dimension. The upper half is a count: which words of length `l` are trivial in a group is determined by which elements of the ball of radius `(l+1)/2` coincide. With Theorem 1 of the prerequisite this shows again that random groups are trivial above density `1/2`. The lower half uses that they are infinite below (Gromov; Ollivier,
https://arxiv.org/abs/math/0301187, theorem on quotients by random reduced words).

**Definition.** Fix `M`. For a class `P` of groups let `dim(P)`, which depends on `M`, be the lower limit, over odd `l`, of `log v_l(Φ_P) / (l log q)`, where `Φ_P` is the set of kernels of nontrivial maps from `F` to groups in `P`. So `dim(P) <= 1/2` for every class.

**Theorem 2.** Let `P` be a class of groups with `dim(P) < 1/2`. Then for every `d` with `dim(P) < d < 1/2` there are infinitely many `l` for which the random group at density `d` is an infinite torsion-free hyperbolic group without nontrivial homomorphism to a group in `P`, with probability tending to `1` along these `l`.

**Corollary (finite groups).** For the class of finite groups, `v_l` is the VC dimension of the kernels of the maps from `F` onto finite simple groups. If `dim(finite groups) < 1/2` for some `M`, then there are torsion-free hyperbolic groups without nontrivial finite quotients. If there are no such groups, then for every `M >= 2`, every `ε > 0` and every odd `l >= l_0(M, ε)` there are at least `q^((1/2-ε) l)` reduced words of length `l` with this property: whichever of them we want to be
trivial, and the others not, some map from `F` onto a finite simple group does exactly this.

**Remark on the condition "if there are no such groups" in the Corollary.** (This condition is now known to fail (`kazhdan-hyperbolic-group-with-no-sofic-quotient` is torsion-free and has no nontrivial finite quotient; see also `torsion-free-non-residually-finite-hyperbolic-group`, OpenAI, September 2026, a preprint with a Lean proof), so what follows from it here says nothing; it is kept as written.)

**What this is good for.** Whether every hyperbolic group is residually finite is an old question, and the answer is no (`torsion-free-non-residually-finite-hyperbolic-group`, OpenAI, September 2026, a preprint with a Lean proof). The corollary gives a combinatorial statement about finite simple groups that would give another proof. Kapovich and Wise (J. Algebra 223 (2000) 562–583) and Olshanskii showed that if some hyperbolic group is not residually finite, then some non-elementary hyperbolic group has no nontrivial finite quotient. By Theorem 2 of the prerequisite, applied to the adjoint representation, for finite simple groups of Lie type of bounded rank in one characteristic, and by counting maps for groups of order at most `exp(q^(cl))` with `c < 1/2`, the dimension is small. What remains are
alternating groups, classical groups of rank exponential in `l`, and groups of smaller rank in characteristic larger than `exp(q^(cl))`.

**What is not claimed.** We do not know `dim` for finite groups. At densities below `1/6` random groups are residually finite (Ollivier and Wise; Agol), so it is at least `1/6`. For `M >= 3` generators it is at least `log M / (4 log(2M-1))`, which is more and tends to `1/4` as `M` grows (`finite-group-dimension-is-near-a-quarter-or-more`).
