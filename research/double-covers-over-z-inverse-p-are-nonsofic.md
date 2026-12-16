---
rg: 2
id: double-covers-over-z-inverse-p-are-nonsofic
kind: claim
title: For every prime p and d >= 6 the preimage of SL(d,Z[1/p]) in the double cover of SL(d,R) is not sofic, and likewise for Sp(2g,Z[1/p]) and every nontrivial connected finite cover of Sp(2g,R), g >= 5 (given Thom's preprint)
distinct_from:
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that is about the preimage of Sp(2g,Z) in the universal cover and its quotients by mZ, m >= 3; the double cover, m = 2, is residually finite over Z and becomes nonsofic only over Z[1/p].
  hill-extensions-over-sl6z-are-nonsofic: those are extensions of deep finite-index subgroups of SL(d,Z) that come from cohomology; these are the preimages of the arithmetic group in the topological double cover.
---

**Setting.** `p` is a prime. For `d >= 3` the fundamental group of `SL(d,R)` has order 2; let `SL~(d,R)` be the universal cover. For `g >= 1` the fundamental group of `Sp(2g,R)` is infinite cyclic; for `m >= 2` let `Sp^(m)(2g,R)` be the connected `m`-fold cover, so that `Sp^(2)(2g,R)` is the metaplectic group.

**Statement.**

1. Let `Upsilon` have finite index in `SL(d,Z[1/p])`, `d >= 3`, or in `Sp(2g,Z[1/p])`, `g >= 2`. Then the preimage of `Upsilon` in `SL~(d,R)`, or in `Sp^(m)(2g,R)`, `m >= 2`, is not residually finite. (This is by the method of Deligne; a proof is given.)
2. Given `thom-uniform-lifts-along-kazhdan-subgroups`: if `d >= 6`, or `g >= 5`, then this preimage is not sofic. It is finitely presented and has property (T).
3. Given the same: `SL~(d,R)`, `d >= 6`, and `Sp^(m)(2g,R)`, `g >= 5`, `m >= 2`, are not sofic as discrete groups.

**Why Z[1/p] and not Z.** The preimage of `SL(d,Z)` in `SL~(d,R)` is residually finite, and so is that of `Sp(2g,Z)` in the metaplectic group. By the product formula the real double cover, restricted to rational points, is the product of the `l`-adic double covers over all primes `l`, and these split over open compact subgroups. If `p` is inverted, the factor at `p` is no longer visible in finite quotients.

**Trust.** Items 2 and 3 use Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), through the theorems on extensions over `Z[1/p]`. Item 1 uses the congruence subgroup theorem of Bass, Milnor and Serre for rings of `S`-integers, and the determination of the topological central extensions of `SL(2,Q_l)` by Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHES 35 (1968), 5--70. Deligne's paper is *Extensions centrales non residuellement finies de groupes arithmetiques*, C. R. Acad. Sci. Paris 287 (1978), 203--208; it was not opened, which is why a proof is given.

**A shorter proof of item 1**, pointed out by the referee. Moore's Theorem 12.3 says that a topological central extension of the restricted product of the `G(K_w)`, `w not in S'`, that splits over `G(K)` is trivial, if `S'` contains a place that is not complex. A virtual splitting over `Z[1/p]` gives an extension of the adelic group away from `p` and infinity with the same restriction to `G(Q)` as the real cover. The difference of the two is an extension of the adelic group away from `p` that splits over `G(Q)`. So it is trivial, and so is the real cover. This also uses Section 1 of the proof, and so the congruence subgroup theorem.

**What was known, and another route.** For `m >= 3` item 2 for `Sp` follows from Thom's result over `Z` (`thom-deligne-extensions-nonsofic-in-genus-at-least-5`), because soficity passes to subgroups and to groups that contain a sofic group with finite index. The case `m = 2` and the case of `SL(d)` are different, since these covers are residually finite over `Z`. For `SL(d)` there is an example of Millson, cited after Stover, https://arxiv.org/abs/2407.07680: for certain real quadratic fields, with ring of integers `O`, the preimage of `SL(n,O)`, `n >= 3`, in `SL~(n,R)` is not residually finite. With `finite-by-sl6-number-ring-lattice-sofic-iff-rf` this gives a second proof that `SL~(d,R)` is not sofic for `d >= 6`.

This is not a priority claim. Web searches on 2026-12-15, by the author and by the referee, found nothing on soficity of these groups beyond what follows from Thom's preprint. That preprint also announces stability for arithmetic subgroups of relative rank at least three over number fields. Together with Millson's example this would probably overlap with the statement on `SL~(d,R)`.
