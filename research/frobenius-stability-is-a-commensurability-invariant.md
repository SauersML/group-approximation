---
rg: 2
id: frobenius-stability-is-a-commensurability-invariant
kind: claim
title: For finitely presented groups, stability in the Frobenius norm, and in every unnormalized Schatten p-norm with 1 < p < infinity, passes to subgroups of finite index and to overgroups of finite index
distinct_from:
  rf-frobenius-stable-kazhdan-group-without-t2: that proves stability of one index-two overgroup of Sp_2g(Z) by lifting to the universal cover; this proves it for every overgroup of finite index of every stable group, and also the converse.
  schatten-stability-always-has-a-linear-rate: that is the self-improvement theorem used here as a black box.
---
**Statement.** Let `1 < p < infinity`, let `Gamma` be a finitely presented group and `Lambda` a
subgroup of finite index. Then `Gamma` is stable in the unnormalized Schatten `p`-norm if and only
if `Lambda` is. So two finitely presented groups that have isomorphic subgroups of finite index are
both stable or both not stable.

For `p = 2` this is Frobenius stability.

**What it is good for.** `(T_2)` is not a commensurability invariant: `Sp_2g(Z)` with `g >= 3` has
it, and its overgroup `GSp_2g(Z)` of index two does not
(`rf-frobenius-stable-kazhdan-group-without-t2`). Stability is one. This explains why such
examples exist: every group that contains a finitely presented stable group with finite index is
stable, whatever its second cohomology with finite-dimensional coefficients is.

**The operator norm is different.** S. Eilers, T. Shulman and A. P. W. Sørensen, arXiv:1808.06793, induce
almost representations in the same way. They show that stability in the operator norm does not pass
to subgroups of finite index. So the claim is false for `p = infinity`.

**Limits.** Nothing is claimed for passing from `Gamma/N` to `Gamma` when `N` is a finite normal
subgroup. From `Gamma` to `Gamma/N` it is Lemma 2.13 of Bader--Lubotzky--Sauer--Weinberger,
arXiv:2303.08943, in the Frobenius case. We found no earlier proof in arXiv and web
searches on 2026-12-15. For uniform stability with linear estimates a statement of this kind is
Lemma 3.0.1 in arXiv:2301.00476; the notion of stability there is different.
