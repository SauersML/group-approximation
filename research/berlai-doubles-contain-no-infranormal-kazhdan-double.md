---
rg: 2
id: berlai-doubles-contain-no-infranormal-kazhdan-double
kind: claim
title: Corollary C of Alekseev, Liu and Thom does not apply to Berlai's doubles and HNN extensions of SL_n(Z[1/p]) over free groups, nor to any subgroup of them
distinct_from:
  infranormal-kazhdan-doubles-are-not-hyperlinear: that is the theorem; this shows that its hypotheses fail for these groups and for all their subgroups.
  berlai-doubles-nonhyperlinear-if-sln-z-flexibly-hs-stable: that is a conditional theorem on the same groups by another method; this explains why the unconditional theorem does not replace it.
---
**Setting.** `Gamma = SL_n(Z[1/p])`, `n >= 3`, and `G_r = Gamma *_(F_r) Gamma`, `Gamma_r = < Gamma, t | t c t^(-1) = c for c in F_r >`, `r >= 2`, are as in `berlai-doubles-over-free-groups-are-nonsofic`. For `C <= A` let `P_C = {g in A : g C g^(-1) <= C}`. `C` is *infranormal* in `A` if `P_C` generates `A`.

**The theorem** (https://arxiv.org/abs/2609.37761, Corollary C, a preprint). If `A` and `C` are Kazhdan and `C` is infranormal and not normal in `A`, then `A *_C A` is not hyperlinear.

**Statement.**
1. `F_r` is not Kazhdan, and it is not infranormal in `Gamma`. So both hypotheses on the edge group fail for `G_r`.
2. No subgroup of `G_r` or `Gamma_r` is isomorphic to a double `A *_C A` with `C` Kazhdan, infranormal and not normal in `A`. Nothing is assumed about `A`.

**What does not follow.** This is no evidence that the groups are hyperlinear. It only says that Corollary C applies neither to these groups nor to a subgroup. Theorem B of the same paper asks for a spectral gap of the edge group in the given matrix ultraproduct, not for property (T). For `F_r` such a gap is known here in exact finite-dimensional representations of `SL_n(Z)`, not in
arbitrary matrix models of `G_r`; that is where stability is used in `berlai-doubles-nonhyperlinear-if-sln-z-flexibly-hs-stable`.
Even with such a gap, Theorem B gives only that the relative commutant is internal. Corollary C combines it with Theorem 1.3 of Thom, https://arxiv.org/abs/2609.27795, for infranormal subgroups, and `F_r` is not infranormal.
