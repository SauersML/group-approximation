---
rg: 2
id: berlai-doubles-nonhyperlinear-if-sln-z-flexibly-hs-stable
kind: claim
title: If SL_d(Z), d >= 3, or Sp(2g,Z), g >= 3, is flexibly Hilbert-Schmidt stable, then Berlai's amalgams and HNN extensions of SL_n(Z[1/p]) over free groups F_r are not hyperlinear for n >= d, respectively n >= 2g
distinct_from:
  berlai-doubles-over-free-groups-are-nonsofic: that is the sofic half, from stability in permutations; this is the hyperlinear half, from stability in the normalized Hilbert-Schmidt norm.
  hnn-over-codense-kazhdan-subgroup-not-hyperlinear: that needs the edge group to have the same invariant vectors as the stable group in every finite-dimensional representation; here the edge group lies in a block SL_2(Z) and does not.
  sln-z-flexibly-hs-stable: that is one of the two open hypotheses; this is a consequence of it.
  sp2g-z-flexibly-hs-stable: that is the other open hypothesis; this is a consequence of it.
---
**The groups** are `G_r` and `Gamma_r` of `berlai-doubles-over-free-groups-are-nonsofic` (Berlai, https://arxiv.org/abs/1501.02893, Section 4.2 and Question 4.4), with `n >= 3`, `r >= 2` and any prime `p`.

**Flexibly Hilbert-Schmidt stable** is meant as in Dogon and Vigdorovich, https://arxiv.org/abs/2506.20843, Definition 1.2 (they say only "Hilbert-Schmidt stable"): for every asymptotic homomorphism `f_k : Q -> U(d_k)` in the normalized Hilbert-Schmidt norm there are representations `rho_k : Q -> U(D_k)`,
`D_k >= d_k`, such that the normalized Hilbert-Schmidt norm on `C^(D_k)` of `(f_k(g) + 0) - rho_k(g)` tends to 0 for every `g`, where `f_k(g) + 0` is the direct sum with the zero matrix.

**Statement.**
1. If `SL_d(Z)` is flexibly Hilbert-Schmidt stable for some `d` with `3 <= d <= n`, then `G_r` and `Gamma_r` are not hyperlinear, for every `r >= 2` and every `p`.
2. The same holds if `Sp(2g,Z)` is flexibly Hilbert-Schmidt stable for some `g` with `6 <= 2g <= n`.

So if one of these groups is hyperlinear, then none of the groups `SL_d(Z)`, `3 <= d <= n`, and `Sp(2g,Z)`, `6 <= 2g <= n`, is flexibly Hilbert-Schmidt stable.

**What is open.** Neither hypothesis is proved in a paper we know (`sln-z-flexibly-hs-stable`, `sp2g-z-flexibly-hs-stable`). Thom's preprint, https://arxiv.org/abs/2612.24298, p. 11, says that Alon Dogon has proved flexible Hilbert-Schmidt stability of `Sp(16,Z)`; that work is marked "in preparation" and no proof is available.
If it is confirmed, item 2 with `g = 8` shows that `G_r` and `Gamma_r` are not hyperlinear for `n >= 16`. Until then the hyperlinear half of Berlai's question stays open. Corollary C of Alekseev, Liu and Thom, which has no stability hypothesis, does not apply (`berlai-doubles-contain-no-infranormal-kazhdan-double`). A proof that one of these groups is hyperlinear would have to refute stability as in the last sentence of the statement.

**Credit.** The method is that of `hnn-over-codense-kazhdan-subgroup-not-hyperlinear`. The changes are that the element `b^16` replaces co-density, and that the base group may be larger than the stable group. The use of `Sp(2g,Z)` was suggested by the reviewer. No priority is claimed.
