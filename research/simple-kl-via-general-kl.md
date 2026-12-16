---
rg: 2
id: simple-kl-via-general-kl
kind: route
title: The general theorem applied to two-generator simple groups
target: kl-holds-over-two-generator-simple-groups
requires: [kervaire-laudenbach-nonsingular-conjecture, kl-cyclic-orbit-perfect-kernel]
---

Let `S` be a two-generator infinite nonabelian simple group and let `w` in `S * <t>` have
`deg_t(w) = m >= 1`. By `kervaire-laudenbach-nonsingular-conjecture` the map `S -> (S * <t>)/<<w>>` is
injective. By `kl-cyclic-orbit-perfect-kernel` the denominator of `Q_w = N_m/<<w, alpha(w), ...>>` is the
normal closure `<<w>>` in `S * <t>`, so `Q_w` is a subgroup of `(S * <t>)/<<w>>`. It contains the image of
`S`, since `S` lies in `N_m`. That image is isomorphic to `S`, so `Q_w != 1`.
