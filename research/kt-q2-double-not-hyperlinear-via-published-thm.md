---
rg: 2
id: kt-q2-double-not-hyperlinear-via-published-thm
kind: route
title: Apply the theorem of Alekseev--Liu--Thom to the explicit Kun--Thom pairs over F_2
target: kt-q2-double-is-not-hyperlinear
requires: [infranormal-kazhdan-doubles-are-not-hyperlinear, kun-thom-nonsofic-wreath]
---

Let `r, d >= 3` and `q = 2`. Theorem E of Kun--Thom, recorded in `kun-thom-nonsofic-wreath`, says that `Gamma = EL_r(F_2[x_1..x_d])` and
`G = EL_r(F_2[x_1^(+-1)..x_d^(+-1)]) rtimes SL_d(Z)` have property (T), and that `Gamma` is infranormal and not normal in `G`. By
`infranormal-kazhdan-doubles-are-not-hyperlinear`, `G *_Gamma G` is not hyperlinear. QED

This gives a second route, from the preprint arXiv:2609.37761, to the nonhyperlinear witness of `non-hyperlinear-group`. It does not use
the binary wreath or the wreath--double equivalence. It is not mathematically independent of the first route: both rest on internality of
commutants of Kazhdan groups.
