---
rg: 2
id: el80-over-double-ring-is-not-char-zero-linear-sofic
kind: claim
title: The group EL_80(F_(2^20)[D]) over a Kun--Thom double D is not linear sofic in characteristic zero (Elek)
distinct_from:
  binary-leavitt-units-not-char-zero-linear-sofic: that is a finitely presented simple witness from this repository; this is the witness of the source, an elementary group over the group ring of a nonhyperlinear double.
  kt-q2-double-is-not-hyperlinear: that is the nonhyperlinearity of the double D itself; this turns it into the absence of rank models for a larger group.
---

Let `H = EL_3(F_2[x_1,x_2,x_3])`, `G = EL_3(F_2[x_1^(+-1),x_2^(+-1),x_3^(+-1)]) rtimes SL_3(Z)` with the monomial action, `D = G *_H G`, and

```text
Gamma = EL_80( F_(2^20)[D] ).
```

Then `Gamma` is finitely generated and is not linear sofic over any field of characteristic zero.

More generally, let `q = 2^20`, `m >= 8d`, and let `L` be a perfect group that is generated as a monoid by `d - 1` elements. If
`EL_m(F_q[L])` is linear sofic over some field of characteristic zero, then `L` is hyperlinear.

**Source.** *A group which is not linearly sofic*, author line "GPT-6.3 Astra, with minor help of Gabor Elek",
https://github.com/GaborElek/non-linearly-sofic, 14 December 2026: Theorem 1 and Corollary 8. Not refereed. The Lean 4 file in that
repository states Theorem 1 under the hypothesis that `D` is not hyperlinear; it was not built here. The input that `D` is not
hyperlinear is Alekseev--Liu--Thom, arXiv:2609.37761v2, Corollary C and Section 6, after the manuscript of Jihao Liu
(20 September 2026) and the conditional construction of Thom, arXiv:2609.27795.

**Rests on** the internality theorem (`kazhdan-commutants-are-internal`) through the nonhyperlinearity of `D`. If it fails, the first statement is open again; the general
statement about `L` does not use it.
