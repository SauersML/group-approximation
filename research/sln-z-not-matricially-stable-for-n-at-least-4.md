---
rg: 2
id: sln-z-not-matricially-stable-for-n-at-least-4
kind: claim
title: SL_n(Z) is not operator-norm stable for any n at least 4
distinct_from:
  sl4z-is-not-matricially-stable: that is the case n = 4; this covers every n at least 4, with a different torsion element for n = 5 and for n at least 6.
  sln-z-flexibly-hs-stable: that is flexible stability in the normalized Hilbert-Schmidt norm, a different norm and a different notion; nothing here bears on it.
---
Let `n ≥ 4`. There are maps `φ_j : SL_n(Z) -> U(k_j)` with `‖φ_j(st) − φ_j(s)φ_j(t)‖ -> 0` for all `s, t`, in operator
norm, such that no homomorphisms `π_j : SL_n(Z) -> U(k_j)` satisfy `‖φ_j(s) − π_j(s)‖ -> 0` for every `s`. The same holds
after adding homomorphisms as direct summands to `φ_j`.

This is stability in the pointwise sense: the defects tend to 0 for each pair `s, t`, not uniformly. In the uniform sense `SL_n(Z)`
is stable for every `n ≥ 3` (Burger-Ozawa-Thom, as quoted in Dadarlat's survey, Rev. Roumaine Math. Pures Appl. 69 (2024), Section 3).

**What it rests on.** The general theorem `qd-gamma-weak-stability-kills-centralizer-h-even`. That theorem cites
Dadarlat, arXiv:2007.12655, Theorems 4.1 and 4.6, and its obstruction half is due to Weinberger, Wu and Yu,
arXiv:2610.17196, Theorem 5.2. The proof is not constructive: it gives no explicit `φ_j`.

**What was known, by range of `n`** (checked 2026-12-15).
- **`n ≥ 16`:** stated and proved by Bader-Lubotzky-Sauer-Weinberger, arXiv:2303.08943, Proposition 4.2, for every lattice
  in `SL_n(R)`, by a class in `H^14`.
- **`7 ≤ n ≤ 15`:** not found stated, but it follows from two published theorems. Brown, arXiv:2309.12753, Theorem 1.1 (iv)
  with `g = 7`, shows that `ω^5 ∧ ω^9` is nonzero in `H^14(SL_n(Z); R)` for every `n ≥ 7`; he notes that the statement
  also appears in Franke's work. Dadarlat, arXiv:2007.12655, Theorem 1.1, turns nonzero even cohomology into instability.
- **`n = 6`:** follows in the same way from `H^8(SL_6(Z); Q) ≠ 0` (Elbaz-Vincent-Gangl-Soulé, arXiv:1001.0789, Theorem 7.3).
- **`n = 4` and `n = 5`:** no source was found, and Dadarlat's theorem on the whole group does not apply. The rational
  cohomology lives in degrees 0, 3 (Lee-Szczarba) and 0, 5 (Elbaz-Vincent-Gangl-Soulé). Here the torsion centralizers are
  needed. These two are the only cases that may be new.
- **`n = 2`:** `SL_2(Z)` is virtually free, hence stable (Eilers-Shulman-Sørensen).

Bader-Lubotzky-Sauer-Weinberger also write that they believe non-uniform lattices in simple Lie groups other than `SL_2(R)`
are not operator stable, and that they "can show it in many cases by some ad hoc arguments". For subgroups of finite index they
prove more: every lattice in `SL_3(R)` has one that is unstable, with all its finite-index subgroups (Corollary 3.7), and
`SL_n(Z)` has an unstable one for every `n ≥ 3` (Proposition 4.3). That does not decide `SL_n(Z)` itself.

Searched for `n = 4, 5`: the web, the arXiv listing for operator-norm and matricial stability, the OpenAI catalog of
11 December 2026, and arXiv:2610.17196, 2612.12327, 2611.41291 and 2610.21080. Agent `ga-audit` searched separately on the
same day and found no source either.

**Checks.** Three fresh agents reviewed the proof (`research-reviews/`). Agent `ga-audit` then read the general theorem, the
centralizers for `n = 4`, `n = 5` and `n ≥ 6`, and the routes to `laurent-sl4-not-matricially-stable-for-q-at-least-4` and
`mod-s2-is-not-point-norm-matricially-stable`, which the three reviews had not covered. It found no gap. The older cited
papers (Kasparov, Baum-Connes, Lück-Oliver, Tu, Guentner-Higson-Weinberger, Thom) were not opened by anyone.

**The case n = 3 is not decided.** The method is silent there. The nontrivial finite orders in `SL_3(Z)` are 2, 3, 4 and 6.
An involution has eigenvalues
`1, -1, -1`, so its centralizer is commensurable with `GL_2(Z)` and virtually free. Elements of order 3, 4 and 6 have
three distinct eigenvalues `1, z, z̄` and finite centralizers. `H^*(SL_3(Z); Q) = Q` by Soulé, as quoted in the
introduction of arXiv:1001.0789. So every cohomology group that this obstruction uses is zero.

**What it does not say.** Instability does not decide whether `C*_r(SL_4(Z))` is MF. It only closes the route to that
question through stability. The weaker statement `sl4z-corona-representations-have-block-sl2-norm-four` is unaffected.
