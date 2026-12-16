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

**What it rests on.** The general theorem `qd-gamma-weak-stability-kills-centralizer-h-even`. That theorem cites
Dadarlat, arXiv:2007.12655, Theorems 4.1 and 4.6, and its obstruction half is due to Weinberger, Wu and Yu,
arXiv:2610.17196, Theorem 5.2. The proof is not constructive: it gives no explicit `φ_j`.

**What was known.** Bader-Lubotzky-Sauer-Weinberger, arXiv:2303.08943, Proposition 4.2, treat every lattice in
`SL_n(R)` for `n ≥ 16`, by a class in `H^14`, and write that they expect non-uniform lattices other than those of
`SL_2(R)` to be unstable. `SL_2(Z)` is virtually free, hence stable (Eilers-Shulman-Sørensen).
- The cases `n = 6` and `n = 7` already follow from Dadarlat's theorem on the cohomology of the whole group, because
  `H^8(SL_6(Z); Q)` and `H^14(SL_7(Z); Q)` are nonzero (Elbaz-Vincent-Gangl-Soulé, arXiv:1001.0789, Theorem 7.3). The same
  may be true for other `n` between 8 and 15.
- For `n = 4` and `n = 5` the rational cohomology of the whole group is zero in positive even degrees: it lives in
  degrees 0, 3 (Lee-Szczarba) and 0, 5 (same theorem). There the torsion centralizers are essential.

On 2026-12-15 no source stating instability was found for `4 ≤ n ≤ 15`: searched were the web, the arXiv listing for operator-norm and matricial stability, the OpenAI
catalog of 11 December 2026, and arXiv:2610.17196, 2612.12327, 2611.41291 and 2610.21080.

**The case n = 3 is not decided.** The method is silent there. The nontrivial finite orders in `SL_3(Z)` are 2, 3, 4 and 6.
An involution has eigenvalues
`1, -1, -1`, so its centralizer is commensurable with `GL_2(Z)` and virtually free. Elements of order 3, 4 and 6 have
three distinct eigenvalues `1, z, z̄` and finite centralizers. `H^*(SL_3(Z); Q) = Q` by Soulé, as quoted in the
introduction of arXiv:1001.0789. So every cohomology group that this obstruction uses is zero.

**What it does not say.** Instability does not decide whether `C*_r(SL_4(Z))` is MF. It only closes the route to that
question through stability. The weaker statement `sl4z-corona-representations-have-block-sl2-norm-four` is unaffected.
