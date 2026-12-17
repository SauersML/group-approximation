---
rg: 2
id: squaring-map-kills-marks-without-fd-representations-proof
kind: route
title: "Iterate the substitution: the error squares, the size stays, and the unitary group is compact"
target: squaring-map-kills-marks-without-fd-representations
requires: []
---

**Part 1.** `psi(r)` is a product of finitely many commutators `[a,b]` with `a, b` in `R`, or inverses of such. Each of these `a` and `b` is a product of finitely many conjugates of elements of `R_0` and their inverses. Conjugation doesn't change the distance from 1, and distances from 1 add up at most along a product. So `||a(U) - 1|| <= L d(U)` with one constant `L` for all of them. For unitary matrices

    ||[a,b] - 1|| = ||ab - ba|| = ||(a-1)(b-1) - (b-1)(a-1)|| <= 2 ||a-1|| ||b-1||.

For every word `v` we have `v(U') = psi(v)(U)`. So `||r(U') - 1|| = ||psi(r)(U) - 1|| <= C d(U)^2`, where `C` is `2 L^2` times the largest number of commutators needed.

**Part 2.** Write `psi(w) = f w f^-1 r_1` with `r_1` in `R`, and let `C'` be a number such that `r_1` is a product of at most `C'` conjugates of elements of `R_0` and their inverses. Let `d = d(U) <= 1/(2C)`, `U_0 = U` and `U_(k+1) = U_k'`, and `d_k = d(U_k)`. By part 1 and induction `d_k <= d 2^-k`. Since `w(U_(k+1)) = psi(w)(U_k)`,

    | ||w(U_(k+1)) - 1|| - ||w(U_k) - 1|| | <= ||r_1(U_k) - 1|| <= C' d_k.

All `U_k` lie in the compact space `U(n)^S`, so a subsequence converges to a tuple `V` with `d(V) = 0`. That is a unitary representation of `G` of dimension `n`, and by hypothesis `w(V) = 1`. Adding up the differences gives `||w(U) - 1|| <= C' (d_0 + d_1 + ...) <= 2 C' d`. QED
