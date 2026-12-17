---
rg: 2
id: relator-map-is-never-open-at-models-of-perfect-groups-pf
kind: route
title: "Conjugation is a direction in which the relators hardly move, and in finite dimension a square system with such directions isn't onto at a low price"
target: relator-map-is-never-open-at-models-of-perfect-groups
requires: []
---

Let `M ≥ 1` be the length of the longest relator. Write `e, d, c, L` for `e(U), d(U), c(U), L_U`.

**1. Counting.** As `G` is perfect, the exponent sums of the relators generate `Z^S`, so `|R| ≥ |S|`. Suppose `c > 0`. Then `L` is onto. The real dimension of `u(n)` is `n^2`, so `|S| n^2 ≥ |R| n^2`. Hence `|R| = |S|`, and `L` is a bijection whose inverse has norm at most `1/c`. In particular `c = 0` if there are more relators than generators. If `c = 0`, the inequality is trivial, so let `c > 0`.

**2. Conjugation.** Let `X` be in `u(n)` and `Z_X = (X - U_s X U_s*)_s`. As

    exp(tX) U_s exp(-tX) = exp( t(X - U_s X U_s*) + O(t^2) ) U_s,
    r( exp(tX) U exp(-tX) ) = exp(tX) r(U) exp(-tX) = exp( t(X - r(U) X r(U)*) + O(t^2) ) r(U),

we have `L(Z_X) = (X - r(U) X r(U)*)_r`. Its norm is at most `2e ||X||`. So `||X - U_s X U_s*|| ≤ (2e/c) ||X||` for all `s` and `X`.

**3. The generators are nearly scalars.** Let `x, y` be orthogonal unit eigenvectors of `U_s` with eigenvalues `a, b`, and `X = i(xy* + yx*)`. Then `||X|| = 1`, and `X - U_s X U_s* = i( (1 - a b̄) xy* + (1 - b ā) yx* )` has norm `|1 - a b̄| = |a - b|`. So any two eigenvalues of `U_s` are within `D = 2e/c` of each other. Let `z_s` be one of them. Then `||U_s - z_s|| ≤ D`.

**4. They are nearly 1.** Each relator `r` has at most `M` letters, so `|r(z) - 1| ≤ ||r(z) - r(U)|| + e ≤ MD + e`. The matrix of exponent sums is square, and its rows generate `Z^S`, so it has an inverse `B` with integer entries. As the `z_s` are complex numbers, `z_s` is the product of the `r(z)^(B_sr)` over all `r`. Let `q` be the largest sum of `|B_sr|` over `r`. Then `|z_s - 1| ≤ q(MD + e)`.

**5. Together.** So `d ≤ D + q(MD + e)`. The derivative of a word with at most `M` letters is a sum of at most `M` terms of norm at most `||A||`, so `||L|| ≤ M`, and `c ≤ M`. Hence `e ≤ M e/c`, and

    d ≤ (2 + 2qM + qM) e/c = (2 + 3qM) e/c.     QED
