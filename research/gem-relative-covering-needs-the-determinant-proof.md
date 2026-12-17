---
rg: 2
id: gem-relative-covering-needs-the-determinant-proof
kind: route
title: "The lift of small rank is unique, so its determinant is an invariant; a commutator without determinant brings back the covering lemma of Schneider and Thom"
target: gem-relative-covering-needs-the-determinant
requires: []
---

## Quoted

From J. Schneider and A. Thom, *A note on the normal subgroup lattice of ultraproducts of finite quasisimple groups*, Proc. AMS 149 (2021), 1929-1942, arXiv:1709.06286, for `SL_n(q)`, `n >= 2`,
`(n,q)` not `(2,2)` or `(2,3)`:

- **(A) Lemma 6** (from Liebeck and Shalev). There is an absolute `c > 0` such that every element of `SL_n(q)` is a product of exactly `k` conjugates of `h`, for each noncentral `h` and each whole number `k >= c n/rho(h)`.
  (The arXiv text prints the hypothesis on `h` with a misprint; "noncentral" is meant.)
- **(B) Lemma 7**, used with `epsilon = 1/2`. There are absolute `C_0, D > 0` such that for noncentral `h_1` with `rk(h_1 - 1) <= n/2` and any `h_2` in `SL_n(q)`, the element `h_2` is a product of `k` conjugates of `h_1` for every
  whole number `k >= max(C_0 rk(h_2 - 1)/rk(h_1 - 1), D)`. We use it only when `rk(h_2 - 1) <= n/8`.

Notation as in the claim: `rho`, `N(x;h)`, `h~`. Conjugates in `PSL_n(q)` lift to conjugates in `SL_n(q)`, up to scalars.

**Lifts.** `rho(xy) <= rho(x) + rho(y)` and `rho(x^(-1)) = rho(x)`. If `rk(y - 1) < n/2` and `rk(nu y - 1) < n/2` with `nu != 1`, then `y` has two different eigenvalues with eigenspaces of dimension above `n/2`, which is
impossible. So `h~` is unique. If `H` in `SL_n(q)` is a lift of `h` and `h~ = lambda^(-1) H`, then `det(h~) = lambda^(-n)`. The lift of `h^(-1)` is the inverse of `h~`.

## Item 1

`lambda diag(lambda^(-n), 1, ..., 1)` has determinant `1`, so `x` is defined, and `rho(x) = rho(t) = 1`. Let `x` be a product of `m` conjugates of `t` and `t^(-1)`. Lifting gives
`lambda diag(lambda^(-n), 1, ..., 1) = nu T_1 ... T_m` with transvections `T_i` and a scalar `nu`. Taking determinants, `nu^n = 1`. So `lambda/nu != 1`. The matrix `T_1 ... T_m - 1` has rank at most `m`, and it equals
`(lambda/nu) diag(lambda^(-n), 1, ..., 1) - 1`, which has rank at least `n - 1`. So `m >= n - 1`.

*Class sizes.* Let `P = (q^n - 1)/(q - 1)`, so `q^(n-1) <= P <= 2 q^(n-1)`. For `n >= 3` there are `P (q^(n-1) - 1)` transvections, all conjugate in `SL_n(q)`. The conjugates of `diag(lambda^(-n), 1, ..., 1)` correspond to a line and a
complementary hyperplane, so there are `P q^(n-1)`. By uniqueness of `h~` (here `1 < n/2`) nothing is identified in `PSL_n(q)`. So the class of `x` has at most `2 q^(2n-2)` elements and that of `t` at least
`q^(n-1)(q^(n-1) - 1)`. As `q >= 3` and `n >= 3`, the square of the second number is larger than the first. QED

Such `lambda` exists exactly if `q - 1` does not divide `n`. For `q >= 4` this holds for infinitely many `n`; for `q = 3` it holds for all odd `n`.

## Two lemmas for item 2

**Lemma 1 (a commutator without determinant).** Let `rho(h) = r <= n/4`. Then there is `g` in `SL_n(q)` such that `h' = h~ g h~^(-1) g^(-1)` satisfies `det h' = 1` and `rk(h' - 1) = 2r`. Its image is a product of a conjugate of
`h` and a conjugate of `h^(-1)`.

*Proof.* Write `h~ = 1 + A`, `rk A = r`, `I = im A`, `K = ker A`.
- Choose a subspace `M` of dimension `2r` that contains `I` and a complement of `K`. Then `dim(K cap M) = r`. Let `M_0` be a complement of `K cap M` in `K`; it has dimension `n - 2r`, and `V = M + M_0` is a direct sum.
- As `2r <= n - 2r`, write `M_0 = M' + M_1` (direct) with `dim M' = 2r`. Let `g` exchange `M` and `M'`, by an isomorphism `M -> M'` and an isomorphism `M' -> M`, and be the identity on `M_1`. Scaling one basis vector in the
  second isomorphism makes `det g = 1`.
- `g I` lies in `M'` and `I` lies in `M`, so `I cap gI = 0`. `K` contains `M' + M_1`, and `gK` contains `g M' = M`. So `K + gK = V`, and `K cap gK` has codimension `2r`.
- `h' - 1` has the rank of `h~ g - g h~ = A g - g A`, hence that of `A - g A g^(-1)`. If this kills `v`, then `Av = g A g^(-1) v` lies in `I cap gI = 0`, so `v` lies in `K cap gK`. So the rank is `2r`. QED

**Lemma 2 (elements with determinant 1).** There is an absolute `C_1` such that for `h != 1`, `r = rho(h)`, and every `x` that has a lift `X` in `SL_n(q)` with `rk(X - 1) = s`:
`N(x;h) <= C_1 (1 + s/r)`.

*Proof.* If `r >= n/8`, (A) gives `N <= 8c + 1`. Let `r < n/8`. If `s > n/8`, (A) gives `N <= c n/r + 1 <= 8c s/r + 1`. If `s <= n/8`, take `h'` from Lemma 1. Its rank `2r` is at most `n/4`, so (B) applies to `h_1 = h'` and
`h_2 = X`: `X` is a product of at most `max(C_0 s/(2r), D) + 1` conjugates of `h'`, and each of them is a product of two conjugates of `h` and `h^(-1)`. QED

## Item 2

Let `r = rho(h)`, `s = rho(x)`, `N = N(x;h)`. Always `N >= 1`, `N >= s/r` because `rho` is subadditive, and `N <= c n/r + 1` by (A).

*If `r >= n/2` or `s >= n/2`.* In the first case `1 <= N <= 2c + 1` and `1 <= n/r <= 2`. In the second case `N >= s/r >= n/(2r)` and `N <= c n/r + 1 <= (c + 1) n/r`. This is the second line of item 2.

*If both are below `n/2`.* Let `delta = det(h)`, `epsilon = det(x)`, and `k` as in the claim. Put `E = 1 + s/r + min(k, n/r)`.

- **Upper bound.** If `k > n/r`, then `N <= c n/r + 1 <= (c + 1) E`. If `k <= n/r`, choose `j` with `|j| = k` and `delta^j = epsilon`. Then `X' = x~ h~^(-j)` has determinant `1` and `rk(X' - 1) <= s + k r`. By Lemma 2 its image is a
  product of at most `C_1 (1 + s/r + k)` conjugates of `h^(+-1)` (if the image is `1`, of none). So `N <= k + C_1 (1 + s/r + k) <= (C_1 + 1) E`.
- **Lower bound.** Let `x` be the product of `N` conjugates of `h^(+-1)`. The product `Y` of the lifts `h~^(+-1)`, conjugated in the same way, satisfies `rk(Y - 1) <= N r`, and `Y = nu x~` for a scalar `nu`.
  If `nu != 1`, then `rk(Y - 1) >= n - s > n/2`, because `nu != 1` is an eigenvalue of `Y` with an eigenspace of dimension at least `n - s`. So `N > n/(2r)`.
  If `nu = 1`, the determinant gives `delta^j = epsilon` with `|j| <= N`, so `N >= k`.
  In both cases `N >= min(k, n/r)/2`. With `N >= 1` and `N >= s/r` this gives `4N >= E`. QED

## Item 3

Let `A`, `B` be lifts of `a`, `b` to `GL_n(q)` with `rk(A - 1) = rho(a)` and `rk(B - 1) = rho(b)`. Then `X = A B A^(-1) B^(-1)` has determinant `1`, and `X - 1` has the rank of `AB - BA = (A - 1)(B - 1) - (B - 1)(A - 1)`. This is
`A - B A B^(-1)` times `B`, so the rank is at most `2 rho(a)`, and in the same way at most `2 rho(b)`. Lemma 2 gives the first statement. The second follows, because a product of `m` conjugates of `h^(+-1)` has length at most `m L(h)`. QED

## Which parts rest on what

Item 1 uses only linear algebra. Lemma 1 and the lower bound in item 2 too. The upper bounds in items 2 and 3 rest on (A) and (B). Both statements were compared with the arXiv text by the reader of this
proof; the printed version was not seen.
