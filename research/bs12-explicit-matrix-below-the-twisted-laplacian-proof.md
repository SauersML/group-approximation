---
rg: 2
id: bs12-explicit-matrix-below-the-twisted-laplacian-proof
kind: route
title: Pair the defect with the slow wave and complete the square
target: bs12-explicit-matrix-below-the-twisted-laplacian
requires: [frobenius-stability-is-a-ground-state-trace-bound]
---
Scalar products are linear in the first entry. `|x><y|` is the operator `v -> <v, y> x`. Norms of operators are Hilbert--Schmidt norms unless marked `op`.

**0. A form of the inequality.** Let `Psi` be a representation of a group on `H`, `phi : S -> U(k)`, and `W : C^k -> H` any linear map. For the vector `z = sum_x e_x (x) W e_x` one computes
`<Delta_phi z, z> = sum_s ||Psi(s) W - W phi(s)||^2` and `<(M^t (x) 1) z, z> = tr(M W^* W)`. (For the first, multiply `z - (phi^c(s) (x) Psi(s)) z` by the unitary `phi^c(s)^* (x) 1` and use
`phi^c(s)^* = phi(s)^t`.) Every vector of `C^k (x) H` has this form. So `M^t (x) 1 <= Delta_phi` means:

    tr(M W^* W) <= sum_s ||Psi(s) W - W phi(s)||^2   for all Psi and all W.                         (1)

**1. The defect passes through W.** From here on `S` is the image of the generator `t`, not the generating set. Let `A, S` be the images of `a, t` in a representation of `B`, so `S A = A^2 S`. Put `X = A W - W a` and `Y = S W - W T`, and
`G = ||X||^2 + ||Y||^2`. Computing `S A W = A^2 S W` in two ways gives

    W (T a - a^2 T) = X a T + A X T + A^2 Y - Y a - S X.                                            (2)

As `t a = a^2 t` and `c_(m-1)^2 = c_0`, we have `T f = cos(h) f + sin(h) e_(m-1)` and `(T a - a^2 T) f = sin(h)(1 - c_0) e_(m-1)`. Apply (2) to `f` and take the scalar product with
`W w`. Use `A^* W = W a^* - A^* X a^*`, `A^(*2) W = W a^(*2) - A^* X a^(*2) - A^(*2) X a^*` and `S^* W = W T^* - S^* Y T^*`. The result is

    sin(h)(1 - c_0) <W e_(m-1), W w> = l + q,
    l = <X f, W k1> + <X e_(m-1), W k2> + <Y f, W k3>,
    q = - <X T f, A^* X a^* w> - <Y f, A^* X a^(*2) w> - <Y f, A^(*2) X a^* w> + <X f, S^* Y T^* w>.

**2. Complete the square.** We have `||w||^2 <= 1 + 1/3`. So `|q| <= ||w|| (||X||^2 + 3 ||X|| ||Y||) <= 1.16 * 2.5 G <= 3 G`. The vectors `f` and `e_(m-1)` are orthogonal, so
`|l| <= G^(1/2) (sum_i ||W k_i||^2)^(1/2)`. As `3 L <= 1/2`,

    L sin(h)|1 - c_0| Re <W e_(m-1), W w> <= L |l| + L |q| <= G/2 + (L^2/2) sum_i ||W k_i||^2 + G/2.

This is (1) for the matrix `M`, since `<W x, W y> = tr(|x><y| W^* W)`.

**3. The trace.** `<e_(m-1), w> = 1`, so `tr M = L sin(h)|1 - c_0| - (L^2/2) sum_i ||k_i||^2`. We use
`|1 - c_j| <= 4 pi 2^(j-m)` and `|1 + c_(m-1)| <= 2 pi 2^(-m)`. The coefficient of `(t^* - 1 - a^*) w` at `e_j` is `w_(j-1) - (1 + conj(c_j)) w_j`. It is `(1 - conj(c_0))/2` for `j = 0`, `2^(-j-1)(1 - conj(c_j))` for
`1 <= j <= m-2`, and `2^(1-m) - (1 + conj(c_(m-1)))` for `j = m-1`. So each is at most `(2 + 2 pi) 2^(-m)`, and `||(t^* - 1 - a^*) w|| <= (2 + 2 pi) m^(1/2) 2^(-m)`. The coefficient of `k3` at `e_j` is
`(conj(c_(j+1)) - 1) w_j`, at most `4 pi 2^(-m)`. So `||k3|| <= 4 pi m^(1/2) 2^(-m)`. We have

    k1 = - (t^* - 1 - a^*) w - (1 - cos h)(1 + a^*) w + (1 - cos h) e_0 - sin(h) f,

so `||k1|| <= (2 + 2 pi) m^(1/2) 2^(-m) + 1.3 h <= 9.3 m^(1/2) 2^(-m)`; here we used that `e_0` and `f` are orthogonal, so that
the last two terms together have norm `2 sin(h/2) <= h`. Also `||k2|| <= 2.4 h`. As `h = 2^(-m)`, `sum_i ||k_i||^2 <= (86.5 + 2.9 + 158) m 4^(-m) <= 250 m 4^(-m)`. Further
`sin(h) >= 0.98 h` and `|1 - c_0| = 2 sin(pi/(2^m - 1)) >= 4 * 2^(-m)`. So

    tr M >= 4^(-m) (3.92 L - 125 m L^2) = 4^(-m) (3.92/66 - 125/4356)/m >= 0.03 * 4^(-m)/m.

By (1) and the definition of `E`, `E(phi_m) >= tr M^t = tr M`.

**4. The defect.** `T a - a^2 T = t (u a - a u)`, and the only nonzero entries of `u a - a u` are two of absolute value `sin(h)|1 - c_0|`. So
`def(phi_m)^2 = 2 sin(h)^2 |1 - c_0|^2 <= 2 * 4^(-m) (2 pi/(2^m - 1))^2 <= 141 * 16^(-m)`, since `2^m/(2^m - 1) <= 4/3`. The quotient is at least `(0.03/141) 4^m/m`. By
`frobenius-stability-is-a-ground-state-trace-bound`, item 2, `B` is not Frobenius stable. QED
