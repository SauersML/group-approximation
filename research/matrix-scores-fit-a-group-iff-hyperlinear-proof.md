---
rg: 2
id: matrix-scores-fit-a-group-iff-hyperlinear-proof
kind: route
title: Move the weight of a near-extremal triple product to two of its factors, so that the third becomes unitary, then cut along the spectrum
target: matrix-scores-fit-a-group-iff-hyperlinear
requires: []
---
`||X||_p = (tr|X|^p)^(1/p)`. We use Hölder's inequality and the following facts, where `h, k, m` are positive:

- (AY) `|| |X| - |Y| ||_2 <= 2^(1/2) ||X - Y||_2` (Araki and Yamagami, Commun. Math. Phys. 81 (1981));
- (S) `||h^2 - m^2||_1 <= ||h - m||_2 ||h + m||_2`, since `h^2 - m^2 = ((h-m)(h+m) + (h+m)(h-m))/2`;
- (R) `||h - k||_3 <= ||h^(3/2) - k^(3/2)||_2^(2/3)` (the case `r = 2/3` of `||p^r - q^r||_(s/r) <= ||p - q||_s^r` for positive `p, q`, `0 < r <= 1`, `s >= r`, with `s = 2`; Birman, Koplienko, Solomyak; Ando);
- (L) `||f(h) - f(k)||_2 <= L ||h - k||_2` if `f: [0,infinity) -> C` has Lipschitz constant `L` (write both sides in eigenvectors of `h` and `k`);
- (C) `int_0^infinity ||1(h^2 > s) - 1(k^2 > s)||_2^2 ds <= ||h - k||_2 ||h + k||_2` (Connes; with `h = sum h_i p_i`, `k = sum k_j q_j` the left side is `sum |h_i^2 - k_j^2| tr(p_i q_j)`; apply Cauchy-Schwarz to `|h_i - k_j| |h_i + k_j|`).

## Part 1

If `14 e^(1/4) >= 1`, take `u_x = 1` for all `x`. So let `e < 14^(-4)`. Let a fit of `S` with error `e` be given. Small changes make all matrices invertible with the same bounds and an error as close to `e` as we like; the constants below leave room for that. Write `A_x = u_x|A_x|`, `B_x = v_x|B_x|`, `C_x = w_x|C_x|` with unitary `u_x, v_x, w_x` (this `u_x` is used only here). Every element of `S` has its inverse in `S`; products of elements of `S` are used only where they are said to lie in `S`. Put `delta = (3e)^(1/2)`.

**Step 0: moving the weight.** Let `xyz = 1` with `x, y, z` in `S`. For complex `g` with `-2 <= Re g <= 1` let

`Phi(g) = tr( u_x|A_x|^(1+g/2) v_y|B_y|^(1+g/2) w_z|C_z|^(1-g) )`.

The real parts of the exponents are non-negative with sum 3, so `|Phi| <= 1` by Hölder. `Phi` is analytic, and `Re Phi(0) >= 1 - e`. So `1 - Re Phi` is a bounded non-negative harmonic function in the strip, with value at most `e` at 0. By Poisson's formula for this strip its boundary values on `Re g = 1` satisfy `int p(t) (1 - Re Phi(1+it)) dt <= e`, where `p(t) = sin(2 pi/3)/(6 (cosh(pi t/3) + cos(2 pi/3)))`. The integral of `p` is `2/3`. Let `mu` be the probability measure `(3/2) p(t) dt` on the real line. Then

(0) `int (1 - Re Phi(1+it)) dmu <= (3/2) e`.

The same holds if the roles of the three factors are exchanged. From `int u^2 sin(q)/(cosh u + cos q) du = (2q/3)(pi^2 - q^2)` for `0 < q < pi` we get `int t^2 dmu = 5/3`. For matrices `X(t)` that depend on `t` write `[X] = (int ||X(t)||_2^2 dmu)^(1/2)`.

**Step 1: approximate multiplicativity.** Put

`a_x = u_x|A_x|^((3+it)/2)`, `b_y = v_y|B_y|^((3+it)/2)`, `w'_z = w_z|C_z|^(-it)`.

So `||a_x||_2 <= 1`, `||b_y||_2 <= 1`, `w'_z` is unitary, and `Phi(1+it) = tr(a_x b_y w'_z)`. Hence `||a_x* - b_y w'_z||_2^2 <= 2 (1 - Re Phi(1+it))`, and by (0) `[a_x* - b_y w'_z] <= delta` for each triple in `S` with product 1. Put

`xi = b_1`, `U_z = w'_z w'_1*`, so `U_1 = 1`, and `h = |xi| = |B_1|^(3/2)`, `rho = h^2 = |B_1|^3`. (`h` and `rho` do not depend on `t`.)

For `y` in `S`, the triples `(y^(-1), y, 1)` and `(y^(-1), 1, y)` give that `b_y w'_1` and `xi w'_y` are both close to `a_(y^(-1))*`. So

(1) `[b_y - xi U_y] <= 2 delta`.

For `y, z` in `S` with `yz` in `S`, the triples `((yz)^(-1), y, z)` and `((yz)^(-1), 1, yz)` give that `b_y w'_z` is close to `xi w'_(yz)`. Multiply by `w'_1*` and use (1): `xi U_y U_z` is close to `xi U_(yz)`. Four errors were added, so

(2) `[xi (U_y U_z - U_(yz))] <= 4 delta`.

**Step 2: all moduli agree.** Let `xyz = 1` in `S`. Use step 0 with the weight moved from `A` to `B` and `C`. With `q = u_x|A_x|^(-it)`, `X = v_y|B_y|^((3+it)/2)` and `Y = w_z|C_z|^((3+it)/2)` it gives, as in step 1, `[q X - Y*] <= delta`. Now `|qX| = |X| = |B_y|^(3/2)` and `|Y*| = (Y Y*)^(1/2) = |C_z*|^(3/2)`; these do not depend on `t`. So by (AY)

(3) `|| |B_y|^(3/2) - |C_z*|^(3/2) ||_2 <= 2^(1/2) delta`.

In the same way, with the weight moved from `B` to `C` and `A`,

(4) `|| |C_z|^(3/2) - |A_x*|^(3/2) ||_2 <= 2^(1/2) delta`.

From (3) for `(y^(-1), y, 1)` and `(1,1,1)`: `|| |B_y|^(3/2) - h ||_2 <= 2 * 2^(1/2) delta`. From (1) and (AY), as `|b_y| = |B_y|^(3/2)` and `|xi U_y| = U_y* h U_y`: `[ |B_y|^(3/2) - U_y* h U_y ] <= 2 * 2^(1/2) delta`. So for `y` in `S`

(5) `[U_y* h U_y - h] <= 4 * 2^(1/2) delta = 4 (6e)^(1/2)`.

**Step 3: different elements stay apart.** Let `z, z'` in `S` be different. Note `U_z U_z'* = w'_z w'_1* w'_1 w'_z'* = w'_z w'_z'*`. We show

(6) `int |tr(rho U_z U_z'*)| dmu <= 2.9 e^(1/3) + 32 e^(1/2)`.

Let `k = |C_z'|`, `l = |C_z|`, `y' = z'^(-1)`. By (4) for `(1, z'^(-1), z')` and `(1, z^(-1), z)`, `||k^(3/2) - l^(3/2)||_2 <= 2 * 2^(1/2) delta = (24 e)^(1/2)`.

(a) Let `X = A_1 B_y'`, `Y = k^2 w_z'*`. Both have `||.||_(3/2) <= 1`. The triple `(1, y', z')` has product 1, so `Re tr(X C_z') >= 1 - e`, and `tr(Y C_z') = tr k^3 >= (1-e)^3 >= 1 - 3e`, because `1 - e <= ||C_z'||_3`. So `||(X+Y)/2||_(3/2) >= 1 - 2e`. By the uniform convexity inequality of Ball, Carlen and Lieb (Invent. Math. 115 (1994)), in the form `||(X+Y)/2||_p^2 + (p-1)||(X-Y)/2||_p^2 <= (||X||_p^2 + ||Y||_p^2)/2` for `1 <= p <= 2`. For `p = 3/2` this gives `||X - Y||_(3/2)^2 <= 8 (1 - (1-2e)^2) <= 32 e`. The triple `(1, y', z)` has product `z'^(-1) z`, not 1, so `|tr(X C_z)| <= e`, and we get `|tr(k^2 w_z'* w_z l)| <= e + (32 e)^(1/2)`.

(b) By (R), `||l - k||_3 <= (24 e)^(1/3) <= 2.9 e^(1/3)`. So `|tr(k^3 w_z'* w_z)| <= e + (32 e)^(1/2) + 2.9 e^(1/3)`.

(c) `w'_z'* w'_z = k^(it) w_z'* w_z l^(-it)`, so `tr(k^3 w'_z'* w'_z) = tr( k^(3/2+it) w_z'* w_z l^(-it) k^(3/2) )`. Further `l^(-it) k^(3/2) - k^(3/2-it) = l^(-it)(k^(3/2) - l^(3/2)) + (l^(3/2-it) - k^(3/2-it))`. The function `s -> s^(1-2it/3)` has Lipschitz constant `|1 - 2it/3|`, whose mean for `mu` is at most `(1 + (4/9)(5/3))^(1/2) <= 1.32`. So by (L), applied to `k^(3/2)` and `l^(3/2)`, the 2-norm of this difference has mean at most `2.32 (24 e)^(1/2) <= 11.4 e^(1/2)`. As `tr(k^(3/2+it) w_z'* w_z k^(3/2-it)) = tr(k^3 w_z'* w_z)`, the mean of `|tr(k^3 w'_z'* w'_z)|` is at most `e + (32 e)^(1/2) + 2.9 e^(1/3) + 11.4 e^(1/2)`.

(d) `|C_z'*|^3 = w_z' k^3 w_z'* = w'_z' k^3 w'_z'*`. So `tr(|C_z'*|^3 w'_z w'_z'*) = tr(k^3 w'_z'* w'_z)`. By (3) for `(1, y', z')` and by `|| |B_y'|^(3/2) - h ||_2 <= 2 * 2^(1/2) delta`, `||h - |C_z'*|^(3/2)||_2 <= 3 * 2^(1/2) delta`, so by (S) `||rho - |C_z'*|^3||_1 <= 6 (6e)^(1/2) <= 14.7 e^(1/2)`. The sum of all errors is at most `2.9 e^(1/3) + 32 e^(1/2)`.

**Step 4: cutting along the spectrum.** For `s > 0` let `E_s` be the spectral projection of `rho` for `(s, infinity)`. So `int_0^infinity E_s ds = rho`. Consider families `V = (V(s,t))`, `V(s,t)` in `E_s M_d E_s`, with the trace

`tau(V) = int dmu(t) int_0^infinity tr V(s,t) ds`,

whose total mass is `r = tr rho = tr|B_1|^3`, between `(1-e)^3` and `1`. Let `||V||_tau = tau(V*V)^(1/2)`, and `V_y(s,t) = E_s U_y E_s` for `y` in `S`, contractions.

*Nearly commuting.* `U_y* E_s U_y` is the spectral projection of `(U_y* h U_y)^2`. By (C) and (5) the integral over `s` and `mu` of `||[U_y, E_s]||_2^2` is at most `2 [U_y* h U_y - h] <= 8 (6e)^(1/2)`. As `||E_s U (1-E_s)||_2^2 = ||(1-E_s) U E_s||_2^2 = ||[U, E_s]||_2^2/2` for unitary `U`, the families `E_s U_y (1-E_s)` and `(1-E_s) U_y E_s` have `||.||_tau <= kappa`, where `kappa^2 = 4 (6e)^(1/2) <= 9.8 e^(1/2)` and `kappa <= 3.14 e^(1/4)`.

*Nearly unitary.* `E_s - V_y* V_y = E_s U_y* (1-E_s) U_y E_s`, so `tau(1 - V_y* V_y) <= kappa^2`. Let `u_y(s,t)` be a unitary element of `E_s M_d E_s` with `V_y = u_y |V_y|`. As `0 <= |V_y| <= 1`, `||V_y - u_y||_tau^2 = tau((1 - |V_y|)^2) <= tau(1 - |V_y|^2)`, so `||V_y - u_y||_tau <= kappa`. As `V_1 = E_s`, `u_1 = 1`.

*Nearly multiplicative.* For `y, z` in `S` with `yz` in `S`, `V_y V_z - V_(yz) = -E_s U_y (1 - E_s) U_z E_s + E_s (U_y U_z - U_(yz)) E_s`. The first term has `||.||_tau <= kappa`. For the second, `int ||E_s N||_2^2 ds = tr(rho N N*) = ||xi N||_2^2`, and (2) applies. So `||V_y V_z - V_(yz)||_tau <= kappa + 4 delta`, and `||u_y u_z - u_(yz)||_tau <= 4 kappa + 4 delta <= 12.56 e^(1/4) + 7 e^(1/2) <= 13.1 e^(1/4)`, as `e^(1/4) < 1/14`.

*Apart.* Let `z, z'` in `S` be different. `V_z V_z'* = E_s U_z U_z'* E_s - E_s U_z (1 - E_s) U_z'* E_s`. The first term contributes the mean of `tr(rho U_z U_z'*)` to `tau`, see (6), and the second at most `kappa^2`. Replacing `V` by `u` changes `tau(V_z V_z'*)` by at most `2 kappa`. So `|tau(u_z u_z'*)| <= 2.9 e^(1/3) + 32 e^(1/2) + 9.8 e^(1/2) + 6.28 e^(1/4) <= 11 e^(1/4)`, as `e^(1/4) < 1/14` and `e^(1/12) < 0.42`.

*Finite matrices.* `E_s` takes finitely many values in `s`. In `t` replace `mu` by finitely many `t` with equal weights such that the means in (2), in (6) and of `int ||[U_y, E_s]||_2^2 ds` change as little as we like (these are finitely many continuous bounded functions of `t`; do the polar decomposition afterwards, for the chosen `t`). Then `tau` is a positive combination of traces on finitely many matrix algebras. Approximate the weights, divided by `r`, by rational numbers. Repeating blocks turns the family into matrices of one size `d'` with the normalized trace. Division by `r > 0.9999` changes almost nothing. This proves part 1 with 14.

## Part 2

If all finite `S` have fits with arbitrarily small error, then part 1, for `S = F F`, gives for every finite `F = F^(-1)` with `1` in `F` and every `delta > 0` unitary matrices `u_x`, `x` in `F F`, with `||u_y u_z - u_(yz)||_2 <= delta` for `y, z` in `F`, `u_1 = 1`, and `|tr(u_y* u_z)| <= delta` for different `y, z`. In particular different elements stay apart. This is the definition of hyperlinear groups (Pestov, [arXiv:0804.3968](https://arxiv.org/abs/0804.3968), Theorem 3.6 and Remark 3.7).

Conversely, let `G` be hyperlinear and `S` finite. There are unitary `u_x` for `x` in `S` and in `SSS` with `||u_x u_y - u_(xy)||_2 <= delta` for `x` in `S u SS`, `y` in `S`, `|tr u_g| <= delta` for `g` in `SSS`, `g` not 1, and `||u_1 - 1||_2 <= delta`. (If the definition only gives `||u_g - 1||_2 >= c > 0` for `g` not 1, replace `u` by a tensor power of `u + 1`, the direct sum with the identity: `|1 + tr u_g|/2 <= (1 - c^2/4)^(1/2)`, so the traces of a high power are small; fix the power first, and then make the errors of the products small.) Take `A_x = B_x = C_x = u_x`. Then `|tr(u_x u_y u_z) - tr u_(xyz)| <= 2 delta`, so the error is at most `3 delta`.

The last sentence of part 2 is the negation: some `S` and `e_0` have no fit with error at most `e_0`.

## Part 3

Let `d >= |S|^2`, and choose different indices `i(x,y)` in `{1, ..., d}` for the triples `(x,y,z)` in `S^3` with `xyz = 1` (there are at most `|S|^2`, as `z` is determined). Let `A_x` be the diagonal matrix with entry `d^(1/3)` at the indices of the triples with first member `x` and `0` elsewhere; `B_y` and `C_z` in the same way with second and third members. The product `A_x B_y C_z` has an entry `d` at the index of `(x,y,z)` if `xyz = 1`, and is `0` otherwise: an index belongs to all three only if its triple is `(x,y,z)`. So the error is 0. Each element occurs in at most `|S|` triples at a given place, so `tr|A_x|^q <= |S| d^(q/3 - 1)`. For `q = 3` this is at most `|S|`. For `q < 3` it tends to 0 as `d -> infinity`.

## Part 4

`D(S) <= 14 e(S)^(1/4)`: the proof of part 1 uses the fit only for the triples `(y^(-1), y, 1)`, `(y^(-1), 1, y)`, `((yz)^(-1), y, z)` and `((yz)^(-1), 1, yz)` with `yz` in `S`, and `(1, z'^(-1), z)`, where `z = z'` is allowed; `(1,1,1)` is the case `y = 1`. All of them are linked. So part 1 holds for fits on the linked triples. Take `e` close to `e(S)`.

`e(S) <= 3 D(S)`: let unitary `u_x` as in the definition of `D(S)` be given with a number `D`. Take `A_x = B_x = C_x = u_x`. Let `(x,y,z)` be linked. The trace and the condition `xyz = 1` do not change if the triple is rotated, so let `xy` be in `S`. Then `tr(u_x u_y u_z)` differs from `tr(u_(xy) u_z)` by at most `D`. As `u_(z^(-1)) u_z` is within `D` of `u_1 = 1`, `u_z` is within `D` of `u_(z^(-1))*`. So `tr(u_x u_y u_z)` differs from `tr(u_(xy) u_(z^(-1))*)` by at most `2D`. This is 1 if `xy = z^(-1)`, and at most `D` in absolute value otherwise.
