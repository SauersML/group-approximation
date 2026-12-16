---
rg: 2
id: matrix-scores-fit-a-group-iff-hyperlinear-proof
kind: route
title: Move the weight of a near-extremal triple product to two of its factors, so that the third becomes unitary, then cut along the spectrum
target: matrix-scores-fit-a-group-iff-hyperlinear
requires: []
---
`||X||_p = (tr|X|^p)^(1/p)`. We use Hölder's inequality; `||XX* - YY*||_1 <= ||X - Y||_2 (||X||_2 + ||Y||_2)`; and for positive `h, k`:

- (PS) `||h - k||_2^2 <= ||h^2 - k^2||_1` (Powers, Størmer);
- (R) `||h - k||_3 <= ||h^3 - k^3||_1^(1/3)` (the same family: `||p^r - q^r||_(1/r) <= ||p - q||_1^r` for positive `p, q` and `0 < r < 1`; Birman, Koplienko, Solomyak; Ando);
- (L) `||f(h) - f(k)||_2 <= L ||h - k||_2` if `f: [0,infinity) -> C` has Lipschitz constant `L` (write both sides in eigenvectors of `h` and `k`);
- (C) `int_0^infinity ||1(h^2 > s) - 1(k^2 > s)||_2^2 ds <= ||h - k||_2 ||h + k||_2` (Connes; with `h = sum h_i p_i`, `k = sum k_j q_j` the left side is `sum |h_i^2 - k_j^2| tr(p_i q_j)`; apply Cauchy-Schwarz to `|h_i - k_j| |h_i + k_j|`).

## Part 1

Let a fit of `S` with error `e` be given. Small changes make all matrices invertible with the same bounds and an error as close to `e` as we like; all estimates below have room for that, as `e > 0`. Write `A_x = u_x|A_x|`, `B_x = v_x|B_x|`, `C_x = w_x|C_x|` with unitary `u_x, v_x, w_x` (this `u_x` is used only here). Every element of `S` has its inverse in `S`; products of elements of `S` are used only where they are said to lie in `S`.

**Step 0: moving the weight.** Let `xyz = 1` with `x, y, z` in `S`. For complex `g` with `-2 <= Re g <= 1` let

`Phi(g) = tr( u_x|A_x|^(1+g/2) v_y|B_y|^(1+g/2) w_z|C_z|^(1-g) )`.

The real parts of the exponents are non-negative with sum 3, so `|Phi| <= 1` by Hölder. `Phi` is analytic, and `Re Phi(0) >= 1 - e`. So `1 - Re Phi` is a bounded non-negative harmonic function in the strip, with value at most `e` at 0. By Poisson's formula for this strip its boundary values on `Re g = 1` satisfy `int p(t) (1 - Re Phi(1+it)) dt <= e`, where `p(t) = sin(2 pi/3)/(6 (cosh(pi t/3) + cos(2 pi/3)))`. For `|t| <= 1`, `p(t) >= p(1) > 0.13`. So

(0) the average over `t` in `[-1,1]` of `1 - Re Phi(1+it)` is at most `4e`.

The same holds if the roles of the three factors are exchanged.

**Step 1: approximate multiplicativity.** For `t` in `[-1,1]` put

`a_x = u_x|A_x|^((3+it)/2)`, `b_y = v_y|B_y|^((3+it)/2)`, `w'_z = w_z|C_z|^(-it)`.

So `||a_x||_2 <= 1`, `||b_y||_2 <= 1`, `w'_z` is unitary, and `Phi(1+it) = tr(a_x b_y w'_z)`. Hence `||a_x* - b_y w'_z||_2^2 <= 2 (1 - Re Phi(1+it))`, and by (0) its average over `t` is at most `8e`, for each triple in `S` with product 1. Put

`xi = b_1`, `U_z = w'_z w'_1*`, so `U_1 = 1`, and `rho = xi* xi = |B_1|^3`. (`rho` does not depend on `t`.)

For `y` in `S`, the triples `(y^(-1), y, 1)` and `(y^(-1), 1, y)` give that `b_y w'_1` and `xi w'_y` are both close to `a_(y^(-1))*`. So

(1) `b_y` is close to `xi U_y`: the average over `t` of `||b_y - xi U_y||_2` is at most `2 (8e)^(1/2)`.

For `y, z` in `S` with `yz` in `S`, the triples `((yz)^(-1), y, z)` and `((yz)^(-1), 1, yz)` give that `b_y w'_z` is close to `xi w'_(yz)`. Multiply by `w'_1*` and use (1): `xi U_y U_z` is close to `xi U_(yz)`. Four errors with mean squares at most `8e` were added, so

(2) the average over `t` of `||xi (U_y U_z - U_(yz))||_2^2` is at most `128 e`.

**Step 2: all moduli agree.** Let `xyz = 1` in `S`. Use step 0 with the weight moved from `A` to `B` and `C`: for some `t`, `Re tr( u_x|A_x|^(-it) v_y X Y ) >= 1 - 4e` with `X = |B_y|^((3+it)/2)` and `Y = w_z|C_z|^((3+it)/2)`. So `||X* - Y u||_2^2 <= 8e` with a unitary `u`. Now `X* X = |B_y|^3` and `(Yu)(Yu)* = Y Y* = |C_z*|^3`. So

(3) `|| |B_y|^3 - |C_z*|^3 ||_1 <= 2 (8e)^(1/2) <= 6 e^(1/2)`.

In the same way, with the weight moved from `B` to `C` and `A`,

(4) `|| |C_z|^3 - |A_x*|^3 ||_1 <= 6 e^(1/2)`.

From (3) for `(y^(-1), y, 1)` and `(1,1,1)`: `|| |B_y|^3 - rho ||_1 <= 12 e^(1/2)`. From (1), as `b_y* b_y = |B_y|^3`, the average over `t` of `|| |B_y|^3 - U_y* rho U_y ||_1` is at most `4 (8e)^(1/2)`. So for `y` in `S`

(5) the average over `t` of `||U_y* rho U_y - rho||_1` is at most `24 e^(1/2)`.

**Step 3: different elements stay apart.** Let `z, z'` in `S` be different. Note `U_z U_z'* = w'_z w'_1* w'_1 w'_z'* = w'_z w'_z'*`. We show for all `t` in `[-1,1]`

(6) `|tr(rho U_z U_z'*)| <= 14 e^(1/6)`.

Let `k = |C_z'|`, `l = |C_z|`, `y' = z'^(-1)`. By (4) for `(1, z'^(-1), z')` and `(1, z^(-1), z)`, `||k^3 - l^3||_1 <= 12 e^(1/2)`.

(a) Let `X = A_1 B_y'`, `Y = k^2 w_z'*`. Both have `||.||_(3/2) <= 1`. The triple `(1, y', z')` has product 1, so `Re tr(X C_z') >= 1 - e`, and `tr(Y C_z') = tr k^3 >= (1-e)^3 >= 1 - 3e`, because `1 - e <= ||C_z'||_3`. So `||(X+Y)/2||_(3/2) >= 1 - 2e`. By the uniform convexity inequality of Ball, Carlen and Lieb (Invent. Math. 115 (1994)), in the form `||(X+Y)/2||_p^2 + (p-1)||(X-Y)/2||_p^2 <= (||X||_p^2 + ||Y||_p^2)/2` for `1 <= p <= 2`. For `p = 3/2` this gives `||X - Y||_(3/2)^2 <= 8 (1 - (1-2e)^2) <= 32 e`. The triple `(1, y', z)` has product `z'^(-1) z`, not 1, so `|tr(X C_z)| <= e`, and we get `|tr(k^2 w_z'* w_z l)| <= e + 5.7 e^(1/2) <= 7 e^(1/2)`.

(b) By (R), `||l - k||_3 <= (12 e^(1/2))^(1/3) <= 2.3 e^(1/6)`. So `|tr(k^3 w_z'* w_z)| <= 7 e^(1/2) + 2.3 e^(1/6)`.

(c) `w'_z'* w'_z = k^(it) w_z'* w_z l^(-it)`, so `tr(k^3 w'_z'* w'_z) = tr( k^(3/2+it) w_z'* w_z l^(-it) k^(3/2) )`. Further `l^(-it) k^(3/2) - k^(3/2-it) = l^(-it)(k^(3/2) - l^(3/2)) + (l^(3/2-it) - k^(3/2-it))`. The function `h -> h^(1-2it/3)` has Lipschitz constant `|1 - 2it/3| <= 1.21`. So by (L) and (PS) this difference has 2-norm at most `2.21 ||k^(3/2) - l^(3/2)||_2 <= 2.21 (12 e^(1/2))^(1/2) <= 7.7 e^(1/4)`. As `tr(k^(3/2+it) w_z'* w_z k^(3/2-it)) = tr(k^3 w_z'* w_z)`, we get `|tr(k^3 w'_z'* w'_z)| <= 7 e^(1/2) + 2.3 e^(1/6) + 7.7 e^(1/4)`.

(d) `|C_z'*|^3 = w_z' k^3 w_z'* = w'_z' k^3 w'_z'*`. So `tr(|C_z'*|^3 w'_z w'_z'*) = tr(k^3 w'_z'* w'_z)`. By (3) for `(1, y', z')` and by `|| |B_y'|^3 - rho ||_1 <= 12 e^(1/2)`, `||rho - |C_z'*|^3||_1 <= 18 e^(1/2)`. Together, `|tr(rho U_z U_z'*)| <= 25 e^(1/2) + 2.3 e^(1/6) + 7.7 e^(1/4)`, and for `e <= 1/100` this is at most `14 e^(1/6)`.

**Step 4: cutting along the spectrum.** For `s > 0` let `E_s` be the spectral projection of `rho` for `(s, infinity)`. So `int_0^infinity E_s ds = rho`. Consider families `V = (V(s,t))`, `V(s,t)` in `E_s M_d E_s`, with the trace

`tau(V) = (average over t in [-1,1]) int_0^infinity tr V(s,t) ds`,

whose total mass is `r = tr rho = tr|B_1|^3`, between `(1-e)^3` and `1`. Let `||V||_tau = tau(V*V)^(1/2)`, and `V_y(s,t) = E_s U_y E_s` for `y` in `S`, contractions.

*Nearly unitary.* `tr(E_s - E_s U* E_s U E_s) = ||U E_s - E_s U||_2^2/2`. By (C) with `h = rho^(1/2)`, `k = U* rho^(1/2) U`, then (PS), and (5) with Jensen's inequality, the average over `t` of `int ||[U_y, E_s]||_2^2 ds` is at most `2 (24 e^(1/2))^(1/2) <= 9.8 e^(1/4)`. So `tau(1 - V_y* V_y) <= 4.9 e^(1/4)`.

*Nearly multiplicative.* For `y, z` in `S` with `yz` in `S`, `V_y V_z - V_(yz) = -E_s U_y (1 - E_s) U_z E_s + E_s (U_y U_z - U_(yz)) E_s`. The first term has `||.||_2 <= ||[U_y, E_s]||_2`. For the second, `int ||E_s N||_2^2 ds = tr(rho N N*) = ||xi N||_2^2`, and (2) applies. So `||V_y V_z - V_(yz)||_tau <= (9.8)^(1/2) e^(1/8) + (128 e)^(1/2) <= 5.3 e^(1/8)` for `e <= 1/100`.

*Apart.* Let `z, z'` in `S` be different. `V_z V_z'* = E_s U_z U_z'* E_s - E_s U_z (1 - E_s) U_z'* E_s`. The first term contributes the average of `tr(rho U_z U_z'*)` to `tau`. As `||E_s U (1 - E_s)||_2^2 = ||[U, E_s]||_2^2/2` for unitary `U`, the second contributes at most `9.8 e^(1/4)/2`, by Cauchy-Schwarz. So `|tau(V_z V_z'*)| <= 14 e^(1/6) + 4.9 e^(1/4)`.

*Unitaries.* Let `u_y(s,t)` be a unitary element of `E_s M_d E_s` with `V_y = u_y |V_y|`. As `0 <= |V_y| <= 1`, `||V_y - u_y||_tau^2 = tau((1 - |V_y|)^2) <= tau(1 - |V_y|^2) <= 4.9 e^(1/4)`, so `||V_y - u_y||_tau <= 2.22 e^(1/8)`. Then `||u_y u_z - u_(yz)||_tau <= 5.3 e^(1/8) + 3 * 2.22 e^(1/8) <= 12 e^(1/8)` if `y, z, yz` are in `S`, and `|tau(u_z u_z'*)| <= 14 e^(1/6) + 4.9 e^(1/4) + 2 * 2.22 e^(1/8) <= 19 e^(1/8)` for different `z, z'` and `e <= 1/100`. As `V_1 = E_s`, `u_1 = 1`.

*Finite matrices.* `E_s` takes finitely many values in `s`. In `t` replace the average by a finite one: choose finitely many `t` with equal weights such that the finitely many averages used above change as little as we like (the functions of `t` that were averaged are continuous before the polar decomposition; do the polar decomposition afterwards, for the chosen `t`). Then `tau` is a positive combination of traces on finitely many matrix algebras. Approximate the weights, divided by `r`, by rational numbers. Repeating blocks turns the family into matrices of one size `d'` with the normalized trace. Division by `r >= 0.97` changes the constants to at most `12.2` and `19.6`. This proves part 1 with 25.

## Part 2

If all finite `S` have fits with arbitrarily small error, then part 1, for `S = F F`, gives for every finite `F = F^(-1)` with `1` in `F` and every `delta > 0` unitary matrices `u_x`, `x` in `F F`, with `||u_y u_z - u_(yz)||_2 <= delta` for `y, z` in `F`, `u_1 = 1`, and `|tr(u_y* u_z)| <= delta` for different `y, z`. In particular different elements stay apart. This is the definition of hyperlinear groups (Pestov, [arXiv:0804.3968](https://arxiv.org/abs/0804.3968), Theorem 3.6 and Remark 3.7).

Conversely, let `G` be hyperlinear and `S` finite. There are unitary `u_x` for `x` in `S` and in `SSS` with `||u_x u_y - u_(xy)||_2 <= delta` for `x` in `S u SS`, `y` in `S`, `|tr u_g| <= delta` for `g` in `SSS`, `g` not 1, and `||u_1 - 1||_2 <= delta`. (If the definition only gives `||u_g - 1||_2 >= c > 0` for `g` not 1, replace `u` by a tensor power of `u + 1`, the direct sum with the identity: `|1 + tr u_g|/2 <= (1 - c^2/4)^(1/2)`, so the traces of high powers are small.) Take `A_x = B_x = C_x = u_x`. Then `|tr(u_x u_y u_z) - tr u_(xyz)| <= 2 delta`, so the error is at most `3 delta`.

The last sentence of part 2 is the negation: some `S` and `e_0` have no fit with error at most `e_0`.

## Part 3

Let `d >= |S|^2`, and choose different indices `i(x,y)` in `{1, ..., d}` for the triples `(x,y,z)` in `S^3` with `xyz = 1` (there are at most `|S|^2`, as `z` is determined). Let `A_x` be the diagonal matrix with entry `d^(1/3)` at the indices of the triples with first member `x` and `0` elsewhere; `B_y` and `C_z` in the same way with second and third members. The product `A_x B_y C_z` has an entry `d` at the index of `(x,y,z)` if `xyz = 1`, and is `0` otherwise: an index belongs to all three only if its triple is `(x,y,z)`. So the error is 0. Each element occurs in at most `|S|` triples at a given place, so `tr|A_x|^q <= |S| d^(q/3 - 1)`. For `q = 3` this is at most `|S|`. For `q < 3` it tends to 0 as `d -> infinity`.
