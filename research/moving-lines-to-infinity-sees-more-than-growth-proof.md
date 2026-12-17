---
rg: 2
id: moving-lines-to-infinity-sees-more-than-growth-proof
kind: route
title: "A short word for a large central power; and one bounded filling repeated at all scales"
target: moving-lines-to-infinity-sees-more-than-growth
requires:
  - growth-is-the-price-of-moving-everything-to-infinity
  - untwisting-a-central-extension-costs-its-distortion
---

The notation is that of the claim. The first two sections are about the Heisenberg group `H`, the third is about `Z^d`.

**One fact on tails.** Let `0 < p < 1` and let `E |t|^p` be finite. Then `m^(-(1-p)) E min(|t|, m)` tends to 0 for `m -> ∞`: the functions `m^(-(1-p)) min(|t|, m)` tend to 0 where `t` is finite, and they are at most `|t|^p`. We write this as `E min(|t|, m) = o(m^(1-p))`.

## 1. The lower bound

**A larger group.** Let `E` be the group with the generators `x, y, c, e` and the relations

```text
e is central,     xc = cx,     yc = cye,     xy = cyx.
```

Then `E/<e>` is `H`. The group `<y, c, e>` is a Heisenberg group, and `x` acts on it by `y -> cy`, `c -> c`, `e -> e`, which respects its relations. So `E` is a semidirect product, and `e` has infinite order.

**A filling untwists `E`.** Let `h` be a filling of `z`. For a point `k` of `H` we give a number to each step from `k`:

```text
from k to kx:   w(kx),        from k to ky:   -v(ky),        from k to kc:   u(kc),
```

to the step back the opposite number, and to a step `e`, which stays at `k`, the number 1. The sum of the numbers along a path depends only on its start and on the element of `E` that is spelled by its steps. To see this, compare the two sides of each relation, starting at `k`. For `e` there is nothing to do. The coefficients of the boundary of `h` are

```text
at X(g):    u(g) - u(gy^-1) + v(g) - v(gc^-1)                                  =  1,
at Y(g):    u(gx^-1) - u(g) + w(g) - w(gc^-1)                                  =  0,
at C(g):   -u(gx^-1 y^-1) + v(gx^-1) - v(g) + w(gy^-1) - w(g)                  =  0.
```

- *`yc` and `cye`, with `g = kyc`:* the difference of the sums is `-v(ky) + u(kyc) - u(kc) + v(kcy) - 1 = -v(gc^-1) + u(g) - u(gy^-1) + v(g) - 1`. This is 0 by the first line.
- *`xc` and `cx`, with `g = kxc`:* it is `w(kx) + u(kxc) - u(kc) - w(kcx) = w(gc^-1) + u(g) - u(gx^-1) - w(g)`. This is 0 by the second line.
- *`xy` and `cyx`, with `g = kxy`:* it is `w(kx) - v(kxy) - u(kc) + v(kcy) - w(kcyx) = w(gy^-1) - v(g) - u(gx^-1 y^-1) + v(gx^-1) - w(g)`. This is 0 by the third line. (In `H` we have `kxy = kcyx`, so `kcy = gx^-1` and `kc = gx^-1 y^-1`.)

**Reading off the bound.** Suppose that a word in `x, y, c` and their inverses spells `e^m` in `E`, `m >= 1`, and that it has `n_x`, `n_y`, `n_c` letters of the three kinds. The path from 1 with these steps has the sum `m`, so `m` is a sum of `n_x` values of `±w`, `n_y` values of `±v` and `n_c` values of `±u`. If one of them is at least `m` in absolute value, it is so after we replace it by the minimum with `m`. So in all cases, after taking means,

```text
m  <=  n_x E min(|w|, m) + n_y E min(|v|, m) + n_c E min(|u|, m).                 (1)
```

This is part 1 of `untwisting-a-central-extension-costs-its-distortion`, with each kind of letter counted for itself.

**Every free action.** Conversely, let `H` act on `X` and preserve `μ`, and let `B` be an untwisting of `E` over this action. For `x` in `X` give to the step from `k` to `ks` the number `-B(s^-1, k^-1 x)`, and define `u, v, w` from these numbers by the formulas above. The first equation for `B` says that the sums along paths depend only on the start and on the element of `E`. So the three relations give the three equations, and the 2-chain `h_x` with these coefficients has the boundary `z`. It depends on `x` equivariantly, so its law is invariant. The element `e` has distortion exponent 3 in `E`: this is the example `D = 3` of the page just named, with `y` in the place of `x`, and `b_1 = x`, `b_2 = c^-1`, `b_3 = e^-1`. So by part 2 there, every free action of `H` has such fillings with coefficients in `L^p` for all `p < 1/3`.

**First word.** `y^a c^b y^-a c^-b = e^(ab)`, by `yc = cye`. So

```text
ab  <=  2a E min(|v|, ab) + 2b E min(|u|, ab).
```

Suppose `p_1 + p_2 >= 1`, and that `E |u|^(p_1)` and `E |v|^(p_2)` are finite. For large `m` let `a` be the smallest whole number above `m^(1-p_1)`, and `b` the smallest above `m^(p_1)`. Then `ab` lies between `m` and `4m`. Divide by `ab`. The second term is at most `(2/a) o(m^(1-p_1))`, which tends to 0. The first is at most `(2/b) o(m^(1-p_2))`, and `1 - p_2 <= p_1`, so it tends to 0 too. Contradiction.

**Second word.** Put `G = x^L y^a x^-L`. By `xyx^-1 = cy` it is `(c^L y)^a`. By `y^a c^L y^-a = c^L e^(La)` we get `y^a G y^-a = (c^L e^(La) y)^a = G e^(L a^2)`. So

```text
y^a · x^L y^a x^-L · y^-a · x^L y^-a x^-L   =   e^(L a^2).
```

This word has `4L` letters `x`, `4a` letters `y` and no letter `c`. So

```text
L a^2  <=  4L E min(|w|, L a^2) + 4a E min(|v|, L a^2).                           (2)
```

Suppose that `2 p_2 + p_3 >= 1`, and that `E |v|^(p_2)` and `E |w|^(p_3)` are finite. Put `s = (1 - p_3)/2`. Then `0 < s < 1/2` and `s <= p_2`. For large `m` let `a` be the smallest whole number above `m^s`, and `L` the smallest above `m^(1-2s)`. Then `L a^2` lies between `m` and `8m`. Divide (2) by `L a^2`. The second term is at most `4/(La)` times `o(m^(1-p_2))`, and `La >= m^(1-s) >= m^(1-p_2)`. The first is at most `4/a^2` times `o(m^(1-p_3))`, and `a^2 >= m^(2s) = m^(1-p_3)`. So both tend to 0. Contradiction.

This proves one direction of part 1. With `p_2 = p_3 = 1/3` it gives the first half of part 2.

## 2. The upper bound

Let `p_1 + p_2 < 1` and `2 p_2 + p_3 < 1`. Then `p_2 < min(1 - p_1, (1 - p_3)/2)`. The numbers `r/(q + 2r)`, with whole `q, r >= 1`, are dense between 0 and 1/2. So we can choose `A = 2^q` and `B = 2^r` such that, with

```text
m = A B^2,     s = log B / log m,     so   B = m^s,   A = m^(1-2s),   AB = m^(1-s),
```

we have `p_2 < s`, `p_1 < 1 - s` and `p_3 < 1 - 2s`.

**The group in itself.** Since `x^A y^B = y^B x^A c^(AB)`, there is a homomorphism `δ: H -> H` with `δ(x) = x^A`, `δ(y) = y^B`, `δ(c) = c^(AB)`. It is injective, and its image has the index `(AB)^2`.

**`δ^n` on chains.** Write `A' = A^n`, `B' = B^n`. We define a map `D_n` of chains of `K` that commutes with boundaries and satisfies `D_n(g e) = δ^n(g) D_n(e)`. Vertices go to their images under `δ^n`, and the edges `X(1), Y(1), C(1)` to the straight paths from 1 to `x^A'`, `y^B'`, `c^(A'B')`. The image of `Q(1)` is a rectangle of `A' · A'B'` cells `Q`, the image of `R(1)` one of `B' · A'B'` cells `R`. For `P(1)` we need a finite 2-chain whose boundary is the closed path

```text
x^A' y^B' ,  back along  c^(A'B'),  back along  x^A',  back along  y^B'.
```

Take the cells `P(y^j x^i)` for `0 <= i < A'`, `0 <= j < B'`. The edge `X(y^j x^i y)` in the boundary of such a cell is `X(y^(j+1) x^i c^i)`; move it to `X(y^(j+1) x^i)` with `i` cells `Q`. Then all edges of type `X` cancel except those of the paths `x^A'` from 1 and from `y^B'`. The edges of type `Y` cancel in each row except `Y(y^j x^A') - Y(y^j)`. The path `y^B'` from `x^A'` has the edges `Y(x^A' y^j) = Y(y^j x^A' c^(A'j))`; move `Y(y^j x^A')` there with `A'j` cells `R`. Now the boundary of our chain differs from the closed path only in edges of type `C`. The difference is a finite cycle, and the edges of type `C` form disjoint lines. So the difference is 0. We have used

```text
A'B' cells P,     at most A'^2 B' cells Q,     at most A' B'^2 cells R.           (3)
```

The same bounds hold for the images of `Q(1)` and `R(1)`.

**One bounded filling.** Let `G_1 = δ(H)`, and let `z'` be the sum over all `g` in `G_1` of the straight paths from `g` to `g x^A`. Both `z` and `z'` are invariant under `G_1`, so they are cycles in the finite complex `G_1\K`. The complex `K` is simply connected, and `G_1` acts freely, so the first homology of `G_1\K` with whole numbers is the abelian quotient of `G_1`, that is `Z^2`. A class is determined by the numbers of its edges `X` and of its edges `Y`, counted with sign. For `z` they are `(AB)^2` and 0, and for `z'` they are `A` and 0. So `z - m z'` is a boundary: there is a 2-chain `V` on `K` with whole coefficients, invariant under `G_1`, with

```text
boundary of V  =  z - m z'.
```

Since `V` is invariant under a subgroup of finite index, its coefficients are bounded.

**Random scales.** Let `C_0 = H`. Given a left coset `C_n` of `δ^n(H)`, choose `C_(n+1)` uniformly among the `(AB)^2` left cosets of `δ^(n+1)(H)` in `C_n`, independently for all `n`. Then `C_n` is uniform among all left cosets of `δ^n(H)`, and the law of the sequence is invariant under `H`. Choose `g` in `C_n`, and `t` in `H` with `C_(n+1) = g δ^n(t) δ^(n+1)(H)`, and put

```text
W_n  =  m^n · g D_n(t V),          z_n  =  g D_n(z).
```

This does not depend on the choices: `V` is invariant under `δ(H)` and `z` under `H`, and if `g` is replaced by `g δ^n(γ)`, then `t` is replaced by `γ^-1 t`. So the laws of the `W_n` are invariant under `H`. Here `z_n` is the sum of the straight paths from `g'` to `g' x^(A^n)` over all `g'` in `C_n`. So `g D_n(t z') = z_(n+1)`, and

```text
boundary of W_n  =  m^n z_n - m^(n+1) z_(n+1),          z_0 = z.                  (4)
```

**The price of one scale.** The coset `C_n` has density `(AB)^(-2n)`. Over each of its points there is a bounded number of 2-cells of `tV`, with bounded coefficients. By (3), the coefficients `u_n, v_n, w_n` of `W_n` satisfy, with a constant `c'` that does not depend on `n`,

```text
P(u_n ≠ 0) <= c' (AB)^(-n),    P(v_n ≠ 0) <= c' B^(-n),    P(w_n ≠ 0) <= c' A^(-n),
```

and `E |u_n|`, `E |v_n|`, `E |w_n|` are at most `m^n` times the same bounds. By the inequality of Hölder `E |t|^p <= P(t ≠ 0)^(1-p) (E |t|)^p` for `p < 1`. So

```text
E |u_n|^(p_1) <= c' m^(n (p_1 - (1-s))),   E |v_n|^(p_2) <= c' m^(n (p_2 - s)),   E |w_n|^(p_3) <= c' m^(n (p_3 - (1-2s))).
```

All three exponents are negative.

**The sum.** By `(a + b)^p <= a^p + b^p`, the sums of `|u_n|`, `|v_n|`, `|w_n|` over `n` have finite moments of the orders `p_1, p_2, p_3`. So `h = sum_n W_n` converges absolutely at almost every place, and its coefficients have these moments too. By (4) the first `n` terms have the boundary `z - m^n z_n`. The share of the edges that lie in `z_n` is `A^n (AB)^(-2n) = m^(-n)`. These numbers have a finite sum, so almost surely each edge lies in only finitely many `z_n` (Borel and Cantelli). So the boundary of `h` is `z`. The coefficients of `h` are whole numbers, since a convergent sum of whole numbers has only finitely many terms that are not 0.

For `A = B = 2` we have `s = 1/3`, and the three conditions are `p_1 < 2/3`, `p_2 < 1/3` and `p_3 < 1/3`. This one filling serves all `p < 1/3`. This proves parts 1 and 2.

## 3. The case of `Z^d`

Let `z` be the sum of all `k`-dimensional cubes in the directions `e_1, ..., e_k`, and `n = d - k >= 1`.

*Upper bound.* Let `0 < p < 1 - 1/n`, so `n >= 2`. Take a stationary random vector field on `Z^n` with divergence 1 and values in `L^p`, which exists by the claim quoted above. Read `Z^n` as the plane of the directions `e_(k+1), ..., e_d`, and give the value of the field at an edge in direction `e_i` to all cubes with the directions `e_1, ..., e_k, e_i` that lie over this edge. This `(k+1)`-chain does not change in the directions `e_1, ..., e_k`. So its boundary has only cubes in the directions `e_1, ..., e_k`, and there it is the divergence, up to a sign that is the same everywhere. So one of the two chains `h`, `-h` has the boundary `z`. Its law is invariant under `Z^d`.

*Lower bound.* Let `h` be a stationary filling of `z` with coefficients in `L^p`. Look only at the cubes with the directions `e_1, ..., e_k, e_i`, `i > k`, whose first `k` coordinates start at 0. Up to a sign, their coefficients are a stationary random vector field on `Z^n` with divergence 1. By the claim quoted above `p < 1 - 1/n`. For `n = 1` there is no such field at all. QED
