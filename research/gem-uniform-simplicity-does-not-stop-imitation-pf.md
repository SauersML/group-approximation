---
rg: 2
id: gem-uniform-simplicity-does-not-stop-imitation-pf
kind: route
title: "Over an algebraically closed field two conjugates give every triangular matrix, and four triangular matrices give everything"
target: gem-uniform-simplicity-does-not-stop-imitation
requires: []
---

**Statement.** Let `K` be the algebraic closure of a finite field. In `PSL_2(K)` every element is a product of at most 8 conjugates of `g` and `g^-1`,
for every `g != 1`. The group is infinite, and it is a union of finite groups.

**Proof.** Write `u(s)` for the upper triangular matrix with 1, 1 on the diagonal and `s` in the corner. We compute in `SL_2(K)` and forget signs.

*Step 1: every `u(s)` is, up to sign, a product of at most two conjugates of `g` and `g^-1`.* Let `g` in `SL_2(K)` be no scalar matrix. As `K` is algebraically closed, `g` is conjugate to
one of two kinds of matrices.
- `g = diag(a, 1/a)` with `a^2 != 1`. Then `g u(t) g^-1 u(t)^-1 = u((a^2 - 1)t)`. The left side is `g` times a conjugate of `g^-1`. As `t` runs through `K`, so does `(a^2 - 1)t`.
- `g = u(1)` or `g = -u(1)`. Conjugation by `diag(b, 1/b)` turns `u(1)` into `u(b^2)`. Every element of `K` is a square, so every `u(s)` with `s != 0` is, up to sign, a conjugate of `g`.

The lower triangular matrices with 1, 1 on the diagonal are conjugate to the `u(s)`, so the same holds for them.

*Step 2: every matrix in `SL_2(K)` is a product of at most four matrices `u(s)` and lower triangular ones.* Let `m` have the rows `(a, b)` and `(c, d)`. If `c != 0`, then
`m = u((a-1)/c) . l(c) . u((d-1)/c)`, with `l(c)` lower triangular with `c` in the corner. If `c = 0`, then `a != 0`, and `l(1)m` has the corner entry `a != 0`; so `m` is `l(-1)` times three such matrices.

Together at most `4 . 2 = 8` conjugates.

*Step 3: finite pieces.* `K` is the union of an increasing chain of finite fields `K_1, K_2, ...`. The images of the `SL_2(K_n)` in `PSL_2(K)` are finite groups that
increase to `PSL_2(K)`. So a finite subset lies in a finite subgroup. That subgroup acts on itself by multiplication, without errors, and every element except 1 moves every point.
So the group is sofic. It is infinite because `K` is. []

**Check of the formula in step 2.** `l(c) u(y)` has the rows `(1, y)` and `(c, cy + 1)`. Multiplying by `u(x)` from the left adds `x` times the second row to the first: `(1 + xc, y + x(cy + 1))` and `(c, cy + 1)`.
With `x = (a-1)/c` and `y = (d-1)/c` this has `a`, `c`, `d` in the right places, and the fourth entry is then `b`, as both matrices have determinant 1 and `c != 0`.
