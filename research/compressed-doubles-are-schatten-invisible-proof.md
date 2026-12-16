---
rg: 2
id: compressed-doubles-are-schatten-invisible-proof
kind: route
title: Rescale the difference cocycle of the two copies and compare invariant vectors by equal finite rank and interpolation
target: compressed-doubles-are-schatten-invisible
requires: []
---

Notation as in the claim. Let `phi_n : D -> U(d_n)` be an `S_q`-asymptotic homomorphism. `M_n` is the space of `d_n x d_n`
matrices and `S_r^n` is `M_n` with the Schatten norm of exponent `r`.

## Part 1: `1 < q < infinity`

**Setup.** Suppose `||phi_n(s_1)phi_n(s_2)^* - 1||_q` does not tend to `0` for some `s` in a fixed finite symmetric
generating set `S` of `G`. Put `b_n(g) = phi_n(g_1)phi_n(g_2)^* - 1` and `tau_n = max_(s in S) ||b_n(s)||_q`. After passing to a
subsequence, `tau_n >= c > 0`. Fix a nonprincipal ultrafilter `omega`.

For `g` in `G` let `rho_n(g)z = phi_n(g_1) z phi_n(g_2)^*` on `M_n`. It is isometric on every `S_r^n`, `1 <= r <= infinity`,
and unitary on `S_2^n`. Since `||.||_op <= ||.||_q`, all multiplicative defects of `phi_n` tend to `0` in operator norm. So

```text
|| rho_n(g)rho_n(h) - rho_n(gh) ||_(S_r^n -> S_r^n) -> 0,   uniformly in r in [1, infinity].        (1)
```

Also `phi_n(1) -> 1`, because `phi_n(1)^2 - phi_n(1) -> 0`. Hence `rho_n` induces a homomorphism `rho` from `G` to the linear
isometries of the Banach space ultraproduct `L = prod_omega S_q^n`, and a unitary representation `pi` of `G` on the Hilbert
space `H = prod_omega S_2^n`.

**The cocycle.** Expanding,
`rho_n(g)b_n(h) + b_n(g) = phi_n(g_1)phi_n(h_1)phi_n(h_2)^*phi_n(g_2)^* - 1`, so

```text
|| b_n(gh) - rho_n(g)b_n(h) - b_n(g) ||_q -> 0.        (2)
```

By (2), `||b_n(g)||_q <= |g|_S tau_n + o(1)`. As `tau_n >= c`, the class `b(g) = [b_n(g)/tau_n]` lies in `L`, and
`b(gh) = b(g) + rho(g)b(h)` exactly. If `lambda` is in `Lambda` then `lambda_1 = lambda_2` in `D`, so `b(lambda) = 0`. By the
choice of `tau_n`, `max_(s in S) ||b(s)|| = 1`. We derive `b = 0`, a contradiction.

**Lemma.** A vector `z` in `L` fixed by `rho(t Gamma t^(-1))` is fixed by `rho(Gamma)`.

*Proof.* `Gamma` is finitely generated. Let `nu` be the uniform probability measure on a finite symmetric generating set
of `Gamma` containing `1`. By property (T) there is `kappa < 1` such that in every unitary representation of `Gamma` the
operator of `nu` has norm at most `kappa` on the orthogonal complement of the invariant vectors. Let `P` be the projection of
`H` onto `H^Gamma`. For `m >= 1` put `T_n = sum_gamma nu^(*m)(gamma) rho_n(gamma)` and `T'_n = rho_n(t) T_n rho_n(t)^(-1)`, and
let `T, T'` be the induced operators on `H`, or on `L`. On `H`,

```text
||T - P|| <= kappa^m,    ||T' - P'|| <= kappa^m,    P' = pi(t) P pi(t)^*.        (3)
```

`P'` is the projection onto `H^(t Gamma t^(-1))`, which contains `H^Gamma`. So `P <= P'`.

*`P = P'`.* Let `A` be the norm ultraproduct `prod_omega B(S_2^n)`. It acts isometrically on `H`, and `P` is in `A` by (3).
Projections lift: `P = [P_n]` with projections `P_n`, and `P' = [P'_n]` with `P'_n = rho_n(t) P_n rho_n(t)^*`, of the same
finite rank as `P_n`. From `P <= P'`, `||(1 - P'_n)P_n|| -> 0` along `omega`. For two projections of equal finite rank with
`||(1 - P'_n)P_n|| < 1` one has `||P_n - P'_n|| = ||(1 - P'_n)P_n||`. So `P = P'`.

*Interpolation.* Let `X_n = (1 - T_n)T'_n`. On `H` it induces
`(1 - T)T' = (1 - P)P' + (P - T)T' + (1 - P)(T' - P')`, and `(1 - P)P' = 0`. So `lim_omega ||X_n||_(2->2) <= 2 kappa^m`. On `S_1^n` and
on `S_infinity^n`, `||X_n|| <= 2`, since `T_n, T'_n` are contractions there. The spaces `S_r^n` interpolate isometrically by the
complex method. Let `theta = 2/q` if `q >= 2` and `theta = 2 - 2/q` if `q <= 2`. Then `0 < theta <= 1` and

```text
lim_omega ||X_n||_(q->q) <= 2^(1-theta) (2 kappa^m)^theta = 2 kappa^(m theta).        (4)
```

In the same way, for `gamma` in `Gamma`, `(pi(gamma) - 1)T = (pi(gamma) - 1)(T - P)` gives

```text
lim_omega ||(rho_n(gamma) - 1)T_n||_(q->q) <= 2 kappa^(m theta).        (5)
```

By (1), on `L` the operator `T'` is `sum_gamma nu^(*m)(gamma) rho(t gamma t^(-1))`, so `T'z = z`. By (4),
`||z - Tz|| = ||(1 - T)T'z|| <= 2 kappa^(m theta)||z||`. With (5),
`||rho(gamma)z - z|| <= 2||z - Tz|| + ||(rho(gamma) - 1)Tz|| <= 6 kappa^(m theta)||z||`. Let `m -> infinity`. QED

**Conclusion of part 1.** Let `gamma` be in `Gamma` and `gamma' = t gamma t^(-1)`, which is in `Gamma`. Since `b` vanishes on
`Gamma`,

```text
b(t) = b(t) + rho(t)b(gamma) = b(t gamma) = b(gamma' t) = b(gamma') + rho(gamma')b(t) = rho(gamma')b(t).
```

So `b(t)` is fixed by `rho(t Gamma t^(-1))`, and by the Lemma by `rho(Gamma)`. Therefore

```text
b(t^(-1) gamma t) = b(t^(-1)) + rho(t^(-1))( b(gamma) + rho(gamma)b(t) ) = b(t^(-1)) + rho(t^(-1))b(t) = b(1) = 0.
```

The zero set of a cocycle is a subgroup. It contains `Lambda` and `t^(-1) Gamma t`, so it is `G`, and `b = 0`. This contradicts
`max_(s in S)||b(s)|| = 1`.

Hence `||b_n(s)||_q -> 0` for `s` in `S`, and by (2) for all `g` in `G`. So `||phi_n(g_1) - phi_n(g_2)||_q -> 0`. An element `k` of `K` is a
word in letters `g_1` and `h_2`. Replacing every `h_2` by `h_1` changes the product of the values of `phi_n` by `o(1)` in `S_q`, and
the resulting word evaluates in `D` to the first copy of the fold image of `k`, which is `1`. So `||phi_n(k) - 1||_q -> 0`.

## Part 2: `0 < q <= 1`

`||.||_2 <= ||.||_q`, so an `S_q`-asymptotic homomorphism is an `S_2`-asymptotic homomorphism, and part 1 with exponent `2`
gives `||phi_n(k) - 1||_2 -> 0` for `k` in `K`. If `||phi_n(x) - 1||_r` and `||phi_n(y) - 1||_r` tend to `0`, then

```text
phi_n(x)phi_n(y) - phi_n(y)phi_n(x) = [phi_n(x) - 1, phi_n(y) - 1]
```

tends to `0` in `S_(r/2)` by Hoelder's inequality, valid for all positive exponents. The defects tend to `0` in `S_q`. So
`||phi_n([x,y]) - 1||_s -> 0` for `s = max(r/2, q)`. The elements `x` with `||phi_n(x) - 1||_s -> 0` form a subgroup. By induction every
`x` in `K^(j)` has `||phi_n(x) - 1||_s -> 0` with `s = max(2^(1-j), q)`, which is `q` once `2^(1-j) <= q`.

## The kernel

The fold map is injective on each conjugate of each vertex group, so `K` acts freely on the Bass--Serre tree of `D`, and `K`
is free. Since `D = K G_1 = K G_2`, the quotient graph has two vertices, and its edges correspond to `K\D/Lambda = G/Lambda`. So
collapsing one edge leaves one vertex and `|G : Lambda| - 1` loops, which is the rank of `K`. If the index is at least `3`, `K` is nonabelian free, all `K^(j)` are nontrivial, and `D` has a
nontrivial `S_q`-invisible element for every `0 < q < infinity`.

## The example

`Gamma = SL_(n-1)(Z) x| Z^(n-1)` consists of the block matrices with rows `(A, v)` and `(0, 1)`. For `n - 1 >= 3` it is a lattice in
`SL_(n-1)(R) x| R^(n-1)`, which has property (T) (Bekka--de la Harpe--Valette, *Kazhdan's Property (T)*, Corollary 1.4.16), so
`Gamma` has (T) (same book, Theorem 1.7.1). `t = diag(p,...,p,p^(-(n-1)))` has determinant `1` and `t(A,v)t^(-1) = (A, p^n v)`, so
`t Gamma t^(-1) <= Gamma`. The group generated by `SL_n(Z)` and `t^(-1) Gamma t` contains the elementary matrix `e_(1n)(p^(-n))`, hence all
`e_(ij)(p^(-n))`, by conjugation with signed permutation matrices in `SL_n(Z)`. From `[e_(ij)(x), e_(jk)(y)] = e_(ik)(xy)` it contains
`e_(ij)(p^(-kn))` for all `k`, hence `e_(ij)(x)` for all `x` in `Z[1/p]`. These generate `SL_n(Z[1/p])`, because `Z[1/p]` is Euclidean. `G` is
finitely generated and `|G : Lambda|` is infinite.
