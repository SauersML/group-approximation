---
rg: 2
id: conjugacy-and-projective-rank-null-sequences-agree-proof
kind: route
title: Count matrices of small rank for one direction and centralizers through a minimal generating set of the natural module for the other
target: conjugacy-and-projective-rank-null-sequences-agree
requires: []
---

The proof uses the classification of finite simple groups, the orders of the classical groups, and one published theorem:

**(NS)** Nikolov--Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, arXiv:1102.3037, Proposition 1.24: for every `r` there is `e = e(r) > 0` such that every proper
subgroup of a finite simple group `S` of rank at most `r` has index at least `|S|^e`.

`O(1)` denotes a quantity bounded by an absolute constant. "Null" means: tends to `0` along `U`.

## 1. The embeddings

- **Alternating groups.** `A_n <= SL_n(F_2) = PSL_n(F_2)` by permutation matrices.
- **Classical groups.** `S = X/Z(X)`, where `X` is `SL_n(q)`, `Sp_n(q)`, `SU_n(q)` or `Omega_n^(+-)(q)` on its natural module `V` of dimension `n` over `K`, with `K = F_(q^2)` for `SU` and `K = F_q` otherwise.
  For orthogonal groups of odd dimension `n` let `q` be odd; in characteristic two these groups are symplectic groups of dimension `n - 1` and are treated as such. `X` lies in `SL_n(K)`, and `Z(X)` consists of the scalar matrices in `X`, because `V` is absolutely irreducible. So `S`
  embeds in `PSL_n(K)`. For `X = SL_n(q)` this is the identity.
- **All others.** A group of exceptional Lie type, twisted or not, acts faithfully on a module of dimension at most `248` over a finite field. The Tits group and the sporadic groups are finitely many (the derived groups of `Sp_4(2)`, `G_2(2)` and `^2G_2(3)` are isomorphic to groups already listed), and each has a faithful
  module over `F_2`. Let `S` act faithfully on `F^N`. `S` is perfect, so it lies in `SL_N(F)`. `S` has trivial centre, so it contains no scalar except `1`. So `S` embeds in `PSL_N(F)`.

There are finitely many types, so along `U` one type occurs, and either `N_i` is bounded on a set in `U` or `N_i -> infinity` along `U`.

## 2. Bounded dimension

Let `N_i <= N`. If `g_i != 1` then `l^pr(theta(g_i)) >= 1/N`. The ranks of the `S_i` are bounded (finitely many alternating and sporadic groups can occur, and for these some `e` works as in (NS), since every proper subgroup has index at least `2`). The
centralizer of `g_i != 1` is a proper subgroup, so (NS) gives `l^c(g_i) >= e` with a fixed `e > 0`. So in both lengths a sequence is null iff `g_i = 1` on a set in `U`.

From now on `N_i = n -> infinity`, and the type is alternating or classical.

## 3. Alternating groups

Let `g in A_n` have support of size `t` and `z` cycles, fixed points included. The only scalar in `F_2^x` is `1` and `rk(g - 0) = n`, so `l^pr(g) = rk(g - 1)/n = (n - z)/n`. A nontrivial cycle has length at least `2`, so `t/2 <= n - z <= t`.

- **`l^pr` null implies `l^c` null.** At most `C(n,t) t! <= n^t` permutations have a support of size `t`. Since `log|A_n| >= n log n - n - log 2`, we get `l^c(g) <= t log n/(n log n - n - log 2)`, and `t <= 2(n - z)`.
- **`l^c` null implies `l^pr` null.** If `g` has `a_m` cycles of length `m`, its centralizer in `S_n` has order `prod_m m^(a_m) a_m!`. Here `prod a_m! <= z! <= n^z` with `z <= n - t/2`, and `sum_(m >= 2) a_m log m <= t/2` because `log m <= m/2`.
  So the class of `g` in `S_n` has at least `exp((t/2) log n - n - t/2)` elements, and the class in `A_n` at least half as many. If `t >= eps n` on a set in `U`, then `lim_U l^c(g) >= eps/2`.

## 4. Classical groups: small rank implies a small class

Let `Q = |K|` and let `h in X` be a lift of `g`. Put `r = min rk(h - lambda)` over `lambda in K`. As `h` is invertible, `lambda = 0` gives `rk = n`, and `r <= n` always.
The orders are

    |SL_n(q)| = Q^(n^2 + O(1)),   |Sp_n(q)| = Q^((n^2 + n)/2 + O(1)),   |Omega_n(q)| = Q^((n^2 - n)/2 + O(1)),   |SU_n(q)| = Q^(n^2/2 + O(1)),      (1)

because the order formulas are a power of `q` times a product of factors `1 +- q^(-i)`, each occurring at most twice, and such products lie between two positive absolute constants, `Omega` has index at most `4` in the full isometry group, and `Q >= 2`. The centre of `X` has order at most `Q`, so (1) also holds for `S`.

A matrix of rank at most `r` is the product of an `n x r` and an `r x n` matrix. So at most `Q * Q^(2nr)` matrices have rank distance at most `r` from the scalars. Every element of the class of `g` has a lift among them. So
`l^c(g) <= (2nr + 1)/(n^2/2 - n/2 - O(1))`, which is null if `r/n` is.

## 5. Classical groups: a small class implies small rank

Put `s = min(r, n/2)`.

**Generators.** Consider `V` as a module over `K[h]`, and let `k` be the least number of generators. By the structure theorem `k` is the maximum over the monic irreducible polynomials `p` of `dim ker p(h) / deg p`. For `p = x - lambda` this is `n - rk(h - lambda) <= n - r`. For
`deg p >= 2` it is at most `n/2`. So `k <= n - s`. Let `v_1, ..., v_k` generate `V`. They are linearly independent over `K`, since otherwise one of them could be left out. A linear map that commutes with `h` is determined by the images of `v_1, ..., v_k`.

**`X = SL_n(q)`.** There are at most `Q^(nk) <= Q^(n(n - s))` choices of the images. So the centralizer of `h` in `X` has at most that many elements, and the class of `h` in `X` at least `Q^(ns - O(1))`.

**`X = Sp, SU, Omega`.** `X` preserves a nondegenerate form `B` on `V`, bilinear or sesquilinear. (For `Omega` in even dimension and characteristic two this is the polar form of the quadratic form, which is nondegenerate.) Let `x` be an isometry of `B` that commutes with `h`, and `w_i = x v_i`. The `w_i` are linearly independent. Given
`w_1, ..., w_j`, the vector `w_(j+1)` satisfies the `j` equations `B(w_(j+1), w_i) = B(v_(j+1), v_i)`, `i <= j`. (Take the variable in which `B` is linear.) They are independent affine conditions, because `B` is nondegenerate and the `w_i` are independent. So there are at most `Q^(n - j)` choices for `w_(j+1)`, and the
centralizer has at most `Q^(f(k))` elements with `f(k) = nk - k(k - 1)/2`. The function `f` increases on `[0, n + 1/2]` and `k <= n - s`, so `f(k) <= f(n - s) = (n^2 + n - s^2 - s)/2`. With (1), the class of `h` in `X` has at least

    Q^((s^2 + s)/2 - n - O(1))

elements in all three cases.

**Down to `S`.** The map from the class of `h` in `X` to the class of `g` in `S` has fibres of at most `|Z(X)| <= Q` elements. So these bounds hold for `S` as well.

**Conclusion.** Suppose `r >= eps n` on a set in `U`, `eps > 0`. Then `s >= min(eps, 1/2) n`. With (1), `lim_U l^c(g)` is at least `min(eps, 1/2)` for `SL` and at least `min(eps, 1/2)^2` in the other cases. So if `l^c` is null, `r/n = l^pr` is null.

## 6. The three items

Item 1 is Sections 2 to 5. For item 2, both lengths are invariant length functions, so the null sequences form a normal subgroup of the product and the ultraproduct is the quotient by it. The product of the homomorphisms `theta_(S_i)` maps null sequences to null sequences by one direction of item 1, so it induces a homomorphism, which is
injective by the other direction. Item 3 is the case `theta_S = 1`. QED
