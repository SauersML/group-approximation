---
rg: 2
id: burton-juschenko-criterion-survives-finite-kernels-proof
kind: route
title: Truncate the 2-adic orders at the torsion level, then use only the halving relation
target: burton-juschenko-criterion-survives-finite-kernels
requires: []
---

`Z` is the centre of `Gamma`. As `Y` and `D` normalize `Gamma`, they normalize `Z`. For an element `x` of finite order in a group, `k(x)` is the exponent of `2` in its order.

## 1. What is taken from the paper

From Burton and Juschenko, https://arxiv.org/abs/2612.02968, Section 2, up to and including Lemma 2.2. Suppose `P` is sofic, with a sofic approximation on finite sets `V_n`. Fix finitely many elements of `Z` and finitely many relations among them of two kinds: products inside `Z`, and `s g s^(-1) = g'` with `s` in `{Y,D}`. After passing to a subsequence, `V_n` is divided into
components, and all but `o(|V_n|)` points lie in *retained* components `C`, for which there is a finite group `H_C` and, for each of the fixed elements `g`, a class `g_C` in `H_C`, such that

- (a) the classes `g_C` commute, and products of the fixed elements go to products of classes;
- (b) if `g` has finite order `q` in `P`, then `g_C^q = 1`; and `j_C != 1`;
- (c) for `s` in `{Y,D}` and `v` uniform in `V_n`, with probability `1-o(1)` the components `C` of `v` and `C'` of `s_n(v)` are a retained pair, where `s_n` is the permutation of `V_n` that approximates `s`, and there is an injective homomorphism `H_(C') -> H_C` that sends `g'_(C')` to `g_C` for every fixed relation `s g s^(-1) = g'`.

The paper states this for its elements `a,b,c,j` and its relations. The proofs use only that they are finitely many words representing central elements of `Gamma`, and finitely many relations, each of which fails on `o(|V_n|)` points. So they apply to `a,b,c,j,t,u,a^2,at,bu` as well, with the products `a a = a^2`, `a t = at`, `b u = bu` and the relations `g^q = 1` for `g` in `{j,t,u}` added to the list.

## 2. Proof of item 1

Suppose `P` is sofic. Take Section 1 for `a,b,c,j,t,u,a^2,at,bu` and the relations

`Y a Y^(-1) = b`, `Y b Y^(-1) = c`, `Y c Y^(-1) = at`, `D a^2 D^(-1) = a`, `D b D^(-1) = bu`.

Choose an integer `M >= 2` such that the orders of `t` and `u` divide `2^M`. At a uniform point `v` with retained component `C` put `(p,q,r) = (k(a_C), k(b_C), k(c_C))`, and `(0,0,0)` at the other points. For `s` in `{Y,D}` write `(p',q',r')` for the triple at `s_n(v)`. It has the same distribution as `(p,q,r)`, since `s_n` is a permutation.

**(1) Truncation.** If `x,y` are commuting elements of finite order and `k(y) <= M`, then `max(k(xy), M) = max(k(x), M)`. Indeed if `k(x) > M` then `k(xy) = k(x)`, and otherwise both `k(x)` and `k(xy)` are at most `M`.

**(2) Transport.** Injective homomorphisms preserve orders. So by (c) and (1), with probability `1-o(1)`,

- for `D`: `p' = max(p-1, 0)` and `max(q', M) = max(q, M)`;
- for `Y`: `q' = p`, `r' = q` and `max(p', M) = max(r, M)`.

**(3) `Pr{p = max(q,M)} = o(1)`.** For `D`, with probability `1-o(1)`: `p' < max(q',M)` holds exactly when `max(p-1,0) < max(q,M)`, that is, as `M >= 1`, exactly when `p <= max(q,M)`. The pairs `(p,q)` and `(p',q')` have the same distribution. So `Pr{p < max(q,M)} = Pr{p <= max(q,M)} + o(1)`.

**(4) `Pr{q = max(r,M)} = o(1)` and `Pr{r = max(p,M)} = o(1)`.** Apply (2) for `Y`. The event `p = max(q,M)` at `v` is the event `q' = max(r',M)` at `Y_n(v)`; as `Y_n(v)` is uniform, the first claim follows from (3). The event `q = max(r,M)` at `v` is the event `r' = max(p',M)` at `Y_n(v)`; the second claim follows from the first.

**(5) `Pr{max(p,q,r) >= M} = o(1)`.** Let `C` be retained and `m = max(p,q,r) >= M`. The commuting elements `a_C, b_C, c_C, j_C^(-1)` have product `1`, so the maximum of `p, q, r, k(j_C)` is attained at least twice. As `k(j_C) <= 1 < M <= m`, two of `p,q,r` are equal to `m`. In the cyclic order `p -> q -> r -> p` one of these two is followed by the other. So one of the equalities
`p = max(q,M)`, `q = max(r,M)`, `r = max(p,M)` holds. By (3) and (4) this has probability `o(1)`.

**(6) `Pr{p >= 1} = o(1)`.** Let `f = min(p,M)` and `f' = min(p',M)`. They have the same expectation. By (5) and (2) for `D`, with probability `1-o(1)` we have `p < M` and `p' = max(p-1,0)`, so `f' = f - 1` if `p >= 1` and `f' = f` if `p = 0`. As `f,f'` are bounded by the constant `M`, `E f' = E f - Pr{p >= 1} + o(1)`. So `Pr{p >= 1} = o(1)`.

**(7) End.** By (2) for `Y`, `q' = p` and `r' = q` with probability `1-o(1)`, so also `Pr{q >= 1} = o(1)` and `Pr{r >= 1} = o(1)`. So on some retained component `a_C, b_C, c_C` have odd order. They commute, so `j_C = a_C b_C c_C` has odd order. But `j_C^2 = 1` and `j_C != 1`. Contradiction. This proves item 1.

## 3. Proof of item 2

As `N` meets `P` in a finite normal subgroup of `P` and `P/(P cap N)` embeds in `G/N`, and subgroups of sofic groups are sofic, we may assume `G = P`. Write bars for images in `P/N`. The image of `Gamma` is finitely generated, has property (T), and is infinite since `N` is finite. Images of `Z` are central in it, and the images of `Y,D` normalize it.

**The roots of `j`.** For `n >= 0` put `a_n = D^n a D^(-n)`, `b_n = Y a_n Y^(-1)`, `c_n = Y b_n Y^(-1)` and `x_n = a_n b_n c_n`. All lie in `Z`. From `D a^2 D^(-1) = a` we get `a_1^2 = a`, and conjugating by `D^n`, `a_(n+1)^2 = a_n`. Conjugating by `Y` and multiplying in the abelian group `Z` gives `x_(n+1)^2 = x_n`. Also `x_0 = abc = j`. So `x_n` has order `2^(n+1)`. The `x_n` are pairwise different, so
some `x_n` is not in the finite group `N`. Let `m` be the least such `n`.

**The new data.** The elements `a_m, b_m, c_m, x_m` of `Z` have product relation `a_m b_m c_m = x_m`, and we check the relations of item 1 for their images.

- *The image of `x_m` has order two.* It is not `1`. If `m = 0`, then `x_0^2 = j^2 = 1`. If `m >= 1`, then `x_m^2 = x_(m-1)` is in `N`.
- `Y a_m Y^(-1) = b_m` and `Y b_m Y^(-1) = c_m` by definition.
- `D a_m^2 D^(-1) = a_m`. For `m = 0` this is given. For `m >= 1`, `D a_m^2 D^(-1) = D a_(m-1) D^(-1) = a_m`.
- `Y c_m Y^(-1) = a_m t` with `t` in `Z` and `t^(2^m) = 1`. Indeed `a_m^(2^m) = a`, and `(Y c_m Y^(-1))^(2^m) = Y^3 a Y^(-3) = Y c Y^(-1) = a`. As `Z` is abelian, the quotient `t` of the two elements satisfies `t^(2^m) = 1`.
- `D b_m D^(-1) = b_m u` with `u` in `Z` and `u^(2^m) = 1`. Indeed `b_m^(2^m) = Y a Y^(-1) = b` and `D b D^(-1) = b`.

So `P/N` with the images of `Gamma, a_m, b_m, c_m, x_m, Y, D, t, u` satisfies the hypotheses of item 1. Hence `P/N` is nonsofic. QED

## Remark

For `N = {1,j}` one has `m = 1`: the obstruction in `P/{1,j}` is the image of an element of order four whose square is `j`.
