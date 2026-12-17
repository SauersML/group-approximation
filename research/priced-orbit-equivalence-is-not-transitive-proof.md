---
rg: 2
id: priced-orbit-equivalence-is-not-transitive-proof
kind: route
title: "One step of the chain can stretch a pattern by at most two scales: the number of steps counts scales, up to a factor of 2"
target: priced-orbit-equivalence-is-not-transitive
requires: [priced-orbit-equivalence-is-not-classifiable]
---

We use Sections 1 to 5 and Lemma 5 of `priced-orbit-equivalence-is-not-classifiable-proof`, for the tree with one node. We write `y^i` for the only coordinate, `R_i(y; c)` for `R_i(y, *; c)`, and always `j = i + 1`.

**The function.** `φ` is nondecreasing and unbounded, `φ(t)/t` is nonincreasing and tends to 0. So `φ` is continuous and positive on `(0, ∞)`, and `t/φ(t)` is nondecreasing. For `C >= 1` we have `φ(t/C) >= φ(t)/C`. So the constant `C` in the definition can be taken to be 1.

## 1. The transformations

Let `ψ` be the function of Lemma 5 for `φ`. When `H_i` is chosen, let `Λ_(i,0)` be a power of 2 that is a multiple of `a_i H_i`, such that `φ(t) <= 2^(-9i) t` for all `t >= Λ_(i,0)`. For `k = 0, ..., i-1` let `Λ_(i,k+1)` be the largest power of 2 with

    φ(3 Λ_(i,k+1))  <=  2^(-i) Λ_(i,k).                                               (1.1)

`Λ_(i,k)` has this property, so `Λ_(i,k+1) >= Λ_(i,k)`. Twice `Λ_(i,k+1)` does not have it, so `2^(-i) Λ_(i,k) < φ(6 Λ_(i,k+1)) <= 6 · 2^(-9i) Λ_(i,k+1)`. Hence

    φ(6 Λ_(i,k+1)) > 2^(-i) Λ_(i,k)     and     Λ_(i,k+1) >= 2^(5i) Λ_(i,k).          (1.2)

Put `Q_j = 2 Λ_(i,i)`, and choose `v_j`, `D_j`, `H_j` as in Section 2 there, for the function `ψ`, and `H_j` also so large that `φ(2 H_j) <= 2^(-j) H_j`. For `0 <= k <= i` let

    c_i^k(x)  =  ( ⌊x/H_i⌋ mod a_i/2 )  +  (a_i/2) · ( ⌊x/Λ_(i,k)⌋ mod 2 ).

So the list of `a_i` old blocks is cut into two halves. The first half is repeated on a stretch of length `Λ_(i,k)`, then the second half on a stretch of the same length, and so on. This is an order of level `i` with `C_i = [a_i]`. For sequences `f` with `0 <= f(i) <= i`, `i >= I`, let `S_f` be the transformation with the orders `c_i^(f(i))`.

## 2. One step moves every `f(i)` by one

**(2.1)** *If `|f(i) - g(i)| <= 1` for all `i`, then `S_f` and `S_g` are `φ`-integrably orbit equivalent.*

*Proof.* Every 2-adic `x` is a sum of `x_i H_i`, `i >= I`, with digits `0 <= x_i < H_j/H_i`. We define a permutation `π_i` of the digits `x_i`. If `f(i) = g(i)`, it is the identity. Let `{f(i), g(i)} = {k, k+1}`, `Λ = Λ_(i,k)`, `Λ' = Λ_(i,k+1)`. Cut each interval `[2rΛ', 2(r+1)Λ')` into pieces of length `Λ`. Move the pieces with even number, in their order, into the first half of the interval, and the others, in their order, into the second half. The pieces are moved by multiples of `Λ`, so by multiples of `(a_i/2) H_i`. So this gives a permutation `π` of the digits `x_i`, and it turns `c_i^k` into `c_i^(k+1)`. Let `π_i = π` if `f(i) = k`, and its inverse if `f(i) = k+1`.

Let `Θ` map the point `(x, (y^i))` of the space of `S_f` to `(x', (y^i))`, where `x'` has the digits `π_i(x_i)`. By the choice of the `π_i` this is a point of the space of `S_g`. `Θ` is an isomorphism of measure spaces. Outside a set of measure 0 two points lie in the same orbit if and only if their digits and their `y^i` agree for all large `i`. So `Θ` maps orbits onto orbits.

Let `x_q` be the first digit of `x` that is not the largest possible one. Then `x + 1` has the digits 0 below level `q`, the digit `x_q + 1`, and the digits of `x` above. This level is `q` or larger with probability `1/H_q`. If `x_q` and `x_q + 1` belong to the same piece, or if `π_q` is the identity, then `Θ(S_f x)` and `Θ(x)` have distance at most `2 H_q` for `S_g`. If not, then `x + 1` is divisible by the length `Λ` of the pieces of level `q`, which has probability `1/Λ`, and the distance is at most `2Λ' + H_q <= 3Λ'`. (This is also true if `x_q` and `x_q + 1` lie in different intervals of length `2Λ'`: the first and the last piece of each interval stay where they are, so then the new digits differ by 1 again.) So the integral of `φ` of the distance is at most

    sum over q >= I of ( φ(2 H_q)/H_q + φ(3Λ')/Λ )  <=  φ(2) + sum over q >= I of 2 · 2^(-q)  <  ∞,

by (1.1). The inverse of `π_q` moves pieces of the same length by the same distances. So the same bound holds for the other cocycle. ∎

If `|f(i) - g(i)| <= n` for all `i`, then there are `f = f_0, f_1, ..., f_n = g` such that neighbours differ by at most 1 everywhere. So `S_f` and `S_g` are joined by a `φ`-chain with `n` steps. If `f(i) = g(i)` for all `i >= q`, then `S_f` and `S_g` are isomorphic: keep `x` and the `y^i` with `i >= q`. This proves (i).

## 3. `n` steps move `f(i)` by at most `2n`

Suppose that `S_g = T_0, T_1, ..., T_n = S_f` is a chain, that is, neighbours are `φ`-integrably orbit equivalent. We may think that all act on one space `(X, μ)` with the same orbits, and write `T_r x = T_(r+1)^(β_r(x)) x`. Let `K` be a common bound for the integrals of the `φ(|β_r|)`. Suppose that `f(i) > g(i) + 2n` for infinitely many `i`. From now on `i` is one of these, and large; let `k = g(i)`. Then `k + 2n + 1 <= f(i) <= i`, so all numbers `Λ_(i,s)` that we use exist. Define `w_0, ..., w_n` by

    w_0 = 2 Λ_(i,k),        φ(w_(r+1)) = i w_r.

**(3.1)** `w_r <= 2^(-2i) Λ_(i,k+2r+1)`. For `r = 0` this follows from (1.2). If it is true for `r`, let `s = k + 2r + 1`. Then `φ(w_(r+1)) <= i 2^(-2i) Λ_(i,s) < 2^(-i) Λ_(i,s) < φ(6 Λ_(i,s+1))`, so `w_(r+1) <= 6 Λ_(i,s+1) <= 6 · 2^(-5i) Λ_(i,s+2) <= 2^(-2i) Λ_(i,s+2)`.

**(3.2)** *Let `J_r(x)` be the set of all `T_r^m x` with `|m| <= w_r`. Then `J_0(x)` is contained in `J_n(x)` outside a set of measure `6nK/i`.* It is enough to show that `J_r(x)` is contained in `J_(r+1)(x)` outside a set of measure `6K/i`. Let `N(x)` be the sum of all `|β_r(T_r^m x)|`, `|m| <= w_r`. If `N(x) <= w_(r+1)`, then `J_r(x)` is contained in `J_(r+1)(x)`. First, `|β_r| > w_(r+1)` has measure at most `K/φ(w_(r+1)) = K/(i w_r)`. So one of the terms is larger than `w_(r+1)` with probability at most `(2w_r + 1) K/(i w_r) <= 3K/i`. Second, `t <= φ(t) w_(r+1)/φ(w_(r+1))` for `0 < t <= w_(r+1)`. So the sum of the terms that are at most `w_(r+1)` has mean at most `(2w_r + 1) K w_(r+1)/(i w_r) <= 3K w_(r+1)/i`, and it is larger than `w_(r+1)` with probability at most `3K/i`.

**The contradiction.** By Lemma 5 there the two transformations `S_f` and `S_g` have `ψ`-integrable cocycles on this same space `X`. Let `y^i` and `ŷ^i` be the coordinates on `X` for `S_f` and `S_g`. By (5.1) there

    μ( y^i = ŷ^i )  >  4/5     for all large i.                                        (3.3)

Consider the sets `V` of `w_0 = 2Λ_(i,k)` consecutive points for `S_g` that start at a multiple of `w_0`. Such a `V` lies in one block of `S_g` of level `j`, and it is a whole period of the order `c_i^k` of `S_g`. So `ŷ^i` has on `V` the law of `R_i(p̂; ĉ)`, with a fixed `p̂` and `ĉ` uniform in `[a_i]`. If `x` is in `V`, then `V` is contained in `J_0(x)`. Let `Λ = Λ_(i,f(i))`. By (3.1) `w_n <= 2^(-2i) Λ`. A point `x` has distance at most `w_n` from an end of its stretch, that is from a multiple of `Λ` in the odometer coordinate of `S_f`, with probability at most `3 · 2^(-2i)`. For all other `x` outside the exceptional set of (3.2), all of `V` lies in one stretch of `S_f`. There `y^i = R_i(p; c)` with a fixed `p`, and all `c` lie in one half `E` of `[a_i]`. The other `V` consist of exceptional points only.

If `p != p̂`, then by (R1) `y^i = ŷ^i` on at most the fraction `40 δ_i` of `V`. If `p = p̂`, then `y^i = ŷ^i` only where `ĉ` is in `E`, which is half of `V`, and by (R1) on a further fraction `40 δ_i`. Together

    μ( y^i = ŷ^i )  <=  1/2 + 40 δ_i + 6nK/i + 3 · 2^(-2i).

For large `i` this contradicts (3.3). So `f(i) <= g(i) + 2n` for all large `i`. A chain can be read backwards, so also `g(i) <= f(i) + 2n`. This proves (ii). ∎

## 4. The consequences

**Not transitive.** Let `f = 0` and `g(i) = min(i, m)`. By (i) there is a chain with `m` steps, by (ii) none with fewer than `m/2` steps. For `m = 3`: `S_f` and `S_g` are joined by a chain with 3 steps, but they are not `φ`-integrably orbit equivalent. If the relation were transitive, they would be.

**Not an orbit equivalence relation of a Polish group.** By (i) and (ii) `f -> S_f` reduces the relation "`f - g` is bounded" on the product of the `{0, ..., i}` to the relation "joined by a `φ`-chain". C. Rosendal (*Cofinal families of Borel equivalence relations and quasiorders*, J. Symbolic Logic 70 (2005)) proved that every `K_σ` equivalence relation reduces to it. One of them is `E_1`: two sequences of points of the Cantor set are equivalent if they agree from some place on. By A. Kechris and A. Louveau (*The classification of hypersmooth Borel equivalence relations*, J. Amer. Math. Soc. 10 (1997), Theorem 4.2) `E_1` does not reduce to the orbit equivalence relation of any Borel action of a Polish group. ∎
