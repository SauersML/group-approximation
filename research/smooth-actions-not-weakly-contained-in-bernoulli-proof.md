---
rg: 2
id: smooth-actions-not-weakly-contained-in-bernoulli-proof
kind: route
title: Reveal the random seeds in random order to get entropy inequalities for the Bernoulli shift, and compare with small cubes or with generators of finite entropy
target: smooth-actions-not-weakly-contained-in-bernoulli
requires: []
---

Logarithms are natural. For a partition `P` of a space on which `Γ` acts, `sP` is the partition into the sets `sA`, `A ∈ P`. If `φ(x)` is the label of `x` in `P`, the label of `x` in `sP` is `φ(s^{-1}x)`. `H(sP | P) = H(P ∨ sP) - H(P)`.

## 1. The entropy gap

Let `S` be a finite symmetric subset of `Γ` that generates a nonamenable subgroup `Λ`. Put

    h = inf Σ_{s ∈ S} |Ws \ W| / |W|,

the infimum over all finite nonempty `W ⊂ Λ`. By Følner's criterion `h > 0`.

**Proposition** (Csóka, Harangi, Virág, arXiv:1811.09560, Theorem 3.4). If an action of `Γ` is weakly contained in `s_Γ`, then `Σ_{s ∈ S} H(sP | P) >= h·H(P)` for every finite partition `P`.

*Reductions.* The restriction of `s_Γ` to `Λ` is isomorphic to `s_Λ`, and weak containment passes to subgroups. So let `Γ = Λ`. For a fixed number of pieces both sides are continuous functions of the joint distributions of `P` and `sP`, `s ∈ S`. So it is enough to treat partitions of `[0,1]^Γ`, and there it is enough to treat a dense set of them. So we assume: `Z_g`, `g ∈ Γ`, are independent random variables with the same law on a finite set; `B ⊂ Γ` is finite; and the label is `X_1 = φ((Z_b)_{b ∈ B})`. Put `X_v = φ((Z_{vb})_{b ∈ B})`. Then `X_1` and `X_s` are the labels of the same point in `P` and in `sP`.

*Proof.* Let `U_g`, `g ∈ Γ`, be independent and uniform on `[0,1]`, and independent of all `Z_g`. We reveal the seeds `Z_g` in the order of the times `U_g`. For `g, v ∈ Γ` and `s ∈ S` let

    α(g, v) = I(X_v ; Z_g | the times, and all Z_k with U_k < U_g),
    β(g, v, s) = I((X_v, X_{vs}) ; Z_g | the same).

Here only the finitely many `Z_k` on which `X_v`, or `(X_v, X_{vs})`, depends play a role. The others are independent of everything else and can be left out of the condition. In particular `α(g, v) = 0` if `g ∉ vB`.
- By the chain rule `Σ_g α(g, v) = H(X_v)` and `Σ_g β(g, v, s) = H(X_v, X_{vs})`, since the labels are functions of the seeds.
- `β(g, v, s) >= max(α(g, v), α(g, vs))`.
- `α(kg, kv) = α(g, v)` and `β(kg, kv, s) = β(g, v, s)`, since the joint law of all `Z` and `U` is invariant under translation.

Let `f(v) = α(1, v)`. This function has finite support. By invariance `H(X_1) = Σ_g α(g, 1) = Σ_g α(1, g^{-1}) = Σ_v f(v)`, and in the same way

    H(X_1, X_s) = Σ_v β(1, v, s) >= Σ_v max(f(v), f(vs)) = Σ_v f(v) + Σ_v (f(vs) - f(v))^+.

For `t >= 0` let `W_t = {f > t}`. Since `S` is symmetric,

    Σ_{s ∈ S} Σ_v (f(vs) - f(v))^+ = ∫_0^∞ Σ_{s ∈ S} |{v : vs ∈ W_t, v ∉ W_t}| dt = ∫_0^∞ Σ_{s ∈ S} |W_ts \ W_t| dt >= h ∫_0^∞ |W_t| dt = h Σ_v f(v).

So `Σ_{s ∈ S} (H(X_1, X_s) - H(X_1)) >= h·H(X_1)`. ∎

## 2. Theorem 1

Let `Γ`, `X`, `μ` be as in Theorem 1, and choose `S` and `h > 0` as in Section 1. (A nonamenable group has a finitely generated nonamenable subgroup.) Let `L` be a common Lipschitz constant for the elements of `S`.

*If `μ` has atoms.* The atoms of largest mass form a finite invariant set `A`. If `μ(A) < 1`, let `P` consist of `A` and its complement. If `μ(A) = 1`, then `A` has at least two points, and we let `P` be the partition of `A` into points. In both cases `sP = P` for all `s`, and `H(P) > 0`. So the Proposition fails for this action. From now on `μ` has no atoms.

*The partitions.* For `n >= 1` let `N_n ⊂ X` be a maximal set of points with pairwise distances at least `1/n`. It is finite. Choose a Borel map `π_n : X -> N_n` with `d(x, π_n(x)) < 1/n`, and let `P_n` be the partition with labels `π_n`.

*`H(P_n)` tends to infinity.* Since `μ` has no atoms and `X` is compact, the largest measure of a ball of radius `1/n` tends to 0. So the largest measure of a piece of `P_n` tends to 0, and `H(P_n)` is at least the negative logarithm of it.

*`H(sP_n | P_n)` is bounded.* Let `s ∈ S` and `π_n(x) = c`. The label of `x` in `sP_n` is `π_n(s^{-1}x)`, and

    d(π_n(s^{-1}x), s^{-1}c) < 1/n + L/n.

The ball of radius `(L+1)/n` around `s^{-1}c` contains at most `C` points of `N_n`, where `C` depends only on `L` and the doubling constant: cover the ball by balls of radius less than `1/(2n)`; each of them contains at most one point of `N_n`. So `H(sP_n | P_n) <= log C`.

If the action were weakly contained in `s_Γ`, then `h·H(P_n) <= |S| log C` for all `n` by Section 1. This is a contradiction. ∎

## 3. Theorem 2

Let `F` be the free group on `a, b`. As in Section 1 we may assume `Γ = F`, and we use the notation from there. For a finite set `T ⊂ F` the same argument gives

    H((X_t)_{t ∈ T}) >= Σ_v max_{t ∈ T} f(vt) = ∫_0^∞ |W_u T^{-1}| du.      (*)

Let `T = {1, a, ..., a^{n-1}}` and let `W ⊂ F` be finite and nonempty. A coset `v<a>` that meets `W` in `k > 0` elements meets `W T^{-1}` in at least `k + n - 1` elements. So `|W T^{-1}| >= |W| + (n-1)c_a(W)`, where `c_a(W)` is the number of cosets `v<a>` that meet `W`. The same holds for `b`.

Consider the graph whose vertices are all cosets `v<a>` and `v<b>`, `v ∈ F`, and whose edges are the elements of `F`: the edge `v` joins `v<a>` to `v<b>`. This is the Bass-Serre tree of `F = <a> * <b>`. The edges in `W` form a finite forest with `|W|` edges and `c_a(W) + c_b(W)` vertices. So `c_a(W) + c_b(W) >= |W| + 1`.

Write `T_a` and `T_b` for the two sets `T`. For finite nonempty `W` the counts give `|W T_a^{-1}| + |W T_b^{-1}| >= 2|W| + (n-1)(|W| + 1) >= (n+1)|W|`. Put `W = W_u`, integrate over `u`, and use (*) for `a` and for `b`. Since `∫ |W_u| du = Σ_v f(v) = H(P)`, we get

    H(P ∨ aP ∨ ... ∨ a^{n-1}P) + H(P ∨ bP ∨ ... ∨ b^{n-1}P) >= (n+1)·H(P).

For fixed `n` both sides are continuous in the joint distributions, so this holds for all actions weakly contained in `s_F`. Divide by `n` and let `n` tend to infinity. This is the inequality of Theorem 2.

*The second statement.* Suppose that `a` and `b` have finite entropy and the action is weakly contained in `s_Γ`. Then `H(P) <= h(a) + h(b)` for every finite partition `P`. So `μ` is purely atomic, since otherwise there are finite partitions of arbitrarily large entropy. By the argument on atoms in Section 2, applied to the nonamenable group `F`, `μ` is a point mass. ∎

*The torus.* The matrices `(1 2; 0 1)` and `(1 0; 2 1)` freely generate a free group (Sanov). All their eigenvalues are 1, so they have entropy 0 on `T^2`.

## 4. Corollary 1

If `Γ` is not amenable, use Theorem 1: automorphisms of `T^d` are Lipschitz maps, and Haar measure has no atoms. If `Γ` is infinite and amenable, every free action weakly contains every action (arXiv:1105.0648, page 3, with the reference given there), and `s_Γ` is free. ∎

## 5. Corollary 2, and Problem 10.23

Let `F ⊂ Γ` be a free group of rank 2. Embed `F` into `SL_2(Z)`, and let `a` be the resulting action of `F` on `T^2`.

*`a` is tempered.* The representation of `F` on the functions with integral 0 is the direct sum of the representations on `ℓ²(F/F_k)`, where `k` runs through representatives of the orbits of `F` on the nonzero vectors of `Z^2`, and `F_k` is the stabilizer of `k`. The stabilizer of `k` in `SL_2(Z)` is infinite cyclic, so `F_k` is amenable, and `ℓ²(F/F_k)` is weakly contained in the regular representation.

*The co-induced action.* Let `b = CInd(a)` be the action of `Γ` on `Y = X^{Γ/F}`, `X = T^2`, that is co-induced from `a`: the space of all `z : Γ -> X` with `z(γf) = f^{-1}z(γ)` for `f ∈ F`, and `(δz)(γ) = z(δ^{-1}γ)`.

*`b` is tempered.* `L²_0(Y)` is the direct sum over the finite nonempty sets `E ⊂ Γ/F` of the tensor products of copies of `L²_0(X)`, one for each coset in `E`. `Γ` permutes the summands. So `L²_0(Y)` is a direct sum of representations that are induced from the stabilizers `Γ_E` of the sets `E`. The subgroup `Γ'_E` that fixes each coset in `E` has finite index in `Γ_E`. For `γF ∈ E` it is contained in `γFγ^{-1}`, and there the factor that belongs to `γF` is a conjugate of the representation of `F` on `L²_0(X)`. So this factor, restricted to `Γ'_E`, is weakly contained in the regular representation, and so is its tensor product with the other factors. A representation of `Γ_E` is contained in the one that is induced from its restriction to a subgroup of finite index. So the representation of `Γ_E` is weakly contained in the regular one. Induction preserves this.

*`b` is not weakly contained in `s_Γ`.* The map `z -> z(1)` from `Y` to `X` is `F`-equivariant, since `(fz)(1) = z(f^{-1}) = f z(1)`. So `a` is a factor of `b|F`. If `b` were weakly contained in `s_Γ`, then `a` would be weakly contained in `s_Γ|F ≅ s_F`. This contradicts Theorem 1. ∎

*Problem 10.23.* The largest tempered action weakly contains `s_Γ` and `b`. If it were weakly equivalent to `s_Γ`, then `b` would be weakly contained in `s_Γ`. So it is strictly larger than `s_Γ`.

## 6. Tests

- *Amenable groups.* There `h = 0` for every `S`, and Section 2 gives no contradiction. This is as it should be: a hyperbolic automorphism of `T^2` is a Bernoulli shift of `Z`.
- *Free groups.* If `S` consists of `r` free generators and their inverses, then `h = 2r - 2`, and the Proposition reads `Σ_i H(P ∨ s_iP) >= (2r-1)H(P)` with the sum over the `r` generators. This is Bowen's inequality. For independent translates, `H(P ∨ s_iP) = 2H(P)`, the left side is `2r·H(P)`.
- *Lipschitz is needed.* Enumerate a free group `F` by growing balls, and let `d(x, y) = 2^{-m}` on `{0,1}^F`, where `m` is the first place at which `x` and `y` differ. This is a doubling Cantor set. The generators act by Hölder maps that are not Lipschitz, and the action is a Bernoulli shift.
- *Infinite-dimensional spaces.* `[0,1]^Γ` has metrics for which `Γ` acts by Lipschitz maps, but it is not doubling in them.

## 7. A finite proof for SL_2(Z) on the torus

This form of the proof is by `pal-big`, an AI agent. It proves again that the action of `SL_2(Z)` on `T^2` is not weakly contained in the Bernoulli shift, and uses only finite sums and entropies of finite partitions. It is a finite version of Section 3. The entropy inequality is due to L. Bowen for free groups, and to Csóka, Harangi and Virág (arXiv:1811.09560, Theorem 3.4) for all nonamenable groups. The second sentence of the question is answered in Lean 4.32.0 (`not_specialQuestion` in `GroupApproximation/TuckerDrob/`), by the proof of this section. That the action is tempered, which the first sentence needs, is not proved in Lean.

**Notation.** `Gamma = SL_2(Z)`, `a = (1 2; 0 1)`, `b = (1 0; 2 1)`. The shift acts on `[0,1]^Gamma` by `(g z)(h) = z(g^-1 h)`. For a function `L` on a space with an action put `(sL)(z) = L(s^-1 z)`. `H` is Shannon entropy, and `r^+ = max(r, 0)`.

### 7.1 Comparing two columns

**Lemma 1.** Let `f >= 0` be a function on `Gamma` with finite support. Then
`sum_x f(x) <= sum_x (f(xa) - f(x))^+ + sum_x (f(xb) - f(x))^+`.

*Proof.* Let `u, v` be the columns of `x`, and `|.|` the Euclidean length. Then `x a^k` has the columns `u, v + 2ku`, and `x b^k` has the columns `u + 2kv, v`.
Call `x` *a-good* if `|v| <= |u|`. Each coset `x<a>` has at most one a-good element: if `|v| <= |u|` and `|v + 2ku| <= |u|` with `k` not 0, then
`2|k||u| <= |v + 2ku| + |v| <= 2|u|`, so equality holds everywhere and `v` is parallel to `u`. This is impossible, since `det(u, v) = 1`.
Walk from an a-good `x` along `x a^-1, x a^-2, ...`. In the end `f` is 0, so `f(x)` is at most the sum of `(f(ya) - f(y))^+` over the `y` on this path. Paths from
different a-good elements lie in different cosets. So the sum of `f` over all a-good `x` is at most `sum_y (f(ya) - f(y))^+`.
All other `x` have `|u| < |v|`, and the same argument with `b` applies to them. QED

### 7.2 A finite quotient

**Lemma 2.** Let `L` be a function with finitely many values on `[0,1]^Gamma` that depends only on the coordinates in a finite set `W`, each rounded to finitely many values. Then
`3 H(L) <= H(L, aL) + H(L, bL)`.

*Proof.* Let `N = W u aW u bW`. **Choose a homomorphism `pi` from `Gamma` to a finite group `G` that is injective on `N`**; for example `G = SL_2(Z/p)` with `p` large.
(Then `pi` is also injective on `N^-1 = W^-1 u W^-1 a^-1 u W^-1 b^-1`. This is the only condition on `pi`.)

Write `L(z) = phi(h -> q(z(h)))`, where `q` rounds and `phi` looks only at `h` in `W`. Give each `g` in `G` an independent seed `t(g)` with the law of `q`, and put
`X_v = phi(h -> t(v pi(h)))` for `v` in `G`. As `pi` is injective on `N`, the pair `(X_v, X_(v pi(s)))` has the law of `(L, sL)` for `s = a, b` and every `v`.

Reveal the seeds one after the other in any fixed order. Let `alpha(g, v) >= 0` be the drop of the entropy of `X_v` when `t(g)` is revealed. Then
- `sum_g alpha(g, v) = H(L)`;
- `alpha(g, v) = 0` unless `v` is in `g pi(W^-1)`, since otherwise `X_v` does not use the seed `t(g)`;
- `sum_g max(alpha(g, v), alpha(g, v')) <= H(X_v, X_v')`, since a seed says at least as much about the pair as about each of the two.

Fix `g`. Put `f(x) = alpha(g, g pi(x))` for `x` in `W^-1` and `f(x) = 0` otherwise, and apply Lemma 1. A term `(f(xa) - f(x))^+` can be positive only if `x` is in `W^-1 a^-1`. On this set
`f(x) = alpha(g, g pi(x))` as well, and different `x` have different `pi(x)`; both because `pi` is injective on `N^-1`. The same holds for `b`. So
`sum_v alpha(g, v) <= sum_v (alpha(g, v pi(a)) - alpha(g, v))^+ + sum_v (alpha(g, v pi(b)) - alpha(g, v))^+`.

Sum over `g` and use `(r - s)^+ = max(r, s) - s`. The left side is `|G| H(L)`. The right side is at most `|G| (H(L, aL) - H(L) + H(L, bL) - H(L))`. Divide by `|G|`. QED

### 7.3 A 4 x 4 grid

**Theorem.** The action of `SL_2(Z)` on the torus `T^2` is not weakly contained in the Bernoulli shift of `SL_2(Z)`.

*Proof.* Suppose it is, and let `P` be a finite measurable partition of `T^2`. Then there are functions `L_n` as in Lemma 2 such that the laws of `(L_n, aL_n)` and `(L_n, bL_n)`
converge to those of `(P, aP)` and `(P, bP)`: weak containment gives sets on the shift that imitate the cells of `P`; the element 1 in the finite set `F` makes them almost a partition; and each
measurable set is close to one that depends on finitely many rounded coordinates. As entropy is continuous, `3 H(P) <= H(P, aP) + H(P, bP)`.

Take for `P` the grid of 16 equal squares of side 1/4. Then `H(P) = log 16`. The matrix `a^-1` maps `(x, y)` to `(x - 2y, y)`. If the square of `(x, y)` is known, then `x - 2y` lies in an interval of
length 3/4 that starts at a multiple of 1/4. So only 3 squares are possible for `a^-1 (x, y)`, and the pair `(P, aP)` has at most 48 values. The same holds for `b`. Together

`3 log 16 = log 4096 <= 2 log 48 = log 2304`,

which is false. QED

![One square of the grid and its image under a^-1, which meets three squares](artifacts/ga-harvest/sl2z-torus-grid.svg)

For the grid of side 1/3 counting alone gives no contradiction: `3 log 9 = log 729 = 2 log 27`. The exact entropies still do, since the three squares have probabilities 1/4, 1/2, 1/4: `log 729 > log 648 = H(P, aP) + H(P, bP)`.
