---
rg: 2
id: no-quantitative-orbit-equivalence-for-free-products-proof
kind: route
title: "Conjugate one free factor inside the orbits of the other; a paradoxical decomposition shows that no inner change can repair it"
target: no-quantitative-orbit-equivalence-for-free-products
requires: []
---

## 0. Preparations

**The function `φ`.** Choose `0 = c_0 < c_1 < c_2 < ...` with increasing gaps and `φ >= n` on `[c_n, ∞)`, and let `ω` be the function that is linear between these points with `ω(c_n) = n`. It is concave, nondecreasing, unbounded, `ω(0) = 0` and `ω <= φ + 1`. So `ω(s + t) <= ω(s) + ω(t)` and `ω(Ct) <= C ω(t)` for `C >= 1`. If `∫ φ(|α|/C) < ∞`, then `∫ ω(|α|) < ∞`. Hence we may assume from now on that `φ` itself is concave with `φ(0) = 0`, and "`f` is `φ`-integrable" means `∫ φ(|f|) < ∞`.

**The group.** If `A` and `B` are both finite, the kernel of `A * B -> A × B` is a free group of rank `(|A| - 1)(|B| - 1) >= 2` and of finite index, and it is the free product of `Z` and a nontrivial free group. If `A` is infinite and `B` is finite, the kernel of `A * B -> B` has index `|B|` and is the free product of the `|B|` groups `b A b^(-1)`. So we may assume that `G` has a subgroup `G_0 = A * B` of finite index `d` with `A` and `B` infinite. `A` and `B` are finitely generated, as images of `G_0`. Let `|.|` be the word length of `G_0` for the union of a finite generating set of `A` and one of `B`.

Let `W_A` be the set of all elements of `G_0` whose normal form begins with a letter from `A`, and `W_B` the same for `B`. So `G_0` is the disjoint union of `{e}`, `W_A` and `W_B`. If `g` is in `W_B` and `s` is a generator, then `gs` is in `W_B` or `gs = e`. This gives (1), and (2) is clear:

**(1)** *If `w` is in `W_B` and `|κ| < |w|`, then `wκ` is in `W_B`. The same holds for `W_A`.*

**(2)** *For `a ≠ e` in `A` the set `a W_B` consists of elements of `W_A` with first letter `a`. So these sets are disjoint for different `a`. For `b ≠ e` in `B` the set `b W_A` is contained in `W_B`.*

**The action `σ`.** By Theorem 1.8 of Gaboriau (arXiv:0804.0358) there is a free ergodic action of `G_0` on a space `(X, μ)` such that every automorphism of its orbit relation `R` is *inner*: it has the form `x -> γ(x) x` with a measurable `γ: X -> G_0`. We write this action as `gx`.

## 1. The new actions

Fix 24 different elements `a_1, ..., a_24 ≠ e` of `A` and one element `b ≠ e` of `B`. Since the action is free, there is a set `D` of positive measure that is disjoint from its images under finitely many given elements `≠ e`. So we can choose `D` with

**(3)** *`D` and `bD` are disjoint; the 24 sets `a_i D` are pairwise disjoint; the 24 sets `a_i b D` are pairwise disjoint.*

**The transformation `t`.** Divide `D` into sets `D_1, D_2, ...` of positive measure, and choose `l_n` with `φ(l_n) μ(D_n) >= 1`. For each `a ≠ e` in `A` divide `X` into countably many measurable sets `X_(a,k)` that are disjoint from `a X_(a,k)`; this is possible since `A` acts freely. Run through all pairs `(a, k)` with `|a| >= l_n`, and at each step exchange `x` and `ax` for all `x` in `X_(a,k)` for which both points are in `D_n` and not yet used. Let `U` be the set of points of `D_n` that are never used. Two points of `U` in the same `A`-orbit differ by an element of length less than `l_n`. So `U` meets each `A`-orbit in finitely many points. Since `A` is infinite and acts freely with an invariant finite measure, `μ(U) = 0`. We get an involution `t_n` of `D_n` with `t_n(x) = τ(x) x`, `τ(x)` in `A`, `|τ(x)| >= l_n`. So `∫_(D_n) φ(|τ|) >= 1`.

For a set `M` of natural numbers let `t = t_M` be equal to `t_n` on `D_n` for `n` in `M`, and the identity elsewhere. We write `t(x) = τ(x) x`, with `τ(x) = e` where `t` is the identity. If `M` is infinite, then `∫ φ(|τ|) = ∞`.

**The action `ρ = ρ_M`.** Put `ρ_a x = ax` for `a` in `A`, and `ρ_b x = t b t^(-1) x` for `b` in `B`. This defines an action of the free product `G_0`, which preserves `μ`.

- *It has the same orbits.* `t` moves points inside their `A`-orbits. So `ρ_b x` is in the old orbit of `x`. Conversely the orbits of `ρ` contain the `A`-orbits, so with `x` they contain `tx`, then `ρ_b t x = t b x`, and then `bx`.
- *It is free.* An element `≠ e` of `A * B` is conjugate to an element of `A` or `B`, or to a product `a_1' b_1' ... a_n' b_n'` with all letters `≠ e`. The first two kinds have no fixed points. The product acts as `t s_1 b_1' ... s_n b_n' t^(-1)` with `s_i = t^(-1) a_i' t`. The map `s_i` sends `y` to a point `a y` with `a` in `A`, and `a ≠ e` since `a_i' t y ≠ t y`. So `s_1 b_1' ... s_n b_n'` sends `y` to `w y`, where `w` depends on `y` and is a product of the same shape. So `w ≠ e` and `w y ≠ y`.

## 2. The main estimate

**Proposition.** *Let `G_0` act on `(X, μ)`, preserving `μ`. Let `D` satisfy (3), and let `t(x) = τ(x)x` with `τ(x)` in `A` be an invertible transformation that preserves `μ`, with `τ = e` outside `D`. Let `γ: X -> G_0` be measurable, and `δ(y) = γ(ty) τ(y)`. Suppose that the functions*

    α_i(x) = γ(a_i x) a_i γ(x)^(-1)   (1 <= i <= 24),        α_b(y) = δ(by) b δ(y)^(-1)

*are `φ`-integrable. Then `γ`, `δ` and `τ` are `φ`-integrable.*

*Proof.* Let `L > 0`, `F = min(φ(|γ|), L)` and `H = min(φ(|δ|), L)`. Outside `D` we have `γ = δ` and `F = H`. Put

    h_i = φ(|α_i|) + φ(|a_i|),     h_b = φ(|α_b|) + φ(|b|),     E = ∫ h_1 + ... + ∫ h_24 + ∫ h_b < ∞.

`E` does not depend on `L`. From `γ(a_i x) = α_i(x) γ(x) a_i^(-1)` we get `|F(a_i x) - F(x)| <= h_i(x)`. In the same way `|H(by) - H(y)| <= h_b(y)`. So for every set `Y`

    ∫_Y F <= ∫_(a_i Y) F + ∫ h_i,          ∫_Y H <= ∫_(bY) H + ∫ h_b.                              (4)

*Few points are in `D`, also when we count with `F` and `H`.* Let `P = ∫ F <= L`. By (4) and (3), `24 ∫_D F <= Σ ∫_(a_i D) F + E <= P + E`, and likewise `24 ∫_(bD) F <= P + E`. Since `H = F` on `bD`, also `∫_D H <= ∫_(bD) F + E`. Together

    ∫_D (F + H)  <=  U := P/12 + 3E.

*Beginnings of words.* Let `P_A` be the integral of `F` over the set where `γ(x)^(-1)` is in `W_A`, and `P_B` the same for `W_B`. Where `γ(x) = e`, `F = 0`. So `P = P_A + P_B`. Let `Q_A`, `Q_B` be the same integrals for `δ` and `H`. Then `|P_A - Q_A| <= U` and `|P_B - Q_B| <= U`.

Let `i` be 1 or 2, and let `γ(x)^(-1)` be in `W_B`. If `|α_i(x)| >= |γ(x)|`, then `F(x) <= h_i(x)`. If `|α_i(x)| < |γ(x)|`, then by (1) and (2)

    γ(a_i x)^(-1) = a_i · γ(x)^(-1) α_i(x)^(-1)     is in     a_i W_B.

So by (4) `P_B <= ∫ F over {γ^(-1) in a_i W_B} + 2 ∫ h_i`. The sets `a_1 W_B`, `a_2 W_B` are disjoint parts of `W_A`. The sum over `i = 1, 2` gives the first inequality; the second one comes in the same way from `b`, `δ` and `b W_A ⊂ W_B`:

    2 P_B <= P_A + 2E,          Q_A <= Q_B + 2E.

Hence `P_A <= P_B + 2E + 2U`, then `P_B <= 4E + 2U`, then `P_A <= 6E + 4U`, and `P <= 10 E + 6U = 28 E + P/2`. So `P <= 56 E` for every `L`, and `∫ φ(|γ|) <= 56 E`. Then `∫ H <= P + ∫_D H <= P + U` is bounded too, so `δ` is `φ`-integrable. Finally `τ(y) = γ(ty)^(-1) δ(y)`, and `t` preserves `μ`. ∎

## 3. The end of the proof

**The actions of `G`.** Let `r_0 = e, r_1, ..., r_(d-1)` represent the cosets `r G_0`, and let `X^ = X × {0, ..., d-1}`. An action of `G_0` on `X` induces an action of `G` on `X^`: if `g r_i = r_j g_0` with `g_0` in `G_0`, then `g (x, i) = (g_0 x, j)`. If the first action is free, ergodic and preserves `μ`, the induced one is free, ergodic and preserves the product measure. Two points `(x, i)`, `(y, j)` are in one orbit if and only if `x` and `y` are. So the actions `σ^`, `ρ^_M` that are induced by `σ`, `ρ_M` all have the same orbits. Let `R^` be this orbit relation. We identify `X` with `X × {0}`; on this set an element of `G_0` acts as before.

*Every automorphism `θ` of `R^` is inner.* The set `θ(X)` has the same measure as `X`, and `R^` is ergodic. So there is an inner `ι` with `ι θ(X) = X`. The restriction of `ι θ` to `X` is an automorphism of `R`, so it is inner. Hence `θ(x)` and `x` are in one orbit for `x` in `X`; every orbit meets `X`, so this holds for all points.

**No integrable cocycle.** Let `M` and `N` be two sets of natural numbers with infinite symmetric difference. We show that there is no orbit equivalence `θ` from `ρ^_N` to `ρ^_M` with a `φ`-integrable cocycle `α` (the first one). As `M` and `N` can be exchanged, and the second cocycle of `θ` is the first one of `θ^(-1)`, this gives the claim for both cocycles. There are continuum many sets with pairwise infinite symmetric differences, and we may take the empty set, that is `σ^`, as one of them.

Write `gx` for the action `ρ_M` of `G_0`, and `t` for `t_N t_M = t_(N Δ M)`. The involutions `t_M`, `t_N` commute, and `t_N` conjugates `σ_b` to `ρ_N`, so

    (ρ_N)_a = a     for a in A,          (ρ_N)_b = t b t^(-1)     for b in B.

(3) holds for the action `ρ_M` too: `t_M` is the identity outside `D` and maps `D` to itself, so `t_M b t_M^(-1) D = t_M b D = bD`. (Here `b` on the right is the old action, for the fixed element `b` of (3).) And `∫ φ(|τ|) = ∞` for this `t`.

Suppose that `θ` is given. It is an automorphism of `R^`, so `θ(x) = γ(x) x` with a measurable `γ` with values in `G`, where `G` acts by `ρ^_M`. For `x` in `X` and `a` in `A`

    θ(ax) = γ(ax) a γ(x)^(-1) θ(x),     so     α(a, x) = γ(ax) a γ(x)^(-1).

For `b` in `B` and `x = ty`, `y` in `X`, we have `(ρ_N)_b x = t b y`. With `δ(y) = γ(ty) τ(y)` this gives `θ(ty) = δ(y) y` and `θ(tby) = δ(by) by`. So

    α(b, ty) = δ(by) b δ(y)^(-1).

Write `γ(x) = r(x) γ_0(x)`, where `r(x)` is one of the `r_i` and `γ_0(x)` is in `G_0`. Then `δ(y) = r(ty) δ_0(y)` with `δ_0(y) = γ_0(ty) τ(y)`, and

    γ_0(ax) a γ_0(x)^(-1) = r(ax)^(-1) α(a,x) r(x),          δ_0(by) b δ_0(y)^(-1) = r(tby)^(-1) α(b,ty) r(ty).

`G_0` has finite index in `G`, so its word length is at most a constant times that of `G`. Hence the left sides are `φ`-integrable, since `α` is. The Proposition for `γ_0`, `δ_0` says that `τ` is `φ`-integrable. This is a contradiction. ∎

## Remarks

1. The set `D` and the action `σ` do not depend on `φ`. Only the lengths `l_n` do.
2. In the Proposition nothing is assumed about the action: no ergodicity, no spectral gap. The gap is in the group `A * B`, near infinity. This must be so: in a group with an infinite centre, elements `γ(x)` of the centre may be as large as one likes and change nothing.
3. That `x -> γ(x)x` is invertible is not used.
