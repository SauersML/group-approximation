---
rg: 2
id: finite-von-neumann-price-is-at-least-l1-filling-proof
kind: route
title: "Put copies of one finite pattern of phases at the points of a sparse random subset of the group, chosen equivariantly, and read the pattern as a twist of the crossed product"
target: finite-von-neumann-price-is-at-least-l1-filling
requires: []
---

Notation as in the claim. For a real function `φ` on the edges `(h,s)`, a word `v` and `h` in `G`, let `φ_v(h)` be the sum of `φ` along the path of `v` from `h`. An edge that is passed backwards counts with a minus sign. Let `m` be the greatest length of a word in `R`.

## Step 1. One pattern
There is `φ` with finite support, `|φ_r(h)| ≤ 1` for all `h` in `G` and `r` in `R`, and `φ_w(1) ≥ A > 0`.

*Proof.* This is the duality of filling norms (Step 3 of `matrix-price-in-mf-groups-is-at-least-l1-filling-proof`; it doesn't use that the group is MF). Here it is again. We may assume `A > 0`. Let `V` be the space of the functions `δφ(h,r) = φ_r(h)` with `φ` of finite support. It lies in `c_0(G x R)`. As `w = 1` in `G`, the cycle `c_w` is a finite sum of loops of relators, so `φ_w(1) = φ(c_w)` is a bounded linear functional of `δφ`. By Hahn-Banach its norm is the least norm of an `a` in `l^1(G x R)` with `Σ a(h,r) φ_r(h) = φ(c_w)` for all `φ` of finite support, that is, with `Σ a(h,r) (loop r at h) = c_w`. So the norm is `A_1(w) > A`. []

Fix `φ`, and multiply it by a number in `(0,1]` so that `φ_w(1) = A`. Let `V_0` be a finite subset of `G` that contains both ends of every edge with `φ ≠ 0`, and all points on the path of `w` from 1. So 1 is in `V_0`.

## Step 2. A sparse random set
Let `D` be the set of all `a'^-1 b a` other than 1, with `a, a'` in `V_0` and `b` in `G` of word length at most `m`. It is finite and `D = D^-1`.

Let `G` act essentially freely on a standard probability space `(Ω, μ)`, preserving `μ`. For infinite `G` a Bernoulli shift will do, for finite `G` the group itself with left multiplication.

There is a measurable `B` in `Ω` with `μ(B) > 0` and `B ∩ dB = ∅` for all `d` in `D`. *Proof.* Take a countable family of Borel sets that separates points and is closed under complements and finite intersections. For almost every `x` the points `dx`, `d` in `D`, are different from `x`, so some set `C` of the family contains `x` and no `dx`. So `Ω` is, up to measure 0, the union of the countably many sets `{x in C : dx not in C for all d in D}`, and one of them has positive measure. Call it `B`. If `y` were in `B ∩ dB`, then `y = dz` with `z` in `B`, and `dz` isn't in `C`, but `y` is. []

For `x` in `Ω` let `P(x) = { k in G : kx in B }`. If `k` and `k'` are different points of `P(x)`, then `k'k^-1` isn't in `D`: otherwise `k'x = (k'k^-1) kx` is in `B ∩ dB` with `d = k'k^-1`.

## Step 3. The random phases
Put

    ω_x(h,s) = Σ_(k in P(x)) φ(h k^-1, s).

*At most one term isn't 0.* If `φ(hk^-1,s)` and `φ(hk'^-1,s)` are both not 0, then `h` is in `V_0 k` and in `V_0 k'`, so `k'k^-1` is in `V_0^-1 V_0`, which lies in `D ∪ {1}`. So `k = k'`. Therefore `ω_x(h,s)` is a bounded measurable function of `x`.

*Equivariance.* `ω_(gx)(h,s) = ω_x(hg,s)`. Indeed `k` is in `P(gx)` if and only if `l = kg` is in `P(x)`, and `h k^-1 = hg l^-1`.

*Along relators.* For all `x`, `h` and `r` in `R` the sum of `ω_x` along the path of `r` from `h` has absolute value at most 1. Suppose that this path has an edge on which the term of `k` isn't 0 and an edge on which the term of `k'` isn't 0. The path is a loop of length at most `m`, so it has points `p h = a k` and `b p h = a' k'` with `a, a'` in `V_0` and `b` of length at most `m`. So `k'k^-1 = a'^-1 b a`, and `k = k'`. So only one `k` matters, and the sum is 0 or `φ_r(h k^-1)`.

*Along w.* Let `x` be in `B`. Then 1 is in `P(x)`. If a term of some `k` in `P(x)` isn't 0 on an edge of the path of `w` from 1, then `V_0 k` meets `V_0`, so `k` is in `V_0^-1 V_0`, hence `k = k·1^-1` is in `D ∪ {1}`, and `k = 1`. So the sum of `ω_x` along `w` from 1 is `φ_w(1) = A`.

## Step 4. The algebra
Let `M = L^∞(Ω) ⋊ G` with the canonical unitaries `λ_g`, `λ_g f λ_g^* = f ∘ g^-1`, and the trace `τ(Σ f_g λ_g) = ∫ f_1 dμ`. As the action preserves the probability measure `μ`, `τ` is a faithful normal tracial state. Put

    θ_s(x) = (π/A) ω_x(1,s),      D_s = e^(i θ_s) in L^∞(Ω),      u_s = λ_s D_s.

**Formula.** For every word `v` we have `v(u) = λ_v E_v`, where `E_v` in `L^∞(Ω)` is `E_v(x) = exp( i (π/A) (sum of ω_x along the path of v from 1) )`.

*Proof.* By induction on the length; the empty word is clear. Let `v = s v'`. Then `v(u) = λ_s D_s λ_(v') E_(v') = λ_(sv') (D_s ∘ v') E_(v')`, since `f λ_g = λ_g (f ∘ g)`. By equivariance `θ_s(v'x) = (π/A) ω_(v'x)(1,s) = (π/A) ω_x(v',s)`, and `(v',s)` is the edge by which the path of `s v'` goes on after the path of `v'`. Let `v = s^-1 v'`. Then `u_s^-1 = D_s^* λ_s^* = λ_s^* (D_s^* ∘ s^-1)`, so `v(u) = λ_v (D_s^* ∘ s^-1 v') E_(v')`, and `θ_s(s^-1 v' x) = (π/A) ω_x(s^-1 v', s)`. This belongs to the edge from `s^-1 v'` to `v'`, which the path passes backwards, and the sign is minus. []

## Step 5. End
1. For `r` in `R` we have `λ_r = 1`, so `r(u) = E_r`. By Step 3 its values are `e^(it)` with `|t| ≤ π/A`, and `|e^(it) - 1| ≤ |t|`.
2. As `w = 1` in `G`, `w(u) = E_w`. On `B` its value is `e^(iπ) = -1`. Let `p` be the indicator function of `B`; it isn't 0 because `μ(B) > 0`.
3. If `v` isn't 1 in `G`, then `τ(v(u)) = τ(λ_v E_v) = 0`, so `||v(u) - 1||^2 ≥ τ(|v(u) - 1|^2) = 2 - 2 Re τ(v(u)) = 2`. QED

**The corollary.** If `A_1(w_k) > π/e` for some `k`, take `A` with `π/e ≤ A < A_1(w_k)`. The unitaries of the theorem have relator errors at most `e` and `||w_k(u) - 1|| = 2`, a contradiction.
