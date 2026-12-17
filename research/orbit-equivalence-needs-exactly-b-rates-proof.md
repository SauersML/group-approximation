---
rg: 2
id: orbit-equivalence-needs-exactly-b-rates-proof
kind: route
title: "All free actions of an amenable group have exact dyadic tilings with the same bounds; then match them at the scales where the rate stands still"
target: orbit-equivalence-needs-exactly-b-rates
requires:
  - no-rate-for-nested-finite-equivalence-relations
  - uniqueness-theorems-without-a-rate
---

`B(r)` is the ball in `Γ`, `|A|` the number of elements. Sets of measure 0 are ignored. `E_n` is the standard hierarchy of `no-rate-for-nested-finite-equivalence-relations`, and Theorem C is that of `uniqueness-theorems-without-a-rate`.

## 1. Lemma 1

**Input.** For `δ > 0` and `r` there is an `R = R(δ, r)`, which depends only on `Γ`, such that for every free action that preserves a probability measure there is a measurable equivalence relation `D`, contained in the orbit relation, with `[x]_D ⊂ B(R) x` for all `x` and `μ{x : B(r) x is not contained in [x]_D} <= δ`. This follows from the quasi-tilings of Ornstein and Weiss (1987) by finitely many shapes, which depend only on `Γ`, `δ` and `r`: make the tiles disjoint, and let the remaining points be classes of their own. It also follows from hyperfiniteness alone:

*Proof.* For `g != 1` in `Γ` the graph with the edges `{x, gx}` has degree at most 2, so it has a measurable colouring `c_g` with three colours. Let `Y` be the set of all `y` in `{0,1,2}^((Γ∖1) × Γ)` with `y(g,gh) != y(g,h)` for all `g, h`. It is compact, and `Γ` acts on it by `(ky)(g,h) = y(g,hk)`. This action is free, since `ky = y` would give `y(k,k) = y(k,1)`. The map `x -> (c_g(hx))_(g,h)` sends every free action to `Y` and commutes with the actions. Suppose that no `R` works for `δ` and `r`. For each `R` take an action without such a `D`, and let `ν` be a weak limit of the images of their measures. The action on `(Y, ν)` is hyperfinite (Ornstein and Weiss 1980). So it has a relation `D` as wanted, with some radius `R_0` and with `δ/4` in place of `δ`. For `g` in `B(R_0)` replace the set `{y : gy D y}` by a clopen set `V_g` that differs from it very little; let `P(y)` be the set of all `g` with `y` in `V_g`. If `1` is in `P(y)` and `P(gy) g = P(y)` for all `g` in `P(y)`, let `P(y) y` be the class of `y`; otherwise let `y` be a class of its own. This is an equivalence relation with classes in balls of radius `R_0`. The set of all `y` for which `B(r) y` is not contained in the class of `y` is clopen, and its `ν`-measure is less than `δ/2` if the `V_g` were chosen well. So its measure is less than `δ` for the image of one of the actions with `R >= R_0`. Pulled back, the relation contradicts the choice of this action. ∎

Let `δ_j = 2^(-j)`. We choose numbers `0 = n_0 < n_1 < ...` and `0 = r_0 < r_1 < ...` that depend only on `Γ`, and for a given action `T` sets `𝒞_j` of disjoint *blocks*. A block of `𝒞_j` is a set of `2^(n_j)` points of one orbit, numbered by `{0,1}^(n_j)`, and contained in `B(r_j) x` for each of its points `x`. Let `A_j` be the union of the blocks of `𝒞_j`. We want `μ(A_j) >= 1 - δ_j`. The blocks of `𝒞_0` are the points.

**The step.** Let `𝒞_j` be given and `δ = δ_j`. Let `D` be as above for `δ` and `r_j + 1`, with classes in balls of radius `R_1`. Let `q >= 2` be a power of 2 with `q >= |B(R_1)|/δ`, and `2^(n_(j+1)) = q 2^(n_j)`. Let `D_1` be as above for a small `δ'` and a large `ρ`. Choose a point in each `D`-class, and let `D'` be the relation that unites all `D`-classes whose chosen points are `D_1`-equivalent. The classes of `D'` are contained in balls `B(R_2) x`. If `B(ρ) x ⊂ [x]_(D_1)`, then `[x]_(D')` contains `B(ρ - R_1) x`. So for given `L` we can choose `ρ` and `δ'` such that `[x]_(D')` has at least `L` points outside a set of measure `δ'`.

Choose a point `p(C)` in each block `C` of `𝒞_j`. For a class `Q` of `D'` make a list of blocks: first all `C` with `p(C)` in `Q`, such that those with `p(C)` in the same `D`-class stand together; then *filling blocks* of `2^(n_j)` points each, made from the points of `Q` outside `A_j`, as many as possible, with any numbering. Cut the list into groups of `q` consecutive blocks. The unions of the groups are the blocks of `𝒞_(j+1)`. The number of a point in its block of `𝒞_(j+1)` begins with its number in the block of the list; the other digits give the place of that block in the group. All this can be done measurably. The blocks of `𝒞_(j+1)` lie in balls of radius `r_(j+1) = 2r_j + R_2`. In each list fewer than `q` blocks remain, and fewer than `2^(n_j)` points of `Q` outside `A_j`. Charge every point outside `A_(j+1)` to the class `Q` in whose list its block stands, or in which it was left over. So each `Q` is charged with at most `2 · 2^(n_(j+1))` points. Some of them may lie outside `Q`; but the charge of `Q` can be spread evenly over the points of `Q` without a change of the total measure (mass transport). So

    μ(complement of A_(j+1))  <=  ∫ 2 · 2^(n_(j+1)) / |[x]_(D')| dμ  <=  2 · 2^(n_(j+1)) (1/L + δ')  <=  δ_(j+1),

if `L` and `δ'` were chosen well. All numbers depend only on `Γ`.

**Neighbours.** *For `s` in `Σ` the set of all `x` such that `x` and `T_s x` do not lie in one block of `𝒞_(j+1)` has measure at most `5δ_j`.* In fact outside a set of measure `2δ_j` the points `x` and `T_s x` lie in blocks `C`, `C'` of `𝒞_j`. Then `p(C)` and `p(C')` are in `B(r_j + 1) x`. So outside a further set of measure `δ_j` they lie in one `D`-class. The blocks `C` with `p(C)` in one `D`-class are at most `|B(R_1)|` many. A list of `m` blocks has at most `m/q` cuts, with the one before the remaining blocks, and all blocks have the same number of points. A cut separates the blocks of at most one `D`-class; so this happens for at most the fraction `|B(R_1)|/q <= δ_j` of the blocks of a list, hence for a set of points of measure at most `δ_j`. If it does not happen, then `C` and `C'` are in one group or both remain. The latter has measure at most `δ_(j+1)`. The sum is at most `5δ_j`.

**The hierarchy.** Almost every `x` is in `A_j` for all large `j`. If `x` is in `A_j` for all `j >= i`, then its blocks `C_i(x) ⊂ C_(i+1)(x) ⊂ ...` increase, so every point of `C_i(x)` is in all `A_j`, `j >= i`, too, and the numbers of such a point extend each other. Let `x F_n x'` if for all large `j` the points `x, x'` lie in one block of `𝒞_j` and their numbers agree from the digit `n` on. For `n <= n_i` the class `[x]_(F_n)` is the set of the `2^n` points of `C_i(x)` whose number agrees with that of `x` from the digit `n` on. So `𝓕` is a dyadic hierarchy, and `[x]_(F_n) = C_i(x)` for `n = n_i`. Since `5δ_j` is summable, `x` and `T_s x` are in one block for all large `j`, so `F_∞` is the orbit relation of `T`.

**The bounds.** Let `n_(j+1) <= n < n_(j+2)`. The set of `x` that are not in all `A_i`, `i >= j + 2`, has measure at most `2δ_(j+2)`. So `T_s x` is outside `[x]_(F_n)`, which contains `[x]_F` for `F = F_(n_(j+1))`, with probability at most `5δ_j + 2δ_(j+2) <= 6δ_j`. And `[x]_(F_n) ⊂ C_(j+2)(x) ⊂ B(r_(j+2)) x` outside a set of measure `2δ_(j+2)`. So `ε(n) = 6δ_j` and `r(n) = r_(j+2)` are as claimed; for `n < n_1` let `ε(n) = 6` and `r(n) = r_1`. ∎

We may take `ε` nonincreasing and positive, and make `r` strictly increasing by enlarging it.

## 2. At most `𝔟`

Let `g_0` be a strictly increasing function with `g_0(n) > n` and `ε(m) <= 4^(-n-1)` for all `m >= g_0(n)`. Let `g_α`, `α < 𝔟`, be strictly increasing functions that are not bounded by one function. Replace each `g_α` by `max(g_α, g_0)`; the family stays unbounded. Let `u_0 = 0`, `u_(k+1) = g_α(u_k)`, and `U_α = {u_0, u_1, ...}`. Then `u_k >= k` and `ε(u_k) <= 4^(-k)` for `k >= 1`. Let

    φ_α(t) = ε(u_k)^(-1/2)   for r(u_k) < t <= r(u_(k+1)), k >= 1,        φ_α(t) = 0   for t <= r(u_1).

`φ_α` is nondecreasing and unbounded.

Let `T` and `T'` be free ergodic actions, on `Ω` and `Ω'`, with hierarchies `𝓕` and `𝓕'` from Lemma 1. Let `z` be a nondecreasing function that is at least as large as the two functions which Theorem C gives for `𝓕` and `𝓕'`. Some `α` satisfies `g_α(n) >= z(z(n))` for infinitely many `n`. As in the proof of Use 1 (c), `U_α` has infinitely many consecutive elements `b < c` with `c >= z(b)`. By Theorem C there are isomorphisms from `Ω` and from `Ω'` to `{0,1}^ℕ` that map `F_n`, and `F'_n`, to `E_n` for all `n` in `U_α`. Together they give an isomorphism `θ: Ω -> Ω'` with `θ(F_n) = F'_n` for all `n` in `U_α`. So it is an orbit equivalence.

Let `n` be in `U_α` and `s` in `Σ`. If `T_s x` is in `[x]_(F_n)`, and `[θx]_(F'_n) ⊂ B(r(n)) θx` for `T'`, then `θ(T_s x)` is in `B(r(n)) θx`, that is, `|α(s,x)| <= r(n)`. So `μ(|α(s, .)| > r(n)) <= 2ε(n)`, and

    ∫ φ_α(|α(s, .)|) dμ  <=  Σ_(k >= 1) ε(u_k)^(-1/2) μ(|α(s, .)| > r(u_k))  <=  2 Σ_(k >= 1) ε(u_k)^(1/2)  <=  2.

The other cocycle is the same with `T` and `T'` exchanged. For a product of `m` generators use `φ((t_1 + ... + t_m)/m) <= φ(t_1) + ... + φ(t_m)`. So `κ_Γ <= 𝔟`. ∎

## 3. At least `𝔟`

Suppose that fewer than `𝔟` functions `φ_β` suffice. Let `g_β(n)` be the least integer `t >= 0` with `φ_β(t) >= n`. There is a strictly increasing `g` with `g_β(n) <= g(n)` for all `β` and all `n >= n(β)`. Let `φ(t)` be the largest `n` with `g(n) <= t`, and 0 if there is none. `φ` is nondecreasing and unbounded. If `n = φ(t) >= n(β)`, then `g_β(n) <= g(n) <= t`, so `φ_β(t) >= n = φ(t)`. So `φ <= φ_β + n(β)`, and any two free ergodic actions would be `φ`-integrably orbit equivalent. By the theorem for actions in `no-rate-for-nested-finite-equivalence-relations` they are not. ∎
