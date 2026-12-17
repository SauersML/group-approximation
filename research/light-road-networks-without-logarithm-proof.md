---
rg: 2
id: light-road-networks-without-logarithm-proof
kind: route
title: "In a crowded place count road boxes twice, once by directions and once by pairs; then each piece of the tree pays at boundedly many scales only"
target: light-road-networks-without-logarithm
requires: [light-road-networks-in-every-dimension]
---

`d ≥ 3` is fixed. This page changes one step of `light-road-networks-in-every-dimension-proof` (below: **[L]**) and nothing else. So it rests on that proof, not only on its result. The network is the same. Only the cost of the crowded places is counted better, and the logarithm goes away.

## 0. What is taken from [L]

Notation of [L]: `θ = √ε`; nets `N_j`; `D = 2^j`; places `q ∈ N_j`; pairs `(a,b)` of class `j` with `a, b ∈ B(q,4D)` for `q = q(a,b)` and `D ≤ |ab| < 2D`; `M` is the length of a minimum spanning tree `Γ` of `P`. For `0 ≤ i ≤ I`

`φ_i = θ 2^(i/4)` (so `φ_i < 2^(1/4)`), `h_i = c_1 2^(-i) D`, `s_i = φ_i h_i`.

`V_i` is a maximal set of unit vectors with mutual angles at least `φ_i`, so `|V_i| ≤ C φ_i^(-(d-1))`. `𝒯_i(w)` is a tiling by boxes with `d-1` sides `s_i` across `w` and one side `h_i` along `w`. For a pair, `w_i ∈ V_i` has angle at most `φ_i` to `b-a`. `X_i(q)` is the number of `(w,τ)`, `w ∈ V_i`, `τ ∈ 𝒯_i(w)`, such that for some pair with `q(a,b) = q` we have `w = w_i` and `a ∈ τ` or `b ∈ τ`. The integer `l = l(i)` is the largest with `2^(l+1) ≤ s_i`, and `k_i = j - l(i)`, which does not depend on `j`. For small `c_1`, `k_i ≥ 3`. `n_l(q) = |N_l ∩ B(q,16D)|`, and `q` is *crowded at depth `k`* if `n_(j-k)(q) 2^(j-k) > C_0 D`. `S_j` is the smallest length of a connected compact set that contains `N_j`; it decreases in `j` and is at most `M`. The constant `C_0 = C_0(d)` comes from [L]; we take it larger if Lemma A below needs it. In [L] this changes only other constants.

[L] shows: `|𝒜(q)| ≤ C Σ_i h_i X_i(q) + Cε^2 D n_(j-m)(q)`; the terms `h_i X_i(q)` for which `q` is not crowded at depth `k_i`, the terms with `n_(j-m)`, and everything else add up to at most `C θ^(-d) M`. (For the terms with `n_(j-m)`: if `q` is crowded at depth `m`, Lemma 2 of [L] gives at most `C ε log(1/ε) M` in total.) The logarithm comes only from the terms `h_i X_i(q)` with `q` crowded at depth `k_i`. So the theorem follows from

**Proposition.** For each `i`: `Σ h_i X_i(q) ≤ C (1+i) φ_i^(-d) M`, where the sum is over all classes `j` and all `q ∈ N_j` that are crowded at depth `k_i`.

Indeed `Σ_i (1+i) φ_i^(-d) = θ^(-d) Σ_i (1+i) 2^(-id/4) ≤ C θ^(-d)`.

From now on `i` is fixed. We write `φ, h, s, l, k` for `φ_i, h_i, s_i, l(i), k_i`, and `h_j, s_j` if the class matters. Note `D/s = 2^i/(c_1 φ)` and `2^(l+1) ≤ s < 2^(l+2)`. "Crowded" means crowded at depth `k`. Put `T_0 = φ^(-(d-1))`.

**Windows.** Let `J` run through the multiples of `k`. The *window* of `J` is `J-k < j ≤ J`. Let `G = G_J` be a shortest connected set that contains `N_(J-2k)`, a finite tree of segments of length `S_(J-2k)`, and `μ` its length measure. For `j` in the window, `N_l = N_(j-k) ⊂ N_(J-2k) ⊂ G`. For `j' < j` in the same window, `2^(j') ≥ 2^(l+1) > s_j/2`.  (1)

Let `E_J` be the union of `G ∩ B(q,6·2^j)` over all `j` in the window and all crowded `q ∈ N_j`.

## 1. Crowded parts can be cut out

**Lemma A.** `μ(E_J) ≤ C (S_(J-2k) - S_(J+6))`. Hence `Σ_J μ(E_J) ≤ C M`.

*Proof.* Let `x ∈ E_J`, with `q` and `j`. The open balls of radius `2^(l-1)` around the points of `N_l ∩ B(q,16D)` are disjoint, they lie in `B(x,23D)`, and each has `μ`-measure at least `2^(l-1)`, since `G` is connected, contains the centre and leaves the ball (crowded places have `n_l(q) ≥ 2`). So `μ(B(x,23D)) ≥ C_0 D/2`. The Claim in the proof of Lemma 2 of [L], used between the radii `23D` and `24D`, gives for large `C_0` a radius `t_x` in this range and a connected compact set `Y_x` in the closed ball `B(x,t_x)`, which contains `G ∩ ∂B(x,t_x)` and the at most one point of `N_(J+6)` in the ball (its points have distances at least `64D`), with `|Y_x| ≤ μ(B(x,t_x))/2`.

By Besicovitch's covering theorem `E_J` is covered by closed balls `B(x,t_x)` that form at most `C` families of disjoint balls. One family `F` has total measure at least `μ(E_J)/C`; it is finite, as the radii are bounded below and the centres lie in a bounded set. If `G` lies in one of these balls, then `N_(J+6)` has only one point, `S_(J+6) = 0`, and the statement is clear. If not, replace `G ∩ B(x,t_x)` by `Y_x` for the balls of `F`, one after the other. The set stays connected each time, because each part of it outside the ball reaches the sphere, and `Y_x` contains all its points there. At the end it contains `N_(J+6)` and is shorter by at least `μ(E_J)/(2C)`.

For the second statement: a step `S_t - S_(t+1)` occurs for those `J ∈ kZ` with `t-5 ≤ J ≤ t+2k`, and these are at most `5` because `k ≥ 3`. ∎

## 2. Two counts of the boxes

Let `q ∈ N_j` be crowded, `Y = N_l ∩ B(q,5D)`. Each end point of a pair with place `q` is within `2^(l+1) ≤ s` of a point of `Y`. Take the grids of half-open cubes of sides `2^α s`, `0 ≤ α ≤ α_max`, each grid refining the next, where `α_max ≥ 0` is the largest integer with `2^(α_max) s ≤ 2h`.

**Lemma B.** There are weights `p(y) ∈ [0,1]`, `y ∈ Y`, and disjoint cubes `R_1, R_2, ...` of these grids with sides `r_κ = 2^(α_κ) s`, which cover `Y`, such that

* `Σ_(y ∈ R) p(y) ≤ 2^(α(d-1))` for every cube `R` of side `2^α s`, `0 ≤ α ≤ α_max`;
* `T := Σ_y p(y) = Σ_κ (r_κ/s)^(d-1)`.

*Proof* (Frostman's). Start with weight `1` on one point of `Y` in each cube of side `s` that meets `Y`, and `0` elsewhere. For `α = 1, ..., α_max` one after the other: in each cube of side `2^α s` whose weight is above `2^(α(d-1))`, multiply all weights by the factor that makes it equal. The first property holds at the end, since weights only go down. Call a cube *full* if it has weight exactly `2^(α(d-1))` after step `α`; the cubes of side `s` that meet `Y` are full at the start. For `y ∈ Y` take the largest full cube that contains `y`. No larger cube around it was changed later, or that one would be full. So it still has weight `2^(α(d-1))`. These largest full cubes are disjoint or equal, and they cover `Y`. ∎

**Lemma C.** `X_i(q) ≤ C T_0 T` and `X_i(q) ≤ C T^2`.

*Proof.* Each end point lies in some `3R_κ` (the cube of three times the side with the same centre). Its side is at most `6h`.

*First bound.* For each of the at most `C T_0` directions `w`, at most `C (r_κ/s)^(d-1)` boxes of `𝒯_i(w)` meet `3R_κ`.

*Second bound.* If `φ > 1/10`, then `|V_i| ≤ C` and `T ≥ 1`, and the first bound is enough. Let `φ ≤ 1/10`. We count the `(w,τ)` that come from pairs with `a ∈ 3R_κ`, `b ∈ 3R_λ` and `a ∈ τ`; the count for `b ∈ τ` is the same with the roles exchanged. Let `z, z'` be the centres of `R_κ, R_λ`. For small `c_1` we have `|zz'| ≥ D/2`, and `b-a` has angle at most `1/10` to `e = z'-z`. So `w` has angle at most `1/5` to `e`. Let `H` be the hyperplane through `z` orthogonal to `e`. The line through `a` with direction `w` meets `H` in a point `g` with `|ga| ≤ C r_κ` and `|gz| ≤ C r_κ`. Divide `H ∩ B(z,Cr_κ)` into at most `C (r_κ/s)^(d-1)` cells of diameter at most `s`, each with a marked point. Let `g*` be the marked point of the cell of `g`.

*Given `g*`, there are at most `C (r_λ/s)^(d-1)` choices for `w`.* We have `b - g* = (b-a) + (a-g) + (g-g*)`. Here `b-a` is `|ab|w` up to an error `φ|ab|`, `a-g` is a multiple of `w` of length at most `Cr_κ ≤ Ch ≤ D/10`, and `|g-g*| ≤ s ≤ φD`. So `w` has angle at most `Cφ` to `b-g*`, and `b-g*` has angle at most `C r_λ/D` to the fixed vector `z'-g*`. The number of `w ∈ V_i` within `C(φ + r_λ/D)` of a fixed direction is at most `C (1 + r_λ/(φD))^(d-1) ≤ C (r_λ/s)^(d-1)`, because `s = φh ≤ φD` and `r_λ ≥ s`.

*Given `g*` and `w`, there are at most `C` choices for `τ`,* since `a` is within `s` of the line through `g*` with direction `w` and lies in `3R_κ`, whose diameter is at most `Ch`.

Summing over `κ` and `λ` gives `C (Σ_κ (r_κ/s)^(d-1))^2 = C T^2`. ∎

So for crowded `q`, as `h = s/φ`,

`h X_i(q) ≤ C h T_0 T · min(1, T/T_0) = C φ^(-d) · sT · min(1, T/T_0)`.  (2)

We say that `q` is of *type* `u = 0, 1, 2, ...` if `2^(-u-1) < min(1, T/T_0) ≤ 2^(-u)`.

## 3. Each piece of the tree pays at few scales

For crowded `q` let `f_q` be the function on `G` that is `p(y) 2^(l-1)/μ(B(y,2^(l-1)))` on the open ball `B(y,2^(l-1))`, `y ∈ Y`, and `0` elsewhere. These balls are disjoint and have measure at least `2^(l-1)`. So `0 ≤ f_q ≤ 1`, `f_q` lives on `G ∩ B(q,6D) ⊂ E_J`, and

`∫ f_q dμ = 2^(l-1) T`, which lies between `sT/8` and `sT/4`.  (3)

At most `C_2 = 13^d` of the places of one class have `x ∈ B(q,6D)`.

**Lemma D.** For each window and each type `u`: `Σ ∫ f_q dμ ≤ C (1+i+u) μ(E_J)`, where the sum is over all crowded `q` of type `u` with class in the window.

*Proof.* Let `F_j = C_2^(-1) Σ f_q`, over the crowded `q ∈ N_j` of type `u`. So `0 ≤ F_j ≤ 1`.

*Higher classes put little weight near a place of a lower class.* Let `q'` be crowded of type `u` and class `j'`, `D' = 2^(j')`, `s' = s_(j')`. Let `j > j'` be in the window with `D' ≤ h_j`. For `q ∈ N_j`, by (1), `∫_(B(q',6D')) f_q dμ ≤ 2^(l-1) Σ p_q(y)` over `y ∈ Y(q)` with `|yq'| ≤ 7D'`. By (1) there is `α ≥ 0` with `D' ≤ 2^α s_j ≤ 2D' ≤ 2h_j`. At most `C` cubes of side `2^α s_j` meet `B(q',7D')`, so by Lemma B this is at most `C s_j (D'/s_j)^(d-1)`. Only `C` places `q ∈ N_j` matter. With `s_j = 2^(j-j') s'` we get

`∫_(B(q',6D')) F_j dμ ≤ C s' (D'/s')^(d-1) 2^(-(d-2)(j-j')) ≤ C 2^(i(d-1)) 2^(-(d-2)(j-j')) s' T_0`.  (4)

On the other hand `∫ f_(q') dμ ≥ s'T/8 ≥ 2^(-u-4) s' T_0`. **Here `d ≥ 3` is used:** the right side of (4) is summable in `j`. So there is a number `b ≤ C (1+i+u)` such that `j - j' ≥ b` implies `D' ≤ h_j`, and

`Σ_(j ≥ j'+b, j in the window) ∫_(B(q',6D')) F_j dμ ≤ ½ ∫ f_(q') dμ`.  (5)

*Paying from the top.* Take the classes `j` of the window in one residue class modulo `b`, and go through them from the largest to the smallest. Put `g_j = F_j · (1 - Σ g_(j''))`, where the sum is over the `j''` already treated. Then `0 ≤ g_j ≤ F_j`, and the sum of all `g_j` stays at most `1`. By (5), for each `q'` of class `j'`

`∫ f_(q') (1 - Σ g_(j'')) dμ ≥ ∫ f_(q') dμ - Σ ∫_(B(q',6D')) F_(j'') dμ ≥ ½ ∫ f_(q') dμ`.

Summing over `q'` gives `∫ g_(j') dμ ≥ (2C_2)^(-1) Σ_(q') ∫ f_(q') dμ`. Summing over `j'`, the sum of all `∫ f_q dμ` in this residue class is at most `2C_2 ∫ Σ_j g_j dμ ≤ 2C_2 μ(E_J)`. There are `b` residue classes. ∎

**Proof of the Proposition.** By (2), (3) and Lemma D, one window contributes at most

`C φ^(-d) Σ_u 2^(-u) (1+i+u) μ(E_J) ≤ C (1+i) φ^(-d) μ(E_J)`.

Sum over the windows with Lemma A. ∎

## 4. Result

With the Proposition, formula (4) of [L] becomes: the crowded terms of all places and all depths cost at most `C θ^(-d) M`. So section 5 of [L] gives a network of stretch at most `1+Cε` and length at most `C ε^(-d/2) M`. ∎

**Why it works.** Let `K = θ^(-(d-1))` be the number of directions. A place needs the full `K^2` roads only if its points fill, seen from most directions, about `K` strips, *and* if from most points one sees points in about `K` directions. The first says that the points are spread like a set of dimension `d-1`. So a ball that is `2^b` times smaller has only the fraction `2^(-b(d-1))` of the weight, but it would need the fraction `2^(-b)` to be full itself. As `d-1 > 1`, one and the same piece of the tree cannot be needed fully at two very different scales. In the plane `d-1 = 1` and this argument says nothing.
