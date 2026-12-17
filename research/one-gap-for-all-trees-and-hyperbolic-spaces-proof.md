---
rg: 2
id: one-gap-for-all-trees-and-hyperbolic-spaces-proof
kind: route
title: "The points in the middle of a measure lie along a line; if the group hardly moves the measure, its generators act on them like isometries of the line, and the relators do the rest"
target: one-gap-for-all-trees-and-hyperbolic-spaces
requires: []
---

The notation is that of the claim. `(x|y)_w = (d(x,w) + d(y,w) - d(x,y))/2`. We use all the time that `(x|w)_y + (y|w)_x = d(x,y)`, and `(x|y)_w <= d(x,w)`.

## 0. The relators

Let `Isom(R)` be the group of the maps `t -> χt + x` with `χ = 1` or `-1`.

*If `K` has no map onto `Z` or `D_∞`, every homomorphism from `K` to `Isom(R)` has a common fixed point.* Let `G` be the image and `T` the subgroup of the translations in `G`. It has index at most 2, so it is finitely generated and free abelian. If `T = 1`, then `G` has at most two elements and fixes a point. Let `T ≠ 1`. If `G = T`, it maps onto `Z`. If not, a reflection `σ` in `G` inverts all elements of `T`. So the kernel of any map from `T` onto `Z` is normal in `G`, and `G` maps onto `D_∞`. Both are excluded.

For signs `χ(s)` and real numbers `x_s`, `s` in `S`, let `φ(s)` be the map `t -> χ(s)t + x_s`. For a word `r = s_1 ... s_n` let `φ(r)` be the composition, `χ(r)` its sign, and `x(r)` its translation part, so `φ(r)(t) = χ(r)t + x(r)`. For fixed signs `x(r)` is linear in `(x_s)`.

Relators are words in the letters `S` that are 1 in `K`; so `s s^-1` may be one of them. *There are finitely many relators `r_1, ..., r_m` of `K` and a number `κ` such that:*

- *if signs `χ(s)` satisfy `χ(r_j) = 1` for all `j`, they define a homomorphism from `K` to `{1, -1}`;*
- *for these signs and all real `(x_s)` there is a real number `a` with*

      max_s |φ(s)a - a|  <=  κ max_j |x(r_j)|.                                              (1)

*Proof.* There are finitely many choices of signs. For each one that does not define a homomorphism take a relator that shows it. For each of the others consider all vectors `(x_s)` with `x(r) = 0` for all relators `r`. They define homomorphisms to `Isom(R)`, so they have a common fixed point `a`, and `x_s = (1 - χ(s))a`. So the linear functions `x(r)` have no common zero on the quotient of `R^S` by the vectors `((1 - χ(s))a)_s`. Finitely many of them have this property too, and then (1) holds with some `κ`, as the quotient has finite dimension. ∎

Let `ℓ` be the largest length of the `r_j`, and `ℓ >= 1`. For trivial signs and one `x_s = 1`, all others 0, (1) gives `κℓ >= 1`.

## 1. The middle of a measure

Let `X` be geodesic and `δ`-hyperbolic, `δ > 0`, let `K` act on `X`, and let `ν` be a probability measure with

    |s_*ν - ν|  <  1/(20(ℓ+1))      for all s in S.                                         (2)

We look for a point that is moved by at most `Cδ` by all generators. We may assume that `ν` has bounded support: replace `ν` by its restriction to a large ball, divided by its mass. This changes the numbers in (2) as little as one likes. So `f_0(x) = ∫ d(x, z) dν(z)` is finite. Choose `x_0` with `f_0(x_0) <= inf f_0 + δ`. Let `ρ = 20δ`.

**(3)** *For all `p` in `X`: `ν{ z : (z|p)_(x_0) >= ρ } <= 21/38`.*

*Proof.* As `(z|p)_(x_0) <= d(p, x_0)`, we may assume `d(p, x_0) >= ρ`. Let `y` be the point on a geodesic from `x_0` to `p` at distance `ρ` from `x_0`. So `(y|p)_(x_0) = ρ`. If `(z|p)_(x_0) >= ρ`, then `(z|y)_(x_0) >= ρ - δ`, and `d(y, z) = d(x_0, z) + ρ - 2(z|y)_(x_0) <= d(x_0, z) - ρ + 2δ`. For the other `z` we have `d(y, z) <= d(x_0, z) + ρ`. If `m` is the measure in question, then `f_0(x_0) - δ <= f_0(y) <= f_0(x_0) - (ρ - 2δ)m + ρ(1 - m)`. So `m <= (ρ + δ)/(2ρ - 2δ) = 21/38`. ∎

Let `L = ℓ + 1`, and `Y_j = { g x_0 : g a word of length at most j }`, `Y = Y_L`. These sets are finite. For `g` of length at most `L` we have `|g_*ν - ν| < L/(20(ℓ+1)) = 1/20`, so the measures of one set differ by less than `1/40`. The set in (3) for `g x_0` and `p` is the image under `g` of the set for `x_0` and `g^-1 p`. So

    ν{ z : (z|p)_y >= ρ }  <  21/38 + 1/40  <  3/5      for all y in Y and p in X.           (4)

**(5)** *For all `y_1, y_2, y_3` in `Y` one of `(y_2|y_3)_(y_1)`, `(y_3|y_1)_(y_2)`, `(y_1|y_2)_(y_3)` is smaller than `21δ`.*

*Proof.* Suppose not. Let `V_1 = { z : (z|y_2)_(y_1) < ρ }`, `V_2 = { z : (z|y_3)_(y_2) < ρ }`, `V_3 = { z : (z|y_1)_(y_3) < ρ }`. By (4) each has measure more than `2/5`. We show that they are disjoint, a contradiction. Let `z` be in `V_1` and `V_2`. If `(z|y_1)_(y_2) >= ρ + δ`, then `(z|y_3)_(y_2) >= min((z|y_1)_(y_2), (y_1|y_3)_(y_2)) - δ >= ρ`, which is false. So `d(y_1, y_2) = (z|y_1)_(y_2) + (z|y_2)_(y_1) < 2ρ + δ`. But `d(y_1, y_2) = (y_3|y_1)_(y_2) + (y_3|y_2)_(y_1) >= 42δ = 2ρ + 2δ`. The other two pairs follow by turning the indices. ∎

## 2. The middle lies along a line

Let `p, q` be two points of `Y` with the largest distance, and `f(x) = d(p, x)`.

**(6)** *`(p|q)_y < 42δ` for all `y` in `Y`.* By (5) one of three numbers is smaller than `21δ`. If it is `(p|q)_y`, this is clear. If `(y|q)_p < 21δ`, then `d(p, q) >= d(y, q) = d(y, p) + d(p, q) - 2(y|q)_p`, so `(p|q)_y <= d(y, p) < 42δ`. The third case is the same with `p` and `q` exchanged.

**(7)** *If `(p|q)_x` and `(p|q)_(x')` are at most `θ`, then `|f(x) - f(x')| <= d(x, x') <= |f(x) - f(x')| + 2θ + 2δ`.* The first inequality is clear. For the second let `f(x) <= f(x')`. We have `(x|q)_p = f(x) - (p|q)_x >= f(x) - θ`, and the same for `x'`. So `(x|x')_p >= f(x) - θ - δ`, and `d(x, x') = f(x) + f(x') - 2(x|x')_p`.

Let `η = 86δ`. By (6) and (7), `0 <= d(y, y') - |f(y) - f(y')| <= η` for all `y, y'` in `Y`.

## 3. The generators act like isometries of the line

Let `Δ = max_s d(x_0, s x_0)`, and let `u` in `S` be a generator with `d(x_0, u x_0) = Δ`. Let `D = |f(u x_0) - f(x_0)|`. So `Δ <= D + η`.

*If `D <= 4ηℓ`,* then `Δ <= 5ηℓ = 430ℓδ`, and `x_0` is a point as desired. So let `D > 4ηℓ`.

**(8)** *For each `s` in `S` there is a map `φ(s)(t) = χ(s)t + x_s` with `|f(sy) - φ(s)f(y)| <= 4η` for all `y` in `Y_ℓ`.*

*Proof.* For `y, y'` in `Y_ℓ` the points `sy, sy'` are in `Y`. So both `|f(y) - f(y')|` and `|f(sy) - f(sy')|` lie between `d(y, y') - η` and `d(y, y')`, and they differ by at most `η`. Let `α(y) = f(y) - f(x_0)` and `h(y) = f(sy) - f(s x_0)`. By symmetry let `α(u x_0) = D > 0`. Let `χ(s)` be the sign of `h(u x_0)`; this number is not 0, since its absolute value `D'` is at least `D - η > 0`. By symmetry let `χ(s) = 1`, so `h(u x_0) = D'` with `|D' - D| <= η`. Let `y` be in `Y_ℓ`, and `α = α(y)`, `h = h(y)`. We know that `|h|` differs from `|α|` by at most `η`, and `|h - D'|` from `|α - D|` by at most `η`. If `h` and `α` have the same sign, then `|h - α| <= η`. If they have different signs, then the numbers `|h - D'|` and `|α - D|` are, up to an error of at most `2η` in the first, `||α| + D|` and `||α| - D|`, in one order or the other. So `2 min(|α|, D) <= 3η`. As `D > 4η`, we get `|α| <= 3η/2`, and `|h - α| <= 2|α| + η <= 4η`. So (8) holds with `x_s = f(s x_0) - χ(s) f(x_0)`. ∎

**The relators.** Let `r = s_1 ... s_n` be one of the `r_j`, and let `y` be `x_0` or `u x_0`. The points `s_n y`, `s_(n-1) s_n y`, ... lie in `Y_(ℓ+1) = Y`, and all but the last one in `Y_ℓ`. The maps `φ(s)` are isometries, so the errors in (8) add up: `|f(ry) - φ(r)f(y)| <= 4ηn`. As `ry = y`,

    |φ(r)t - t|  <=  4ηℓ      for t = f(x_0) and for t = f(u x_0).

If `χ(r) = -1`, then `φ(r)` exchanges the order of these two numbers, whose distance is `D`; so `2D <= 8ηℓ`, which is false. So `χ(r_j) = 1` and `|x(r_j)| <= 4ηℓ` for all `j`. By Section 0 the signs define a homomorphism, and there is a number `a` with

    |φ(s)a - a|  <=  4κηℓ      for all s in S.                                              (9)

## 4. A point that hardly moves

**All signs are 1.** Then `|x_u| <= 4κηℓ`, and by (8) `D <= 4κηℓ + 4η`. So `Δ <= 4κηℓ + 5η`, and `x_0` is a point as desired.

**Some sign is -1.** Let `χ(s) = -1`. By (9) `|x_s - 2a| <= 4κηℓ`, and by (8) `f(s x_0) + f(x_0)` differs from `x_s` by at most `4η`. So the mean `b` of `f(x_0)` and `f(s x_0)` satisfies `|b - a| <= 2κηℓ + 2η`. For `v` in `S`

    |φ(v)b - b|  <=  |φ(v)a - a| + 2|b - a|  <=  8κηℓ + 4η.                                  (10)

Let `w` be the middle of a geodesic from `x_0` to `s x_0`. We show that `w` hardly moves.

**(11)** *Let `y, y'` be in `Y` and `w` the middle of a geodesic between them. Then `(p|q)_w <= 85δ`, and `f(w)` differs from `(f(y) + f(y'))/2` by at most `3η`.* Let `f(y) <= f(y')` and `d = d(y, y')`. By (6) `d(y', q) <= d(p, q) - f(y') + 84δ`. So

    d(p, w) + d(w, q)  <=  f(y) + d/2 + d/2 + d(y', q)  <=  d(p, q) + (d - f(y') + f(y)) + 84δ  <=  d(p, q) + 170δ.

This is the first statement. As `d(p, w) + d(w, q) >= d(p, q)`, it also shows that `f(w) = d(p, w)` lies between `f(y) + d/2 - 170δ` and `f(y) + d/2`, and `f(y) + d/2` differs from `(f(y) + f(y'))/2` by at most `η/2`. And `170δ + η/2 <= 3η`.

Let `v` be in `S`. The points `x_0, s x_0, v x_0, v s x_0` are in `Y_2`, which is contained in `Y`, as `ℓ >= 1`; and `x_0, s x_0` are in `Y_ℓ`. The point `vw` is the middle of a geodesic from `v x_0` to `v s x_0`. By (11) and (8) `f(vw)` differs from `φ(v)b` by at most `3η + 4η`, and `f(w)` from `b` by at most `3η`. With (10) `|f(vw) - f(w)| <= 8κηℓ + 14η`. By (7) with `θ = 85δ`: `d(w, vw) <= 8κηℓ + 14η + 172δ = 8κηℓ + 16η`.

**The constant.** As `κℓ >= 1`, all bounds that we found are at most `24κℓη` or `5ηℓ`, so at most `24(κ+1)ℓ · 86δ <= 2100(κ+1)ℓδ`. This proves **Theorem 2**. ∎

## 5. Trees

**(1) implies (2).** Let `X` be an `R`-tree, and let `ν` satisfy (2) of Section 1. An `R`-tree is `δ`-hyperbolic for every `δ > 0`. So for every `δ > 0` there is a point `x` with `d(x, sx) <= Cδ` for all `s` in `S`. Then every element `g` of `K` moves some points as little as one likes, so its translation length is 0, and in an `R`-tree this means that `g` has a fixed point. A finitely generated group of isometries of an `R`-tree in which every element has a fixed point has a common fixed point (J.-P. Serre; for `R`-trees see M. Culler and J. Morgan). The constant `c = 1/(20(ℓ+1))` does not contain `κ`.

**(2) implies (1).** If `K` maps onto `Z` or `D_∞`, it acts on `R` without a common fixed point through this map. The uniform measure on the whole numbers from `-n` to `n` is moved by each generator by at most a constant times `1/n`. ∎

**The example.** For `K = <a, b | a^2, b^3>` let `S = {a, b, b^-1}`. The relators `a^2`, `b^3`, `b b^-1` have length at most 3. The signs must satisfy `χ(b) = χ(b^-1)` and `χ(b)^3 = 1`, so `χ(b) = 1`. If `χ(a) = 1`, then `2x_a = 3x_b = x_b + x_(b^-1) = 0` gives `x = 0`. If `χ(a) = -1`, then `x_b = x_(b^-1) = 0`, and `a` and `b` fix `x_a/2`. So these relators are enough, `ℓ = 3`, and `c = 1/80`.

*A direct argument for this group* (found by the reviewer). Let `ε` be the larger one of `|a_*ν - ν|` and `|b_*ν - ν|`. Without a common fixed point the fixed sets of `a` and `b` are disjoint. Let `w` be an inner point of the shortest path from a point `α` fixed by `a` to a point `β` fixed by `b`, `V` the set of all `x` with `w` in `[α, x]`, and `U` its complement. Then `V` and `aV` are disjoint, so `ν(V) <= ν(U) + ε/2`, and `ν(U) >= 1/2 - ε/4`. And `U`, `bU`, `b^2 U` are disjoint, so `3ν(U) - ε <= 1`. Together `ε >= 2/7`.

## 6. The uses

**Use 1.** The group acts on the Bass-Serre tree without inversions, and `H` is the stabilizer of a vertex or of the middle of an edge. So `K/H` is an orbit in the tree. Take for `ν` the uniform measure on `F`. Then `|s_*ν - ν| = |sF △ F| / |F|`.

*The converse.* Let `K` map onto `Z`, with kernel `N`. Then `K` is an HNN extension with vertex group `N`, and in `K/N = Z` long intervals hardly move. Let `K` map onto `D_∞`, and let `H_1`, `H_2` be the preimages of two groups of order 2 that generate `D_∞`. Then `K` is the amalgam of `H_1` and `H_2` over the kernel, and `K/H_1` is an orbit on the line, where again long intervals hardly move.

*Finitely generated vertex groups.* Let `K` be an HNN extension of a finitely generated group `A` with stable letter `t`, and let `S` consist of generators of `A`, of `t`, and their inverses. Let `A_k` be the group generated by `t^i A t^-i`, `0 <= i < k`. Then `K` is also an HNN extension of `A_k` with stable letter `t`, which conjugates `A_(k-1)` to `t A_(k-1) t^-1` (for `k >= 2`). The reason: let `t c t^-1 = φ(c)`, for `c` in a subgroup `C` of `A`, be the relations of the given extension, and let `B_i = t^i A t^-i`. The kernel of the map from `K` to `Z` that sends `t` to 1 and `A` to 0 is a line of amalgams of the groups `B_i`, and `A_k` is the amalgam of the neighbours `B_0, ..., B_(k-1)`. In the presentation of the new extension `t` conjugates `B_i` to `B_(i+1)` for `0 <= i <= k-2`, so `B_1, ..., B_(k-1)` can be eliminated. The relations of the amalgam then become conjugates of `t c t^-1 = φ(c)`, and what is left is the old presentation. There is no common fixed point in its tree, since `t` has none. Let `F` be the set of the `k` cosets `t^-i A_k`, `0 <= i < k`. They are different, because `A_k` lies in the kernel of the map to `Z`. For `a` in `A` we have `a t^-i A_k = t^-i A_k`, since `t^i a t^-i` is in `A_k`. And `tF △ F` has two elements.

**Use 2.** `Σ` separates `M`, since otherwise `π_1(M)` maps onto `Z`. So `π_1(M)` is an amalgam over `π_1(Σ)`. There is no common fixed point: if there were one, `π_1(M)` would be a vertex group, and the other side of `Σ` would be a compact piece `P` with boundary `Σ` and with the same fundamental group as `Σ`. But for a compact 3-manifold `P` with connected boundary `Σ` the kernel of `H_1(Σ; Z/2) -> H_1(P; Z/2)` has half the dimension of `H_1(Σ; Z/2)`, so it is not 0, and `Σ` is not a sphere. *From measures to functions:* for `f` in `l^2(K/H)` with norm 1 take `ν` with the density `|f|^2`. Then `|s_*ν - ν| <= 2|sf - f|`, by the inequality of Cauchy and Schwarz. So `|sf - f| >= c/2` for some `s`. *From functions on `K/H` to the spectrum of the cover:* this is the argument in use 4 of the proof page of `almost-invariant-sets-on-a-line-are-rulers`; its constants depend on `M` and `S` only. So there is an `ε` as claimed. *The limit set.* Let `λ` be the bottom of the spectrum of the cover and `D` the dimension of the limit set. As `λ > 0`, the group `π_1(Σ)` is geometrically finite: otherwise the bottom would be 0, because the ends of the cover are tame (F. Bonahon; R. Canary). By D. Sullivan `λ = D(2 - D)` if `D >= 1`. So `(D - 1)^2 = 1 - λ <= 1 - ε`.

**Use 3 and use 4.** These are Theorem 2 for the spaces named there. For use 4 the set of curves is the set of vertices of the curve graph.

**Products of two trees.** Let every homomorphism from `K` to the isometries of `R^2` have a fixed point, and let `K` act on `T_1 × T_2`. If both factors are lines, this is the assumption. If not, `K` preserves the two factors or exchanges them. *If `K` preserves the factors:* `K` satisfies (1), and the images of `ν` in `T_1` and `T_2` are moved at most as much as `ν`. So if `ν` is moved by less than the constant of Theorem 1, there is a fixed point in each factor, and so in the product. *If `K` exchanges the factors:* let `K_0` be the subgroup of index 2 that preserves them. It is one of finitely many subgroups. It satisfies (1), because a homomorphism from `K_0` to `Isom(R)` without a fixed point would induce one from `K` to the isometries of `R^2` without a fixed point. So if `ν` is hardly moved, `K_0` has a fixed point; its orbit under `K` has at most two points, and `K` fixes the point in the middle. ∎
