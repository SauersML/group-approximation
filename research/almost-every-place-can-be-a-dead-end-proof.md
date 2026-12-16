---
rg: 2
id: almost-every-place-can-be-a-dead-end-proof
kind: route
title: "In high dimension the one strong direction of a random frame is nearly perpendicular to the way out, and forced small steps make the word length a rounded linear function"
target: almost-every-place-can-be-a-dead-end
requires: []
---

Sections 1 to 6 prove item 1, section 7 item 2, section 8 item 3. `|x|_∞`, `|x|_1` and `|x|` are the maximum norm, the sum norm and the Euclidean norm on `R^n`.

## 1. The group and the generators

Let `j < n` be integers with `2 ≤ j ≤ n/2`, let `M ≥ 1` be an integer and `0 < ε < 1`. Let `B_n` be the group of signed permutation matrices, and `G = Z^n ⋊ B_n` with `(v,p)(w,q) = (v + pw, pq)`. We call `v` the *place* and `p` the *frame* of `(v,p)`. Put

`N(x) = max(|x|_∞ / M, |x|_1 / (jM))`, `K = {x : N(x) ≤ 1}`, `u = (M, ..., M, 0, ..., 0)` with `j` entries `M`.

`N` is a norm that is invariant under `B_n`. The vertices of `K` are the vectors with `j` entries `±M` and the other entries 0, that is, `K` is the convex hull of `V = B_n u`. (If a point of `K` has an entry strictly between 0 and `M` in absolute value, or fewer than `j` entries `±M`, then it can be moved a little in two opposite directions inside `K`. This uses that `j` is an integer.) Note `V = -V`. Let `R` be the greatest Euclidean length of a vector in `K`. The facets of `K` are the sets `F = {x in K : f(x) = 1}` for the following linear functions `f`:

* type A: `f(x) = σ x_i / M`, with `σ = ±1` and `1 ≤ i ≤ n`;
* type B: `f(x) = (σ_1 x_1 + ... + σ_n x_n) / (jM)`, with signs `σ_i = ±1`.

`N(x)` is the maximum of these `f(x)`. For `x` in `V` the value `f(x)` is a multiple of `1/j`.

The generating set `S` consists of

* two *jumps* `(u, 1)` and `(-u, 1)`;
* all *small steps* `(b, q) ≠ (0,1)` with `q` in `B_n`, `b` in `Z^n` and `N(b) ≤ ε`.

`S` is finite and symmetric, since `(b,q)^-1 = (-q^-1 b, q^-1)`. If `εM ≥ 1`, it contains `B_n` and the unit vectors, so it generates `G`. From `(v,p)` a jump leads to `(v ± pu, p)`, and a small step to `(v + pb, pq)`. In each step the place moves by a vector `x` with `N(x) ≤ 1`. Let `ℓ` be the word length. So `ℓ(v,p) ≥ N(v)`.

## 2. Chambers

Let `H` be the finite set of all hyperplanes through 0 that are spanned by `n-1` elements of `V`. The components of the complement of their union are open cones, the *chambers*. For `L > 0` let `Reg(L)` be the set of all `v` in `Z^n` whose Euclidean distance from each hyperplane in `H` is greater than `L`.

The boundary of the cone over a facet `F` is covered by hyperplanes in `H`. So each chamber lies in the open cone over one facet `F`, and there `N(v) = f(v)`.

Let `v` be in a chamber in the cone over `F`. By Carathéodory's theorem `v` is a combination with coefficients `> 0` of linearly independent elements of `V ∩ F`. There are exactly `n` of them, since `v` is in no hyperplane of `H`. We call such a set of `n` vectors a *base* for `v`. A set that is a base for one point of a chamber is a base for all its points, as the walls of the cone over the base are in `H`. Put

`C(v) = n` if some base for `v` contains `u` or `-u`, and `C(v) = n + 1` otherwise.

So `F` and `C` depend only on the chamber.

A sequence of frames `q_0 = 1, q_1, ..., q_c = p` *serves* `v` if `v` is in the cone spanned by those of the vectors `±q_i u` that are in `F`. We say that `p` is *sideways* for `F` if neither `pu` nor `-pu` is in `F`, that is, if `|f(pu)| < 1`.

(a) *For each `p` there is a sequence from 1 to `p` with `c = C(v)` that serves `v`.* Take a base `±q_1 u, ..., ±q_n u`, and the sequence `1, q_1, ..., q_n, p`. If `C(v) = n`, choose the base and the numbering such that `q_1 = 1`, and take `q_1, ..., q_n, p`.

(b) *If `p` is sideways, then no sequence from 1 to `p` with `c < C(v)` serves `v`.* If a sequence serves `v`, then at least `n` different frames in it give the vectors of a base, and `p` is not one of them. So `c + 1 ≥ n + 1`. If `c = n`, then all of `q_0, ..., q_(n-1)` are needed, also `q_0 = 1`. So some base contains `u` or `-u`, and `C(v) = n`.

## 3. Lower bound

**Lemma 1.** Let `εM ≥ 1`. If `L` is large enough (depending on `n, j, M, ε`), then for each `v` in `Reg(L)` in the cone over `F`, and each `p` that is sideways for `F`,

`ℓ(v,p) ≥ f(v) + C(v)(1 - ε)`.

*Proof.* Take a shortest word, with `c` small steps and `m` jumps. Let `q_0 = 1, q_1, ..., q_c = p` be the frames after `0, 1, ..., c` small steps. Then

`v = Σ m_x x + r`, where `x` runs through the vectors `±q_i u`, the `m_x ≥ 0` are integers with sum `m`, and `N(r) ≤ cε`.

Since `f(x) ≤ 1` for these `x` and `f(r) ≤ cε`, we have `f(v) ≤ m + cε`, so `m + c ≥ f(v) + c(1-ε)`. If `c ≥ C(v)`, we are done.

Let `c < C(v)`, so `c ≤ n`. By (b) the sequence does not serve `v`. Let `Y` be the set of those `x` that are in `F`. So `v` is not in the cone spanned by `Y`. If `Y` spans `R^n`, the boundary of this cone is covered by hyperplanes in `H`. If not, the whole cone lies in a hyperplane in `H`, since `V` spans `R^n`. In both cases the distance of `v` from the cone is greater than `L`. On the other hand, let `w` be the sum of all `m_x` with `x` not in `F`. Then the distance of `v` from the cone is at most `|r| + wR ≤ nεR + wR`. So `w ≥ L/R - nε`. For `x` in `V` that is not in `F` we have `f(x) ≤ 1 - 1/j`. So `f(v) ≤ m - w/j + cε`, and

`m + c ≥ f(v) + w/j - nε ≥ f(v) + n + 1`, if `L` is large enough. QED

## 4. Upper bound

Put `τ = n/(jM)`. A vector whose entries are all between -1 and 1 has `N ≤ τ`. Let `ρ = 2 sqrt(n ln(4n))`. We assume

(*) `τ ≤ ε/2` and `(ε/2 - 1/n)(j - 1) ≥ ρ`.

The first part gives `εM ≥ 1`, since `n ≥ j`.

**Lemma 2.** If (*) holds and `L` is large enough, then for each `v` in `Reg(L)` in the cone over `F`, and *each* `p` in `B_n`,

`ℓ(v,p) ≤ ⌈f(v) + C(v)(1 - ε) + C(v)τ⌉`.

*Proof.* Write `C = C(v)` and `ε' = ε - τ ≥ ε/2`. Take the sequence `q_0, ..., q_C` from (a) and the base `v_1, ..., v_n` that belongs to it, so `v_a = ±q u` for a frame `q` in the sequence. Write `v = λ_1 v_1 + ... + λ_n v_n`. The number `λ_a` is the distance of `v` from the hyperplane spanned by the other vectors of the base, divided by the distance of `v_a` from it. So `λ_a > L/R`. Put

`m = ⌈f(v) - Cε'⌉` and `s = f(v) - m`. So `Cε' - 1 < s ≤ Cε'`.

We want to make `m` jumps along the vectors `v_a`, and to cover the rest with the `C` small steps.

*A point in the middle of `F`.* Let `g = σM e_i` for type A, and `g = (jM/n)(σ_1, ..., σ_n)` for type B. Then `g` is in `F`. Write `g = γ_1 v_1 + ... + γ_n v_n`. Applying `f` gives `Σ γ_a = 1`. Put `μ_a = λ_a - sγ_a`. Then `Σ μ_a = f(v) - s = m`. The `γ_a` are bounded by a number that depends only on `n, j, M`. So all `μ_a` are as large as we like if `L` is large.

*Rounding.* We claim that there are integers `m_a ≥ 0` with sum `m` such that all entries of `e = Σ (μ_a - m_a) v_a` have absolute value at most `ρM`. Round each `μ_a` up or down to `m'_a`, independently, at random, such that the mean of `m'_a` is `μ_a`. Let `t = sqrt(n ln(4n))`. Each entry of `(1/M) Σ (μ_a - m'_a) v_a` is a sum of `n` independent terms with mean 0, each with values in an interval of length at most 1, because the entries of `v_a / M` are `0, 1, -1`. By Hoeffding's inequality it is at least `t` in absolute value with probability at most `2 exp(-2t²/n) = 1/(8n²)`. The same holds for `Δ = Σ (m'_a - μ_a)`. As `(n+1)/(8n²) < 1`, some rounding has all these `n+1` numbers less than `t` in absolute value. `Δ` is an integer. Put `m_1 = m'_1 - Δ` and `m_a = m'_a` for `a > 1`. Then the sum is `m`, and each entry of `e/M` is at most `t + |Δ| < 2t = ρ` in absolute value. If `L` is large, all `m_a ≥ 0`.

*The rest.* Let `r = v - Σ m_a v_a`, a vector in `Z^n`. Then `r = Σ (λ_a - m_a) v_a = e + sg`, and `f(e) = Σ (μ_a - m_a) = 0`. We claim `N(r) ≤ Cε'`. By (*), `s > Cε' - 1 ≥ nε/2 - 1 ≥ 0`. After a change of signs of the coordinates we may assume that all signs in `f` are `+1`.

* *Type A*, `f(x) = x_i/M`. Then `e_i = M f(e) = 0`, so `r_i = sM`, and `|r_k| ≤ ρM` for `k ≠ i`. By (*), `ρ ≤ (j-1)ε' ≤ nε' ≤ Cε'`. So `|r|_∞ ≤ Cε'M`. And `|r|_1 ≤ (s + nρ)M ≤ (Cε' + n(j-1)ε')M ≤ jCε'M`.
* *Type B*, `f(x) = (x_1 + ... + x_n)/(jM)`. Then `r_k = (sj/n)M + e_k`. By (*), `sj/n > (nε' - 1)j/n = (ε' - 1/n)j ≥ ρ`. So `0 ≤ r_k ≤ 2(sj/n)M ≤ sM ≤ Cε'M`, as `j ≤ n/2`. Since all `r_k ≥ 0`, `|r|_1 = jM f(r) = jMs ≤ jMCε'`.

*Splitting the rest.* Let `R_i` be the vector `(i/C) r` with all entries rounded down, and `b_i = R_i - R_(i-1)` for `i = 1, ..., C`. Then `b_i` is in `Z^n`, the sum of the `b_i` is `r`, and the entries of `b_i - r/C` are between -1 and 1. So `N(b_i) ≤ ε' + τ = ε`.

*The walk.* Start at `(0,1)`. The `i`-th small step is `(q_(i-1)^-1 b_i, q_(i-1)^-1 q_i)`. It changes the frame from `q_(i-1)` to `q_i` and moves the place by `b_i`. (If it is trivial, leave it out.) While the frame is the one that belongs to `v_a`, make `m_a` jumps along `v_a`. At the end the frame is `p` and the place is `Σ b_i + Σ m_a v_a = v`. The number of steps is at most

`C + m = C + ⌈f(v) - C(ε - τ)⌉ = ⌈f(v) + C(1-ε) + Cτ⌉`. QED

## 5. Dead ends

Let `0 < η < 1`. Let `L` be large enough for both lemmas, and let `v` be in `Reg(L + R)`, in the cone over `F`. Let `p` be a frame with `|f(pu)| ≤ η`. So `p` is sideways. Put

`T = f(v) + C(v)(1-ε)` and `κ = max(ε, η) + (n+1)τ`.

**If there is no integer `z` with `T ≤ z < T + κ`, then `(v,p)` is a dead end.**

*Proof.* By Lemma 1, `ℓ(v,p) ≥ ⌈T⌉`. Let `(v',p')` be a neighbour. Then `|v' - v| ≤ R`, so `v'` is in `Reg(L)`, and the segment from `v` to `v'` meets no hyperplane in `H`. So `v'` is in the same chamber, with the same `f` and `C`. If the step is a jump, then `f(v') ≤ f(v) + |f(pu)| ≤ f(v) + η`. If it is a small step, then `f(v') ≤ f(v) + ε`, since `N(pb) = N(b) ≤ ε`. By Lemma 2, `ℓ(v',p') ≤ ⌈f(v') + C(v)(1-ε) + C(v)τ⌉ ≤ ⌈T + κ⌉`. As there is no integer in `[T, T + κ)`, this is `⌈T⌉`. QED

## 6. Counting

*Balls.* By section 1 and Lemma 2, `B(r)` is contained in `{N(v) ≤ r} × B_n`, and contains all `(v,p)` with `v` in `Reg(L)` and `N(v) ≤ r - n - 3`. The number of `v` in `Z^n` with `N(v) ≤ r` that are not in `Reg(L)` is `O(r^(n-1))`. So the balls agree with the sets `{N(v) ≤ r} × B_n` up to `o(r^n)` elements, and we may count in these sets.

*Places.* Fix a chamber and a frame. `C` is constant there. On `Z^n` the function `f` has values in `(1/D)Z`, where `D = M` for type A and `D = jM` for type B, and `f` modulo 1 depends only on `v` modulo `D` and takes each of the `D` values for the same number of classes. The classes modulo `D` have asymptotically the same share in the part of the chamber with `N(v) ≤ r`. A half-open interval of length `κ` contains at most `κD + 1` points of a translate of `(1/D)Z`. So the share of the `v` for which there is an integer in `[T, T + κ)` is at most `κ + 1/D ≤ κ + 1/M`, up to `o(1)`.

*Frames.* Let `p` be uniformly distributed in `B_n`. For type A, `f(pu) = ±1` with probability `j/n`, and else 0. For type B, `f(pu)` is `1/j` times a sum of `j` independent random signs. It has mean 0 and variance `1/j`. So by Chebyshev's inequality

`P(|f(pu)| > η) ≤ max(j/n, 1/(jη²))`.

*The choice of the numbers.* Let `0 < δ < 1`. Put `ε = η = δ/4` and `j = ⌈n^(3/4)⌉`. Choose `n` so large that `j ≤ n/2`, `j/n ≤ δ/4`, `16/(jδ²) ≤ δ/4` and `(δ/8 - 1/n)(j-1) ≥ 2 sqrt(n ln(4n))`. This is possible, since `n^(3/4)` grows faster than `sqrt(n ln n)`. Then choose `M` so large that `εM ≥ 1`, `1/M ≤ δ/8` and `(n+1)n/(jM) ≤ δ/8`. Then (*) holds and `κ ≤ δ/4 + δ/8`. So the share of the dead ends in `B(r)` is at least

`(1 - δ/4)(1 - δ/4 - δ/8 - δ/8) - o(1) ≥ 1 - 3δ/4 - o(1)`,

which is greater than `1 - δ` for all large `r`. This proves item 1. QED

## 7. Never all

Let `Γ` be infinite and connected with degrees at most `d`. Let `S(s)` be the sphere of radius `s` around `o`, and `A(s)` the set of the vertices in `S(s)` that are not dead ends. Each vertex in `S(s)`, `s ≥ 1`, has a neighbour in `S(s-1)`, and this neighbour is in `A(s-1)`. A vertex in `A(s-1)` with `s ≥ 2` has a neighbour in `S(s-2)`, so at most `d-1` in `S(s)`. And `A(0) = {o}`. So

`|B(r)| - 1 = |S(1)| + ... + |S(r)| ≤ d + (d-1)(|A(1)| + ... + |A(r-1)|) = 1 + (d-1)(|A(0)| + ... + |A(r-1)|)`.

So at least `(|B(r)| - 2)/(d-1)` vertices in `B(r)` are not dead ends. This proves item 2. QED

## 8. The dimension has to grow

In this section the letters `S, N, K, F, f, m, c` have new meanings.

Let `A ≅ Z^n` be a normal subgroup of finite index in `G`, `n ≥ 1`, written additively, `Q = G/A`, and let `S` be a finite symmetric generating set with word length `ℓ`. `Q` acts on `A` by conjugation; we write `q·a`. The image of `Q` in `GL_n(Z)` has order `m`. Choose representatives `σ(q)` in `G` of the elements `q` of `Q`, with `σ(1) = 1`. Each `g` in `G` is `a(g) σ(q)` with `a(g)` in `A` and `q = gA`, the *frame* of `g`.

*Cycles.* The Cayley graph of `Q` has one edge from each `q` for each element `s` of `S`, also if several elements of `S` have the same image in `Q`, or the image 1. Give the edge from `q` to `qs` the weight `σ(q) s σ(qs)^-1`, an element of `A`. Then for a word `g = s_1 ... s_k` the sum of the weights along its path from `1` is `a(g)`. A closed path that starts at `q` and reads the word `w` has the weight `σ(q) w σ(q)^-1 = q·w`, where `w` is in `A`. Let `Z` be the finite set of all pairs `(z,l)`, where `z` is the weight and `l` the length of a simple closed path; steps `s` in `A`, with `l = 1`, and paths that go along an edge and back are included. Each path is, as a sum of edges, a simple path plus simple closed paths. Applied to closed paths at 1, this shows that the `z` generate `A`. Let `K` be the convex hull of all `z/l` with `(z,l)` in `Z`. It is symmetric, since closed paths can be reversed, and it has 0 as an inner point. Let `N` be the norm on `R^n` with unit ball `K`.

*Word length and norm.* There is a `c` with `|ℓ(g) - N(a(g))| ≤ c` for all `g`. For the lower bound, decompose the path of a shortest word: `a(g)` is a sum of some `z_i` with `Σ l_i ≤ ℓ(g)` and a bounded rest, and `N(z_i) ≤ l_i`. For the upper bound, write `a(g) = Σ μ_i z_i` with at most `n` terms, `μ_i ≥ 0` and `Σ μ_i l_i = N(a(g))`, where the `z_i/l_i` are vertices of one facet. Walk in `Q` from 1 through the starting points of these closed paths to the frame of `g`, and go around the `i`-th closed path `⌊μ_i⌋` times. The walk has at most `N(a(g))` steps plus a bounded number, and it ends at an element `h` with the same frame `p` as `g`, such that `a' = a(g) - a(h)` is one of finitely many elements of `A`. So `g = h (p^-1·a')`, and the last factor has bounded length.

*Rays.* Fix a facet `F` of `K` and a vertex `z/l` of `K` in `F`, with `(z,l)` in `Z`, where `z = q·w` and `w = s_1 ... s_l`. Let `f` be the linear function with `f = 1` on `F`, and `cone(F)` the closed cone over `F`. Let `P` be the set of all `g` with `a(g)` in `cone(F)` whose frame acts on `A` like `q`. For `g` in `P` we have `a(gw) = a(g) + q·w = a(g) + z`, so `gw` is again in `P`, and `N(a(gw^k)) = N(a(g)) + kl` for `k ≥ 0`. So

`ℓ(gw^k) ≥ N(a(g)) + kl - c ≥ ℓ(g) + kl - 2c`.

In each step from `gw^k` to `gw^(k+1)` the length grows by at most `l`. If `gw^k` is a dead end, then `ℓ(gw^k s_1) ≤ ℓ(gw^k)`, and the length grows by at most `l - 1`. So there are at most `2c` dead ends among the `gw^k`, `k ≥ 0`.

Going back from an element of `P` along `w^-1` one leaves `P` after finitely many steps, since `f(a(g))` goes down by `l` each time. So `P` is the disjoint union of rays `g_0, g_0 w, g_0 w², ...` with `g_0` in `P` and `a(g_0) - z` not in `cone(F)`. Then `a(g_0)` has a bounded distance from the boundary of `cone(F)`. A ray that meets `B(r)` starts at a `g_0` with `ℓ(g_0) ≤ r + 2c`. There are `O(r^(n-1))` such rays. So `P ∩ B(r)` contains only `O(r^(n-1))` dead ends.

*Counting.* The frames that act like `q` are `|Q|/m` in number. So `P ∩ B(r)` has `(|Q|/m) vol(cone(F) ∩ K) r^n + o(r^n)` elements, and the sum over all facets is `(|Q|/m) vol(K) r^n + o(r^n)`. The ball `B(r)` has `|Q| vol(K) r^n + o(r^n)` elements. So the elements that are not dead ends have at least the share `1/m - o(1)`.

If `-1` is one of the matrices, take also the frames `p` that act like `-q`. For them `p·w^-1 = q·w = z`, and `w^-1` is a word of the same length `l`. So the argument works with `w^-1` in place of `w`, and we get `2/m`, as `-q` and `q` act differently.

By a theorem of Minkowski the orders of the finite subgroups of `GL_n(Z)` are bounded for given `n`. For `n = 1` the possible values are `m = 1`, and `m = 2` with `-1`; in both cases the share of the dead ends goes to 0. For `n = 2` we have `m ≤ 12`. This proves item 3. QED

## 9. The computation

It is not used in the proof. The tiling group is generated by the reflections `b, c, d` in the sides of a triangle with the angles 90, 60, 30 degrees, where `b` and `c` meet at the right angle; the fourth generator is `bc`. Elements were stored as affine maps with integer coordinates, all elements up to length 61 were listed by breadth-first search, and the dead ends up to length 60 were counted.
