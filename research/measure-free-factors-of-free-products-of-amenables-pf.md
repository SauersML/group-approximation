---
rg: 2
id: measure-free-factors-of-free-products-of-amenables-pf
kind: route
title: Give each amenable factor a tree in which every edge has a finite side; then only finitely many axes of g run through an edge, and edges can be exchanged in the order of random levels
target: measure-free-factors-of-free-products-of-amenables
requires: []
---

**Conventions.** Relations are countable Borel relations on a standard probability space that preserve the measure; null sets are ignored. A *treeing* of `R` is a Borel graph without cycles whose components are the classes of `R`. If a treeing of `R` is the disjoint union of `T_1` and `T_2`, and `T_i` generates `R_i`, then `R = R_1 * R_2`. `[R]` is the group of the Borel automorphisms `ψ` with `ψ(x) R x`; for such `ψ`, `R = R_1 * R_2` implies `R = ψ(R_1) * ψ(R_2)`.

`Γ` is the free product of the `A_j`, and `g` is as in the Theorem. Every element that is not conjugate into a factor is conjugate to `s_m ... s_1` with `m >= 2`, `s_i` in `A_{j(i)}`, `s_i ≠ 1`, `j(i) ≠ j(i+1)` and `j(m) ≠ j(1)`. If `g = u v u^{-1}` and `R_Γ = R_{<v>} * S`, then the automorphism `x -> ux` in `[R_Γ]` maps `R_{<v>}` onto `R_{<g>}`. So we may assume `g = s_m ... s_1` as above.

**(0)** *If `γ` in `Γ` satisfies `γ g^n γ^{-1} = g^{n'}` with `n, n' ≠ 0`, then `γ` is in `<g>`.* Let `Γ` act on the Bass-Serre tree of the free product. Edge stabilizers are trivial. `g` has an axis, and `γ` maps the axis of `g^n`, which is the axis of `g`, to itself. The stabilizer `E` of the axis acts faithfully on it (an element that fixes the axis fixes an edge). So `E` is infinite cyclic or infinite dihedral. In the second case `g`, a translation, is conjugate to its inverse in `E`, which is excluded. So `E` is infinite cyclic, and since `g` is not a proper power, `E = <g>`.

## Step 1. The trees

**Lemma 1.** *Let `A` be a countable amenable group with a free pmp action. Then `R_A` has a treeing in which each edge splits its component into two parts one of which is finite.*

*Proof.* By Ornstein and Weiss `R_A` is the union of Borel relations `E_0 ⊂ E_1 ⊂ ...` with finite classes, `E_0` the equality. Choose Borel sets `X = V_0 ⊃ V_1 ⊃ ...` such that `V_n` has exactly one point in each class of `E_n`. For `x` in `V_{n-1} \ V_n` let `f(x)` be the point of `V_n` in the class of `x` for `E_n`. The intersection of all `V_n` has at most one point in each class of `R_A`; so it is a null set if `A` is infinite, and on it `f` is not defined. The edges `{x, f(x)}` form a graph. It has no cycle: if `x` is in `V_{n-1} \ V_n`, then `f(x)` is in `V_n`, so along `f` the index `n` grows, and each point has only one edge that leads to a larger index. It is connected on each class: two points that are equivalent for `E_n` reach the same point of `V_n` by applying `f`. Let `x` be in `V_{n-1} \ V_n`. If `f(y) = x`, then `y` is in `V_{i-1} \ V_i` with `i <= n-1`, and `y` is equivalent to `x` for `E_i`. By induction all `y` with `f^r(y) = x` for some `r >= 0` are equivalent to `x` for `E_{n-1}`. These `y` are the points on the side of `x` of the edge `{x, f(x)}`. They are finitely many. []

Let `X_0` be the Bernoulli shift of `Γ` with base `[0, 1]`; it is a free and mixing action. Let `T_j` be a treeing of `R_{A_j}` on `X_0` as in Lemma 1. The disjoint union `T` of the `T_j` is a treeing of `R_Γ`, since `R_Γ` is the free product of the `R_{A_j}`. For an orbit `a` of `A_j` let `T_a` be the part of `T_j` on `a`. An edge of `T` lies in exactly one `T_a`.

**The lines.** A *class* is an orbit `c` of `<g>`. For `z` in `c` let `z_0 = z`, `z_i = s_i ... s_1 z`, so `z_m = gz`. Join `z_{i-1}` and `z_i` by the geodesic in `T_{j(i)}`; it has at least one edge. Put these paths together, for all `z` in `c`. Neighbouring pieces lie in different `T_j`, so the path never turns back. It is a bi-infinite geodesic `ℓ_c` in `T`, the *line* of `c`. We call the direction from `z` to `gz` forward. The points `z_i` (`z` in `c`, `0 <= i < m`) are exactly the points where `ℓ_c` goes from one `T_a` to another. For each `a` the intersection of `ℓ_c` with `T_a` is connected; if it has an edge, it is one of the pieces `[z_{i-1}, z_i]`.

**(1a)** *Only finitely many lines run through an edge `e` of `T`.* Let `e` be in `T_a`, and let `D` be a finite side of `e` in `T_a`. If `ℓ_c` contains `e`, then `e` is on a piece `[z_{i-1}, z_i]` in `T_a`, and one of `z_{i-1}`, `z_i` is in `D`. This point and `i` determine `z` and `c`. So there are at most `2m|D|` such lines.

**(1b)** *If `c ≠ c'`, then there are at most `m+1` sets `T_a` in which `ℓ_c` and `ℓ_{c'}` have a common edge.* The common part is a path. If there are more than `m+1` such orbits (possibly infinitely many), take `m+2` consecutive ones, `a_0, ..., a_{m+1}`, in the order of `ℓ_c`. Let `y_t` be the point where the common part goes from `T_{a_{t-1}}` to `T_{a_t}`, `1 <= t <= m+1`. Let `b_t = y_{t+1}y_t^{-1}`, the element of a factor that takes `y_t` to `y_{t+1}`, for `1 <= t <= m`. The points `y_1, ..., y_{m+1}` are consecutive points `z_i` for `c`, and also for `c'`. So `(b_1, ..., b_m)` is a cyclic rotation of `(s_1, ..., s_m)`: it starts at some phase `i`, where `y_1 = z_i` for `z` in `c`.
If `ℓ_{c'}` runs in the same direction, it is also the rotation with the phase `i'`, where `y_1 = z'_{i'}` for `z'` in `c'`. If `i ≠ i'`, the cyclic word `(s_1, ..., s_m)` is equal to one of its proper rotations, so it is a proper power as a word, and `g` is a proper power. If `i = i'`, then `z = z'` and `c = c'`. Both are excluded.
If `ℓ_{c'}` runs in the opposite direction, then `(b_m^{-1}, ..., b_1^{-1})` is a rotation of `(s_1, ..., s_m)`. So `b_1^{-1} ... b_m^{-1} = (b_m ... b_1)^{-1}` is conjugate to `g`. But `b_m ... b_1` is conjugate to `g` too, so `g` is conjugate to `g^{-1}`. This is excluded.

**Candidates.** For `x` in `X_0` let `e(x)` be the first edge of the piece from `x` to `s_1 x`. It lies on the line of the class of `x`.

**(1c)** *If `n >= 2`, then no line except `ℓ_{<g>x}` contains both `e(x)` and `e(g^n x)`.* Between these two edges, both included, `ℓ_{<g>x}` has edges in `nm + 1 > m + 1` sets `T_a`. Use (1b).

Let `k(x)` be the number of the lines through `e(x)` other than the line of `<g>x`. By (1a) it is finite. Choose `k >= 0` such that `K = {x in X_0 : k(x) <= k}` has positive measure. The action of `Γ` on `X_0` is mixing, so `g` acts ergodically. So for almost every class `c` the set `c ∩ K` is infinite in both directions of `c`.

## Step 2. Random intervals with levels

For `l >= 1` put `q_l = 2^{-l}`, so `q_{l+1} + q_{l+2} + ... = 2^{-l}`. Put `N_l = 2 · 2^{l(k+1)}` for `l >= 2` and `N_1 = 2 · 2^{k+1} + 1`. Let `p_l = (q_l/N_l) / Σ_j (q_j/N_j)`. This is a probability distribution with finite mean length `n̄ = Σ p_l N_l = 1/Σ_j (q_j/N_j) >= 1`, and `p_l N_l / n̄ = q_l`.

Let `ν` be the law of the stationary random partition of `Z` into finite intervals with levels such that an interval of level `l` has exactly `N_l` elements and the levels of consecutive intervals are independent with law `(p_l)`. A given integer lies in an interval of level `l` with probability `q_l`. The pairs (level of the interval of `n`, position of `n` in it) form a stationary Markov chain on a countable set. It is irreducible, and it is aperiodic because `N_1` is odd and `N_2` is a power of 2. So `ν` is mixing for the shift.

**The action.** Let `X` be the space of all pairs `(x, ω)`, where `x` is in `X_0` and `ω` assigns to each class `c` in the orbit `Γx` a partition with levels of the ordered set `c ∩ K`. For given `x` the partitions of the classes in `Γx` are independent, each with law `ν` under an order isomorphism `c ∩ K = Z`; as `ν` is invariant under the shift, the choice of the isomorphism does not matter. `Γ` acts by `γ(x, ω) = (γx, ω)`. This is a free pmp action, and the projection to `X_0` maps each orbit bijectively to an orbit. We lift `T`, the lines, `K` and `e` to `X` and keep the notation.

**`g` acts ergodically on `X`.** Let `X_1` be the quotient of `X` in which only `x` and the partition of the class of `x` itself are kept. The part of `X_1` over `K` meets almost every orbit of `g`, and the first return map of `g` to it is the product of the first return map of `g` to `K` in `X_0`, which is ergodic, and the shift with the measure `ν`, which is mixing. So it is ergodic, and `g` is ergodic on `X_1`. Now let `F` be a bounded function on `X` that is invariant under `g`. For a finite set `Φ` of cosets `<g>γ ≠ <g>` let `𝔅_Φ` be the σ-algebra generated by `X_1` and the partitions of the classes `<g>γx` of the point `x`, `<g>γ` in `Φ`. Given `ε` there is `Φ` such that `F_Φ = E[F | 𝔅_Φ]` has distance at most `ε` from `F` in `L^2`. Since `<g>γ(g^n x) = <g>(γg^n)x`, the function `F_Φ(g^n ·)` is measurable for `𝔅_{Φg^n}`. By (0) a coset `<g>γ ≠ <g>` has an infinite orbit under right multiplication by `g`. So for large `n` the sets `Φ` and `Φg^n` are disjoint, and `F_Φ` and `F_Φ(g^n ·)` are independent given `X_1`. So the inner product of `F_Φ` and `F_Φ(g^n ·)` is at most `‖E[F_Φ | X_1]‖^2 <= ‖E[F | X_1]‖^2`. For `ε -> 0` we get `‖F‖^2 <= ‖E[F | X_1]‖^2`. So `F` is measurable for `X_1`, and constant.

**Notation.** Let `I` be an interval of `c`: `N_l` consecutive points of `c ∩ K`. Let `σ(I)` be the part of `ℓ_c` from the first point of `I` to the first point of the next interval. The sets `σ(I)` form a partition of the edges of `ℓ_c`, and `e(x)` is in `σ(I)` for `x` in `I`. For an edge `e` of `ℓ_c` let `L_c(e)` be the level of the interval `I` with `e` in `σ(I)`. *Given the point `x` of `X_0`, the numbers `L_c(e)` have the law `(q_l)`, and they are independent for different classes.*

## Step 3. Good intervals

Let `I` be an interval of `c` of level `l`. The *candidates* of `I` are the edges `e(x)` for the second, fourth, sixth, ... point `x` of `I`. There are exactly `2^{l(k+1)}`. Two candidates of the same class `c`, in the same or in different intervals, are always of the form `e(x)`, `e(g^n x)` with `n >= 2`. `I` is *good* if it has a candidate `e` with `L_{c'}(e) > l` for all other lines `ℓ_{c'}` through `e`. Otherwise it is *bad*.

Fix the point of `X_0` and the partition of `c`. So by (1c) no other line contains two candidates of `c`. Through each candidate there are at most `k` other lines. So each candidate in `I` has the required property with probability at least `2^{-lk}`, independently for all candidates of `c`. So the intervals of `c` are bad independently of each other, and an interval of level `l` is bad with probability at most

`β_l = (1 - 2^{-lk})^{2^{l(k+1)}} <= exp(-2^l) <= 1/2`.

As `n̄ >= 1`, we have `p_{l+1} >= q_{l+1}/N_{l+1} >= 2^{-(l+1)(k+2)-1}`. So `Σ_l β_l/p_{l+1}` is finite.

## Step 4. Merging the bad intervals

For a good interval let `J(I) = I`. For a bad interval `I` let `J(I)` be the first interval after `I` on the same class that is good and whose level is larger than the levels of `I` and of all intervals between `I` and it.

**(4a)** *`J(I)` exists almost surely.* There are infinitely many intervals after `I` whose level is larger than the levels of `I` and of all intervals between `I` and it. Given all levels, each of them is good with probability at least 1/2, independently.

**(4b)** *If `I < I' <= J(I)`, then `J(I') <= J(I)`.* If `I'` is good, `J(I') = I'`. If it is bad, it lies before `J(I)`, and `J(I)` is good and has a larger level than `I'` and all intervals between them.

**(4c)** *Almost surely every interval `I'` lies in `[I, J(I)]` for finitely many `I` only.* Every interval has a first point, so it is enough to take a random point of `X` over `K` under the condition that it is the first point of its interval `I'`. The condition depends only on the partition of its class. Under it, and given the point of `X_0`, the levels of the intervals of the class are independent with law `(p_l)`, and the other classes are as before. Let `I` be the interval `n >= 1` places before `I'`, and suppose `J(I) >= I'`. Let `l` be the largest level among the `n` intervals from `I` to the one before `I'`, and let `I''` be the first of them with this level. If `I''` were good, then `J(I) <= I'' < I'`. So `I''` is bad. The probability of this is at most `Σ_l P(M_n = l) β_l`, with `M_n` the maximum of `n` independent levels. Since `Σ_n P(M_n = l) <= Σ_n (1 - p_{l+1})^n <= 1/p_{l+1}`, the expected number of such `I` is at most `Σ_l β_l/p_{l+1}`, which is finite.

So the maximal sets `[I, J(I)]` form a partition of the intervals of each class into finite blocks. The union of a block is a *final interval* `Î`. Its *final level* is the level of its last interval `J`, the largest level in the block. `J` is good. Let `e(Î)` be the first candidate of `J` that shows this. Let `σ(Î)` be the union of the `σ(I)` for `I` in the block.

**(P)** *`e(Î)` is in `σ(Î)`. If another line `ℓ_{c'}` runs through `e(Î)`, and `Î'` is the final interval of `c'` with `e(Î)` in `σ(Î')`, then the final level of `Î'` is larger than that of `Î`.* It is at least `L_{c'}(e(Î))`.

## Step 5. The exchange

Let `Y` be the set of the first points of the final intervals. For a final interval `Î` with first point `y` let `y'` be the first point of the next one on the same class, and `f(Î) = {y, y'}`. The distance of `y` and `y'` in `T` is at least 2, so `f(Î)` is not in `T`. Let `M` be the set of all `e(Î)`, `G` the set of all `f(Î)`, and `T' = (T \ M) ∪ G`. By (P) the edges `e(Î)` are different for different `Î`.

*`T'` is connected on every class of `R = R_Γ`.* By induction on the final level of `Î` the end points of `e(Î)` are connected in `T'`: they are connected by `f(Î)` and the other edges of `σ(Î)`. If one of these is in `M`, it is `e(Î')` with `Î'` on another class, and by (P) for `Î'` the final level of `Î'` is smaller.

*`T'` has no cycle.* Let `Z` be a cycle in `T'`, as a set of edges with coefficients modulo 2, and let `Î_1, ..., Î_r` be the final intervals with `f(Î_i)` in `Z`. Let `C_i = f(Î_i) ∪ σ(Î_i)`, a cycle. Then `Z + C_1 + ... + C_r` is a cycle in `T`, so it is 0, `r >= 1` and `Z = C_1 + ... + C_r`. Let `Î_j` have the largest final level. If `e(Î_j)` is in `C_i` with `i ≠ j`, then the final level of `Î_i` is larger by (P), which is impossible. So `e(Î_j)` is in `Z`. But it is not in `T'`.

So `T'` is a treeing of `R`. The edges in `G` join consecutive points of `Y` in each class. So, with `S_0` generated by `T_0 = T \ M`,

`R = R_{<g>}|_Y * S_0`,

where `R_{<g>}|_Y` is the restriction to `Y`, extended by equality outside of `Y`.

## Step 6. From `Y` to `X`

`Y` meets every class of `g`, and `μ(Y) <= 1/N_1 < 1`. `R` is ergodic, since `g` is. The union of the classes of `S_0` that do not meet `Y` is invariant under `R` and misses `Y`, so it is a null set.

For `z` outside of `Y` let `d(z)` be its distance to `Y` in `T_0`, let `p(z)` be a neighbour with `d(p(z)) = d(z) - 1`, chosen in a Borel way, and let `θ(z)` in `Y` be the point that one reaches by applying `p` until one is in `Y`. The edges `{z, p(z)}` form a forest, each component of which has exactly one point in `Y`, and the edges `{z, θ(z)}` form a forest with the same components. Replace the first in `T_0` by the second, and let `S_1` be generated by the other edges of `T_0`. Then `R = F_θ * S_1`, where `F_θ` is generated by `R_{<g>}|_Y` and the edges `{z, θ(z)}`.

For `z` outside of `Y` let `φ(z)` in `Y` be the last point of `Y` before `z` in its class. The classes of `R_{<g>}` are the sets `C ∪ φ^{-1}(C)`, and the classes of `F_θ` are the sets `C ∪ θ^{-1}(C)`, where `C` runs through the classes of `R_{<g>}|_Y`.

*There is `ψ` in `[R]` with `ψ(R_{<g>}) = F_θ`.* Take two copies `X'`, `X''` of `X \ Y`. Map the first to `Y` by `φ` and the second by `θ`. Call two points of `X' ∪ X''` equivalent if their images lie in the same class of `g`. This is a countable relation that preserves the measure. On `X'` it is the restriction of `R_{<g>}`, so it is ergodic there. The set of the `C` with `θ^{-1}(C)` empty is invariant under `g` and is not everything, so it is null; the same holds for `φ`. So almost every class meets `X'`, and the relation is ergodic. `X'` and `X''` have the same measure. So there is a Borel isomorphism from `X'` to `X''` that maps points to equivalent points. With the identity on `Y` it gives an automorphism `ψ` of `X` that maps `φ^{-1}(C)` onto `θ^{-1}(C)` for every `C`. If `ψ(z) = z'`, then `z`, `φ(z)`, `θ(z')`, `z'` are in one class of `R`. So `ψ` is in `[R]`.

Apply `ψ^{-1}` to `R = F_θ * S_1`: `R_Γ = R_{<g>} * ψ^{-1}(S_1)`. This proves the Theorem. Note that `ψ^{-1}(S_1)` has a treeing. []

## Step 7. The corollaries

**Corollary 1.** Let `C = <g>`, `G = Γ *_C B`. Let `Γ` act on `X` as in the Theorem, `R_Γ = R_C * S` with `S` treeable, and let `B` act freely on `X_B` such that `R_B` is treeable. Let `G` act on the product of the two co-induced actions. This is a pmp action. It is free: let `h ≠ 1`. If `h` fixes a coset, it acts on this coordinate of the co-induced action as a nontrivial element of `Γ` or `B`, so freely. If it moves a coset, then for a fixed point one coordinate determines another one, and this has probability 0, since `X` and `X_B` have no atoms. There are a map to `X` that commutes with `Γ` and a map to `X_B` that commutes with `B`; both are injective on orbits. So the decomposition `R_Γ = R_C * S`, the treeing of `S` and the treeing of `R_B` lift. Now

`R_G = R_Γ *_{R_C} R_B = (S * R_C) *_{R_C} R_B = S * R_B`,

and this has a treeing. `G` contains `Γ`, which is not amenable: a free product of two nontrivial groups is amenable only if both have order 2, and then every element outside the factors is conjugate to its inverse. A finitely generated non-amenable treeable group is measure equivalent to `F_2` (Gaboriau; Hjorth). An infinite amenable group is treeable by Ornstein and Weiss. []

**Corollary 2.** `Γ` is torsion-free. If `g` were conjugate to `g^{-1}`, the group `E` in (0) would be infinite dihedral and contain elements of order 2. So `g` satisfies the conditions. `Γ` is treeable (Lemma 1). By (0) the centralizer of `g` is `<g>`. So `Γ *_{<g>} Z^n`, with `g` a member of a basis of `Z^n`, is an extension of a centralizer of the limit group `Γ`, and hence a limit group; the double embeds in `Γ *_{<g>} Z^2`, so it is one too. Use Corollary 1 with `B = Z^n` and `B = Γ`. []

**The example `g = a t b t^2`.** Let `Γ = Z^2 * <t>` with the basis `a, b` of `Z^2`, written additively below. We show that `g` is not of the form `γ_0 γ_1` or `γ u δ u^{-1}` of the two known results, for any decomposition `Γ = Γ_0 * Γ_1` or `Γ = Γ_0 * <u>`. Both factors are nontrivial, since they contain elements of infinite order. By the theorems of Grushko and Kurosh there is an automorphism of `Γ` that maps `Z^2` and `<t>` to the two factors, in one of the two orders; if the second factor is `<u>`, only one order is possible. So we have to show that no automorphism maps `g` to an element `x t^r` with `x ≠ 0` in `Z^2` and `r ≠ 0`, or to `x t y t^{-1}`, or to a conjugate of these. The automorphisms of `Γ` are generated by the inner ones, the automorphisms of `Z^2`, `t -> t^{-1}`, and `t -> v t w` with `v`, `w` in `Z^2` (Fouxe-Rabinovitch). All of them preserve the exponent sum of `t` up to sign. It is 3 for `g` and 0 for `x t y t^{-1}`; so this form does not occur, and `r = 3` or `r = -3`. An element in which `t` occurs only with positive exponents is conjugate to `x_1 t x_2 t ... x_r t`, with `x_i` in `Z^2`, and the list of the `x_i` is determined up to rotation. The automorphism `t -> v t w` adds `v + w` to every `x_i`. For `g` the `x_i` are `a, b, 0`, up to rotation, and for `x t^3` they are `x, 0, 0`. In the first case the three elements are different, in the second two of them are equal. None of the automorphisms above changes this; `t -> t^{-1}` leads to words with negative exponents only, for which the same holds. So `g` is not of the two forms. The three elements are different, so `g` is not a proper power.

*Larger groups do not help.* (This was found by the reader named on the claim page.) The two known results give free factors for every action, and such a free factor of a group `Δ` is also one of each group between it and `Δ` (Lemma 5.17 of the paper named there). So one may ask whether `g` is of one of the two forms in a larger group `Δ = Γ_0 * Γ_1` or `Δ = Γ_0 * <u>`, `Γ <= Δ`. It is not. Let `Δ` act on the Bass-Serre tree of this decomposition. If `g` is conjugate to `γ_0 γ_1` or `γ u δ u^{-1}`, its translation length is 2. `Γ` acts on the tree with trivial edge stabilizers, so `Γ` is the free product of the vertex groups of the quotient graph and the fundamental group of this graph. `Z^2` is one of the vertex groups, and the rest is infinite cyclic. The axis of `g` gives a closed path of length 2 in the quotient graph. It cannot run twice through a loop in the same direction: for `Γ_0 * Γ_1` the tree is bipartite, so there is no loop, and for `γ u δ u^{-1}` the two edges have opposite directions. If it runs through one edge and back, both turns need a nontrivial vertex group. So `g` is conjugate to `x v^r` or to `x v y v^{-1}` with `x`, `y` in `Z^2` for a decomposition `Γ = Z^2 * <v>`, up to an automorphism, and this was excluded above. If it runs through two different edges, it goes once around the only circuit of the graph, and the other vertex group on it is trivial. So `g = x v` for a decomposition of this kind, and the exponent sum of `t` in `g` would be 1 or -1. []

## Step 8. The Proposition

Let `e` be an edge of `T` with two infinite sides `V` and `V'`. We identify the class of `e` with `G`. An edge from `y` to `sy` of the Cayley graph of `G` for `Σ` joins `V` and `V'` exactly if `e` lies on the path in `T` from `y` to `sy`. If there were only finitely many such edges, one could remove them from the Cayley graph, and there would be infinite components in `V` and in `V'`. So `G` would have more than one end. This proves the first statement.

Suppose that almost every edge has a finite side. The other side is infinite, since `G` is infinite. Direct every edge towards its infinite side. If two edges at a vertex `v` were directed away from `v`, the finite side of the first would contain the infinite side of the second. So each vertex has at most one edge that leads away, and `R_G` is generated by a Borel function that is defined on a part of the space. Such a relation is hyperfinite (Dougherty, Jackson and Kechris). So `G` is amenable, a contradiction. This proves the second statement.

The integral over the edges `e` of the number of pairs `(y, s)` is the sum over `s` in `Σ` of the integrals of the distances from `x` to `sx`. By the first two statements it is infinite. QED
