---
rg: 2
id: deep-dead-ends-for-every-generating-set-proof
kind: route
title: "Glue a whole sphere of points close to 1, by small cancellation over a hyperbolic group"
target: deep-dead-ends-for-every-generating-set
requires: []
---

**The idea.** Let `G` be a hyperbolic group with a finite generating set `S`, and `R` a large number. Take a new element `x`. For each `z` of length `R` choose a long, irregular element `u_z`, all of about the same length `L`, much larger than `R`, and add the relations `x z = u_z`. Now all points at distance `R` from `x` have length at most about `L`. But the shortest way to `x` itself is to go to one of these points first and then to walk `R` more steps. So `x` has length about `L + R`, and every way out of `x` leads back by about `R`. If the `u_z` have small cancellation, the new group is again hyperbolic. So the step can be repeated, for one generating set after another.

**Conventions.** Generating sets are finite, and we close them under inverses. `|g|_S` is the word length and `B_S(r)` the ball. Paths are edge paths in Cayley graphs, and a geodesic word is a word that labels a geodesic. `(p|q) = (|p| + |q| - |p^-1 q|)/2` is the Gromov product, so that `|p^-1 q| = |p| + |q| - 2 (p|q)`. The retreat depth `rd_S(g)` is the least `d ≥ 0` such that `g` lies in an infinite component of the Cayley graph without `B_S(|g|_S - d - 1)`.

**What is cited.**

* [OOS] A. Olshanskii, D. Osin, M. Sapir, *Lacunary hyperbolic groups*, arXiv:math/0701365: Definitions 4.2 and 4.3 and Lemma 4.6 (numbers counted by us in the source).
* [Os] D. Osin, *Small cancellations over relatively hyperbolic groups and embedding theorems*, arXiv:math/0411039: Definition 4.2 and Lemma 6.3 (numbers counted by us in the source).
* [DGO] F. Dahmani, V. Guirardel, D. Osin, *Hyperbolically embedded subgroups and rotating families in groups acting on hyperbolic spaces*, arXiv:1111.7048: Theorem 2.24 and Proposition 2.10 (numbers counted by us in the source).
* [Si] A. Sisto, *Quasi-convexity of hyperbolically embedded subgroups*, arXiv:1310.7753.

## 1. Small cancellation over a hyperbolic group

Let `H` be a hyperbolic group with finite generating set `A`, and let `δ` be such that all geodesic triangles in its Cayley graph are `δ`-thin (each side is in the `δ`-neighbourhood of the two others). Let `𝓡` be a finite set of words in `A`, closed under inverses and cyclic shifts, and `H_1 = H/<<𝓡>>`.

A subword `U` of `R ∈ 𝓡` is an *ε-piece* if there is `R' ∈ 𝓡` with `R ≡ UV`, `R' ≡ U'V'`, `U' = YUZ` in `H` for some `Y, Z` of length at most `ε`, and `YRY^-1 ≠ R'` in `H`. The condition `C(ε, μ, ρ)` says: all words in `𝓡` are geodesic in `H` and have length at least `ρ`, and `max(|U|, |U'|) < μ |R|` for each ε-piece `U` of each `R`. The condition `C_1(ε, μ, ρ)` says in addition: if `R ≡ U V U' V'` with `U' = Y U^(±1) Z` in `H` and `|Y|, |Z| ≤ ε`, then `max(|U|, |U'|) < μ |R|`. (In [Os] this is `C_1(ε, μ, λ, c, ρ)` with `λ = 1`, `c = 0`.) The conditions become stronger if `μ` gets smaller, or `ε` or `ρ` larger.

**Fact 1** ([OOS], Lemma 4.6). Let `ε ≥ 2δ`, `0 < μ ≤ 0.01`, `ρ > 10^6 ε/μ`, and let `𝓡` satisfy `C(ε, μ, ρ)`. Then `H_1` is hyperbolic. Let `Δ` be a van Kampen diagram over `H_1` with the least number of `𝓡`-cells for its boundary word, whose boundary is a product of at most 12 paths with labels geodesic in `H`. If `Δ` has an `𝓡`-cell, then it has an `𝓡`-cell `Π` with disjoint `ε`-contiguity subdiagrams to these paths whose contiguity degrees have a sum greater than `1 - 23μ`.

This means: for each of the boundary paths `q` (some may be missing) there are an arc `t` of `∂Π` and a subpath `q'` of `q` with `q' = s t s'` in `H`, where `|s|, |s'| ≤ ε` and `t` is read in the suitable direction, and the lengths of the arcs `t` add up to more than `(1 - 23μ)|∂Π|`.

**Fact 2** ([Os], Lemma 6.3). There are `μ, ε, ρ`, depending on `H` and `A` only, such that if `𝓡` satisfies `C_1(ε, μ, ρ)`, then each element of finite order in `H_1` is the image of an element of finite order in `H`. In particular `H_1` is torsion-free if `H` is. (The paper is about relatively hyperbolic groups. We use it for `H` as a group that is hyperbolic relative to the trivial subgroup; then the alphabet there is `A`.)

## 2. The gluing lemma

Let `G` be a hyperbolic group with finite generating set `S`, let `H = G * <x>` with `x` of infinite order, and `A = S ∪ {x, x^-1}`. `H` is hyperbolic. For elements of `G`, the length in `A` is the length in `S`. The Cayley graph of `H` is made of copies of the Cayley graph of `G`, one for each coset `hG`, joined by the edges with label `x`; if each copy is shrunk to a point, one gets a tree. So:

**(T)** each `x`-edge separates the graph. If `hG ≠ h'G`, there is one vertex of `hG` through which all paths from `hG` to `h'G` pass.

Let `y_1, ..., y_N` be elements of `G`, let `V_i` be a geodesic word in `S` for `y_i^-1`, and let `𝓡` consist of all cyclic shifts of the words `x V_i` and of their inverses. They are geodesic in `H`, since `|g x^(±1) g'|_A = |g|_S + 1 + |g'|_S` for `g, g'` in `G`. The relation `x V_i = 1` says `x = y_i`. So

`G' := H/<<𝓡>> = G/<<y_i = y_j for all i, j>>`,

and `x` is the common image of the `y_i`.

**Lemma 1.** Let `ε ≥ max(2δ, 1)`, `0 < μ ≤ 1/1000`, `ρ > 10^6 ε/μ`, let `𝓡` satisfy `C(ε, μ, ρ)`, and let `max |y_i|_S ≤ 2 min |y_i|_S`. Put `m = min |y_i|_S`. Then

(a) each nontrivial `h` in `H` with `|h|_A ≤ (m+1)/2` has nontrivial image in `G'`;

(b) `|x|_S = m` in `G'`.

*Proof.* The cells have boundary length `|∂Π| = |y_i|_S + 1` for some `i`. This is at least `m + 1 ≥ ρ` and at most `2m + 1`.

(a) Let `h ≠ 1` be trivial in `G'`, and `w` a geodesic word for `h`. A minimal diagram with boundary `w` has an `𝓡`-cell. By Fact 1 there are an arc `t` of some `∂Π` with `|t| ≥ (1 - 23μ)|∂Π|` and a subword `w'` of `w` with `w' = s t s'`. As `t` and `w'` are geodesic, `|w| ≥ |t| - 2ε > (m+1)/2`.

(b) `x = y_i` in `G'`, so `|x|_S ≤ m`. Let `v` be a shortest word in `S` that represents `x` in `G'`. So `|v| ≤ m`. As a word that is geodesic in the quotient `G'` of `G`, `v` is geodesic in `G`, and so in `H`. Take a minimal diagram with boundary `v x^-1`. It has an `𝓡`-cell, since `x` is not in `G`. We apply Fact 1 to the two boundary paths `v` and `x^-1`. The arc of `Π` that belongs to the path `x^-1` has length at most `1 + 2ε < μρ`. So there are an arc `t` of `∂Π` with

`|t| ≥ (1 - 24μ)|∂Π|`

and a decomposition `v = v_1 v_2 v_3` with `v_2 = s t s'` in `H`, `|s|, |s'| ≤ ε`.

*The arc lies in `G`, up to its ends.* Look at the path of `v` in the Cayley graph of `H` that starts at 1. It stays in the coset `G`. The path `t` starts and ends at distance at most `ε` from `G`. It contains at most one `x`-edge. If it contains none, it lies in one coset `hG`. If `hG ≠ G`, both ends of `t` are within `ε` of the one vertex from (T), so `|t| ≤ 2ε`, which is wrong. So `t` lies in `G`; put `t_0 = t`. If it contains an `x`-edge `e`, then `t = t' e t''`, where `t'` and `t''` are in two different cosets. Suppose that none of them is `G`. The graph without `e` has two parts, and we may assume that `G` and the coset `h'G` of `t''` are in the same one (otherwise exchange `t'` and `t''`). A shortest path from the free end of `t'` to `G` passes through `e`, and then through the vertex `w` of `h'G` from (T). So `|t'| + 1 ≤ ε`, and the end of `e` in `h'G` is within `ε` of `w`. The free end of `t''` is within `ε` of `w` as well. So `|t| ≤ 3ε`, which is wrong. So one of the two cosets is `G`, say that of `t''`; put `t_0 = t''`. As before, `|t'| + 1 ≤ ε`. In all cases

`v_2 = r t_0 r'`,  with `r, r'` in `G`, `|r|, |r'| ≤ 2ε`, `|t_0| ≥ |t| - ε`,

and `t_0` is a subword of `V_i` or of `V_i^-1` for some `i`.

*First case: `t_0` is a subword of `V_i^-1`*, the geodesic word for `y_i`. So `y_i = α t_0 β` with `|α| + |β| = |y_i|_S - |t_0|`. In `G'`

`x = v = v_1 r t_0 r' v_3 = g y_i g' = g x g'`,  with `g = v_1 r α^-1` and `g' = β^-1 r' v_3` in `G`.

We estimate the lengths. `|α| + |β| ≤ |∂Π| - |t_0| ≤ 24μ|∂Π| + ε`. Also `|v_2| ≥ |t_0| - 4ε`, so `|v_1| + |v_3| ≤ m - |t_0| + 4ε ≤ |y_i|_S - |t_0| + 4ε = |α| + |β| + 4ε`. So

`|g|_S + |g'|_S ≤ 2(|α| + |β|) + 8ε ≤ 48μ|∂Π| + 10ε ≤ 49μ|∂Π| ≤ 49μ(2m+1)`,

and `x^-1 g x g'`, which is trivial in `G'`, has length at most `2 + 49(2m+1)/1000 ≤ (m+1)/2` in `H`. (Note `m + 1 ≥ ρ > 10^9`.) By (a) it is trivial in `H = G * <x>`. So `g = 1` and then `g' = 1` in `G`. So, now in `G`,

`v = v_1 r t_0 r' v_3 = g α t_0 β g' = y_i`,

and `|v| ≥ |y_i|_S ≥ m`.

*Second case: `t_0` is a subword of `V_i`.* In the same way `y_i^-1 = α t_0 β` and `x = g y_i^-1 g' = g x^-1 g'` in `G'`, with the same estimate. So `x^-1 g x^-1 g'` is trivial in `H`. This is impossible, since the homomorphism `H -> Z` with `G -> 0`, `x -> 1` maps it to `-2`. ∎

## 3. Irregular elements

From now on `G` is a torsion-free hyperbolic group that is not cyclic. We fix a finite generating set `S`.

**A free subgroup.** By [DGO], Theorem 2.24, `G` has a hyperbolically embedded free subgroup `P = <a, b>` of rank 2. (The theorem gives `F_2 × K`, where `K` is the largest finite normal subgroup; here `K = 1`. It applies, since the maximal cyclic subgroups of `G` are hyperbolically embedded, infinite and proper.) By [DGO], Proposition 2.10, `P ∩ gPg^-1` is finite for `g` outside `P`, so it is trivial. By [Si], Theorem 2, there is a constant `C` such that all geodesics of `G` between points of `P` stay at distance at most `C` from `P`. Hence `P` is undistorted: go along a geodesic of `G` from `1` to `p` in unit steps, and choose for each point on it a point of `P` at distance at most `C`, with `1` and `p` themselves at the ends. Two consecutive choices differ by an element of `P` of length at most `2C + 1` in `G`. There are finitely many such elements, so `|p|_P` is at most a constant times `|p|_S`. So there are `λ_0` in `(0, 1]`, `c_0 ≥ 0` with

`λ_0 |p|_P - c_0 ≤ |p|_S ≤ κ_0 |p|_P`  for `p` in `P`,  `κ_0 := max(|a|_S, |b|_S)`,

where `|p|_P` is the length of the reduced word in `a, b`. We also draw the path of this reduced word from `g` to `gp` through the vertices `g p'` (`p'` a prefix of `p`). It is a quasi-geodesic for which consecutive vertices are at distance at most `κ_0`. So there is a number `θ_0` such that this path and each geodesic from `g` to `gp` are in the `θ_0`-neighbourhoods of each other.

**(M)** For each `θ` there is a number `C(θ)` such that, if `gP ≠ g'P`, then any two elements of `gP` within distance `θ` of `g'P` have distance at most `C(θ)`.

*Proof.* We may take `g = 1`. Let `p_1, p_2` in `P` be within `θ` of elements `g'q_1`, `g'q_2` of `g'P`. The two paths in `P` and `g'P` that join `p_1` to `p_2` and `g'q_1` to `g'q_2` are quasi-geodesics with fixed constants, and their ends are close. So there is `θ'`, depending on `θ` only, such that each vertex `p(i)` of the first is within `θ'` of a vertex `g'q(i)` of the second. If the first path has more vertices than `B_S(θ')` has elements, there are `i ≠ j` with `p(i)^-1 g'q(i) = p(j)^-1 g'q(j) =: f`. Then `g' = p(i) f q(i)^-1 = p(j) f q(j)^-1`, so `p(j)^-1 p(i) = f q(j)^-1 q(i) f^-1`. This is not 1 and lies in `P ∩ fPf^-1`. So `f` is in `P`, and `g'` is in `P`, a contradiction. ∎

**The last letter.** There is a number `c_1`, depending on `G, S, a, b` only, with this property: for each word `w` in `a, b` without inverse letters and each `y` in `G`, at least one of `u = wa` and `u = wb` has `(u^-1 | y) ≤ c_1`.

*Proof.* The word `w a b^-1 w^-1` is reduced. So the path in `P` from `(wa)^-1` to `(wb)^-1` passes through 1, and a geodesic between these elements passes within `θ_0` of 1. Hence `((wa)^-1 | (wb)^-1) ≤ θ_0`. By hyperbolicity there is a constant `δ'` with `min{ (p|y), (y|q) } ≤ (p|q) + δ'` for all `p, q, y`. Take `c_1 = θ_0 + δ'`. ∎

Let `K` be the least integer that is at least `3κ_0 + 2c_1`. **This number depends on `G, S, a, b` only.**

**Lemma 2.** Let `R ≥ 1`, and let `Z` be the set of all `z` in `G` with `|z|_S = R`. Let `H = G * <x>` as in section 2. For all `ε, μ, ρ > 0` and `L_0` there are `L ≥ L_0` and elements `y_z` (`z` in `Z`) of `G` with

1. `L + R - K ≤ |y_z|_S ≤ L + R + K`,
2. `|y_z z|_S ≤ L + K`,
3. the set `𝓡` of all cyclic shifts of `(x V_z)^(±1)`, with `V_z` a geodesic word for `y_z^-1`, satisfies `C_1(ε, μ, ρ)` over `H`.

*Proof.* We may assume `μ < 1`. *Construction.* Let `N` be the number of elements of `Z`. We choose a large number `m`, and then a much larger `T ≥ Nm`. For each `z` in `Z` we take a word

`W_z = b a^(n(z,1)) b a^(n(z,2)) ... b a^(n(z,m))`,

where the `Nm` exponents `n(z,j)` are different integers in `[T, 2T]`. Let `L = floor(λ_0 m T - c_0)`. As `|W_z|_S ≥ λ_0 m(T+1) - c_0 ≥ L`, there is a shortest prefix `w_z` of `W_z` with `|w_z|_S ≥ L`. So `L ≤ |w_z|_S ≤ L + κ_0`. Let `u_z` be `w_z a` or `w_z b`, such that `(u_z^-1 | z^-1) ≤ c_1`. So `L - κ_0 ≤ |u_z|_S ≤ L + 2κ_0`. Put

`y_z := u_z z^-1`.

Then `y_z z = u_z` gives 2. And `|y_z|_S = |u_z|_S + R - 2(u_z^-1 | z^-1)` lies between `L - κ_0 + R - 2c_1` and `L + 2κ_0 + R`. This is 1.

*Common subwords.* **(W)** If a word of length at least `4T + 4` is a subword of `u_z` and of `u_(z')`, then `z = z'`, and it stands at the same place in both. Indeed, without its last letter it is a subword of `w_z` and of `w_(z')` of length at least `4T + 3`. In a prefix of `W_z`, each `2T + 1` consecutive letters contain a `b`. So the word contains two letters `b`, and so a subword `b a^n b` with `n = n(z,j)`. The number `n` determines `z`, `j` and the place.

*Close pieces.* From now on, `D_1, D_2, ...` are numbers that depend on `G, S, a, b, R, ε, μ` but not on `m`, `T` and `L`. For a vertex `g` of the Cayley graph of `H` let `p(g,z)` be the geodesic path from `g` to `g y_z` with label `V_z^-1`. It lies in the coset `gG`. Let `q(g,z)` be the path of the reduced word `u_z` from `g` to `g u_z` in `gP`. As `g u_z` has distance `R` from `g y_z`, each vertex of `p(g,z)` is within `D_0 := δ + R + θ_0 + 1` of a vertex of `q(g,z)` (use the triangle with corners `g, g u_z, g y_z`).

**(P)** Let `η ≥ 0` be a number that depends only on `G, S, a, b, R, ε`. Then there is `D_1` with the following property. Let `p_1` be a subpath of `p(g,z)` and `p_2` a subpath of `p(g',z')`, both possibly traversed backwards, whose starting points have distance at most `η` and whose end points have distance at most `η`. Suppose `gG = g'G`, and that `p_1` has length at least `D_1 + 2κ_0(4T + 4)`. Then `g = g'`, `z = z'`, and `p_1` and `p_2` traverse this path in the same direction.

*Proof of (P).* Let `A, B` be the ends of `p_1`, and `A', B'` those of `p_2`. Let `A_1, B_1` be vertices of `q(g,z)` near `A, B`, and `A_2, B_2` vertices of `q(g',z')` near `A', B'`, as above. Then `A_1, A_2` have distance at most `θ := 2D_0 + η`, and so have `B_1, B_2`. The distance of `A_1` and `B_1` is at least `|p_1| - θ`. By (M), if `D_1` is large, `gP = g'P`. This coset is, with the edges `a, b`, a tree. In it `A_1, A_2` have distance at most `D_2`, and so have `B_1, B_2`, while `A_1, B_1` have distance at least `(|p_1| - θ)/κ_0`. The geodesic from `A_1` to `B_1` in the tree is a subpath of `q(g,z)` or of its inverse, and that from `A_2` to `B_2` is a subpath of `q(g',z')` or of its inverse. Two geodesics in a tree with ends at distance at most `D_2` have a common subpath, traversed in the same direction, of length at least the length of the first minus `2D_2`. So there is a common subpath of length at least `4T + 4`, if `D_1` is large. `u_z` and `u_(z')` have no inverse letters. So the direction in which the letters are positive is the direction of `q(g,z)` and also that of `q(g',z')`. By (W), `z = z'`, and the common subpath stands at the same place in both paths. So `g = g'`. It remains to compare the directions of `p_1` and `p_2`. We know that `A_1, B_1` and `A_2, B_2` lie on `q(g,z)` in the same order. If `A` comes before `B` on `p(g,z)`, then `B` is further from `g` than `A` by `|p_1|`, so `B_1` is further from `g` than `A_1` by at least `|p_1| - 2D_0`. Then `B_1` comes after `A_1` on `q(g,z)`: a vertex of this path that comes before `A_1` is within `θ_0` of a geodesic from `g` to `A_1`, and so not further from `g` than `A_1` by more than `θ_0`. So the order of `A, B` on `p(g,z)` is that of `A_1, B_1` on `q(g,z)`, and the same holds for `A', B'` and `A_2, B_2`. ∎

*The conditions.* All words in `𝓡` are geodesic, as we saw, and have length at least `L + R - K + 1`.

(In this part `R` is still the radius, and `R_1, R_2` are relators.) Let `U` be a subword of `R_1` in `𝓡`, `U'` a subword of `R_2` in `𝓡`, and `U' = Y U^σ Z` in `H`, `σ = ±1`, `|Y|, |Z| ≤ ε`. Draw geodesic paths `π` with label `U^σ` and `π'` with label `U'` such that the starting points are at distance at most `ε` and the end points too. Each contains at most one `x`-edge. Put `c = ε + 2δ + 1`. By thin quadrangles each vertex of one of them is within `c` of a vertex of the other. We remove the `x`-edge of `π` and keep the longer of the two parts, `κ`. It has length at least `(|U| - 1)/2` and lies in one coset `hG`. Let `A, B` be its ends, in the direction of `π`, and let `A'', B''` be vertices of `π'` within `c` of `A, B`. If `o_1, o_2` are the starting points of `π, π'`, then the distances of `B''` and `A''` from `o_2` differ by at least `|κ| - 2ε - 2c`. So, if `U` is long, `A''` comes before `B''` on `π'`. By a thin quadrangle again, each vertex of `π'` between `A''` and `B''` is within `c' = c + 2δ + 1` of `κ`, and so of `hG`. This subpath of `π'` has at most one `x`-edge, so at most two parts, each in one coset. By (T), a part in a coset other than `hG` has length at most `2c'`. So, if `U` is long, one part is in `hG`; we drop the other one. In this way we get, if `|U|` is larger than some `D_3`, subpaths `p_1` of `π` and `p_2` of `π'` in the same coset `hG`, which run in the directions of `π` and `π'`, with starting points at distance at most `η` and end points at distance at most `η`, and

`|p_1| ≥ |U|/2 - D_3`.

Here `η` and `D_3` depend only on `ε` and `δ`. The label of `p_1` is, up to inversion, a subword of some `V_z`; so `p_1` is a subpath of a path `p(g,z)` with `gG = hG`, possibly backwards. In the same way `p_2` is a subpath of a path `p(g',z')` with `g'G = hG`.

Now suppose that `max(|U|, |U'|) ≥ μ |R_1|`. As `|U|` and `|U'|` differ by at most `2ε`, `U` is long if `T` is large, and

`|p_1| ≥ μ(L + R - K)/2 - D_4 ≥ μ λ_0 m T/2 - D_5`.

We choose `m ≥ 20κ_0/(μλ_0)`. Then for all large `T` this is at least `D_1 + 2κ_0(4T+4)`, and (P) applies: `g = g'`, `z = z'`, and `p_1` and `p_2` traverse `p(g,z)` in the same direction, say with sign `τ`: `τ = 1` if from `g` to `g y_z`.

*ε-pieces.* Here `σ = 1`, `U` and `U'` are the initial subwords of `R_1` and `R_2`. Let `o_1` and `o_2` be the starting points of `π` and `π'`, so that `o_1 = o_2 Y`. Let `r = V_z^-1 x^-1`, the relator read from `g` in the direction of `p(g,z)`. We claim `R_1 = E_1 r^τ E_1^-1` in `H` with `E_1 = o_1^-1 g`. If `τ = 1`, then `r ≡ A_1 A_2` and `R_1 ≡ A_2 A_1`. Follow the word `R_1` from `o_1`. If `p_1` is in the part `A_2`, then `o_1 = g A_1`, so `E_1 = A_1^-1`; if it is in the part `A_1`, then `g = o_1 A_2`, so `E_1 = A_2`. In both cases `E_1 r E_1^-1 = A_2 A_1`. If `τ = -1`, then `r^-1 ≡ x V_z ≡ B_1 B_2` and `R_1 ≡ B_2 B_1`. The path `V_z` from `g y_z` ends at `g`. If `p_1` is in the part `B_2`, then `g = o_1 B_2`, and `E_1 = B_2`. If it is in the part `B_1`, then `g = o_1 B_2 B_1 B_2`, and `E_1 = B_2 B_1 B_2`. In both cases `E_1 r^-1 E_1^-1 = B_2 B_1`. (If `A_2` or `B_2` is empty, the same formulas hold.) So the claim is true. In the same way `R_2 = E_2 r^τ E_2^-1` with `E_2 = o_2^-1 g = Y o_1^-1 g = Y E_1`. So `R_2 = Y R_1 Y^-1` in `H`, and `U` is not an `ε`-piece. This proves `C(ε, μ, ρ)`, if `T` is so large that `L + R - K + 1 ≥ ρ`.

*The second condition.* Here `U` and `U'` are disjoint subwords of the same word `R_1`, which contains one `x^(±1)` and each letter of `V_z^(±1)` once. By (P), `p_1` and `p_2` are subpaths of the same geodesic `p(g,z)`, with the same direction, and with ends at distance at most `η`. As `|p_1| > 2η`, they have a common edge. This edge stands for one place in the word `V_z`, and this place would belong to `U` and to `U'`. This is a contradiction.

Finally `L ≥ L_0` for large `T`. ∎

## 4. One step

**Theorem 1.** Let `G` be a torsion-free hyperbolic group that is not cyclic, `S` a finite generating set, `d ≥ 0`, and `M` a finite subset of `G`. Then `G` has a quotient `G'` that is again a torsion-free hyperbolic group and not cyclic, such that `G -> G'` is injective on `M`, and there are `x` in `G'` and `R ≥ 1` with

`|x z|_S ≤ |x|_S - d - 1`  for all `z` in `G'` with `|z|_S = R`.   (∗)

*Proof.* Let `K` be the number from section 3, and `R := 2K + d + 1`. Choose `μ, ε, ρ` such that the assumptions of Lemma 1 on them and those of Fact 2 hold for `H = G * <x>`. (Take the smaller `μ` and the larger `ε`, and then `ρ` large enough for both; the conditions only become stronger.) Take the `y_z` from Lemma 2, with `L_0` so large that `L_0 ≥ R + 3K` and that `a b a^-1 b^-1` and all `h^-1 h'` with `h, h'` in `M` have length less than `L_0/2`. As `R > K`, `min |y_z|_S ≥ L`, and `max |y_z|_S ≤ L + R + K ≤ 2 min |y_z|_S`. Let `G'` be the group of Lemma 1. It is hyperbolic by Fact 1 and torsion-free by Fact 2. By Lemma 1(a), `G -> G'` is injective on `M`, and `ab ≠ ba` in `G'`. So `G'` is not cyclic.

By Lemma 1(b), `|x|_S = min |y_z|_S ≥ L + R - K` in `G'`. If `z'` in `G'` has length `R`, it is the image of some `z` in `G` with `|z|_S = R`. In `G'` we have `x z' = y_z z`, so `|x z'|_S ≤ L + K = (L + R - K) - d - 1 ≤ |x|_S - d - 1`. ∎

**(∗) gives a deep dead end.** Let (∗) hold in some infinite group. Each path from `x` that reaches distance `R` from `x` passes through a point `xz` with `|z|_S = R`, and this point is in `B_S(|x|_S - d - 1)`. So the component of `x` in the Cayley graph without this ball is contained in the ball of radius `R - 1` about `x`, and is finite. The same is then true for all smaller `d`. So `rd_S(x) > d`.

**(∗) can be seen in a finite ball.** Suppose that (∗) holds in `G`, and `G -> Γ` is a surjection that is injective on `B_S(|x|_S)`. Then (∗) holds in `Γ`, for the image of `x` and the same `R`, `d`: the length of `x` does not drop, the lengths of the `xz` do not grow, and each element of length `R` in `Γ` is the image of an element of length `R`.

## 5. All generating sets at once

**Theorem 2.** Let `G` be a torsion-free hyperbolic group that is not cyclic, and `M` a finite subset. Then `G` has an infinite quotient `Γ`, with `G -> Γ` injective on `M`, such that for each finite generating set `S` of `Γ` the retreat depth `rd_S` is unbounded on `Γ`.

*Proof.* Fix a finite generating set `X` of `G`, with free group `F(X)`. Let `(S_1, d_1), (S_2, d_2), ...` be a list of all pairs of a finite subset of `F(X)` and a natural number, in which each pair occurs infinitely often. Let `G_0 = G`. Suppose that `G_(i-1)` is given, a torsion-free hyperbolic group and not cyclic. If the image of `S_i` does not generate `G_(i-1)`, let `G_i = G_(i-1)`. If it does, let `G_i` be the quotient from Theorem 1 for this image, `d_i`, and a finite set `M_i` that contains the image of `M`, the ball `B_X(i)`, and for each earlier step `j < i` at which Theorem 1 was used, with element `x_j`, the ball `B_(S_j)(|x_j|)`; here all these are taken in `G_(i-1)`. Let `Γ` be the direct limit of the `G_i`.

All maps `G_(i-1) -> G_i` are injective on the image of `M` and on `B_X(i)`. So `G -> Γ` is injective on `M`. The set `B_X(n)` of `G_n` is mapped injectively to all later groups and so to `Γ`; it has more than `n` elements, since `G_n` is infinite. So `Γ` is infinite. For each `j` at which Theorem 1 was used, the ball `B_(S_j)(|x_j|)` of `G_j` is mapped injectively to all later groups, and so to `Γ`. (By induction the length of `x_j` does not change, and the image of the ball is the ball of the next group.) So (∗) holds in `Γ` for the image of `x_j`, for `S_j` and `d_j`.

Let `S` be a finite generating set of `Γ`, lifted to a finite subset of `F(X)`, and `d` a number. Each of the finitely many elements of `X` is in `Γ` equal to a word in `S`. This is then true in `G_i` for all large `i`, so `S` generates `G_i` for all large `i`. Choose such an `i` with `(S_i, d_i) = (S, d)`. At this step Theorem 1 was used. So `Γ` has an element `x` with `rd_S(x) > d`. ∎

**Theorem 3.** Let `k ≥ 2`, and let `𝓗_k` be the closure, in the compact space of groups with `k` marked generators, of the set of torsion-free hyperbolic groups that are not cyclic. All groups in `𝓗_k` are infinite. Those that have unbounded retreat depth for each finite generating set form a dense `G_δ` subset of `𝓗_k`.

*Proof.* A finite group is an isolated point of the space of marked groups. So it is not in the closure of a set of infinite groups.

Let `S` be a finite subset of the free group `F_k` and `d` a number. Let `𝓖_S` be the set of all groups in `𝓗_k` that are generated by the image of `S`. It is open, since finitely many equations witness that `S` generates. Let `𝓟_(S,d)` be the set of all groups in `𝓖_S` that contain an element `x` with `rd_S(x) > d`. This inequality says that the component of `x` in the Cayley graph without `B_S(|x|_S - d - 1)` is finite, or, what is the same, that there is `R` such that

(∗∗) each path in the Cayley graph from `x` to a point at distance `R` from `x` meets `B_S(|x|_S - d - 1)`.

For a given word for `x`, a given `R` and a given value of `|x|_S`, (∗∗) can be seen in a finite ball. So `𝓟_(S,d)` is open. The set `(𝓗_k ∖ 𝓖_S) ∪ 𝓟_(S,d)` is the union of a closed and an open set, so it is a `G_δ`. The intersection of these sets over all `S` and `d` is the set of the groups in the theorem.

By Baire's theorem it is enough to show that each of these sets is dense. Let `𝓤` be open in `𝓗_k` and not empty. It contains a torsion-free hyperbolic group `G` that is not cyclic. If `S` does not generate `G`, then `G` is in `𝓗_k ∖ 𝓖_S`. If `S` generates `G`, take `G'` from Theorem 1 for `S`, `d` and a large ball `M` of `G`. It is in `𝓤` and in `𝓟_(S,d)`. ∎

## 6. What the proof uses

Hyperbolicity is used in sections 1 to 4 only. Section 5 uses Theorem 1 and is otherwise general: if a property of a pair (group, generating set) can be seen in a finite ball, and if near each marked group of some class there is another one of the class with the property for the *same* marking, then almost all groups in the closure of the class have the property for *all* generating sets at once.
