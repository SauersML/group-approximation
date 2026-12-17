---
rg: 2
id: free-lattice-odometers-meet-the-integral-test-proof
kind: route
title: "Stack cubes along the Voronoi cells of one odometer, then of the other, and match two fillings by the marriage theorem"
target: free-lattice-odometers-meet-the-integral-test
requires:
  - integral-test-for-random-primitives
---

Only Theorem 3 uses the page in `requires` (its Theorem 1). The construction for Theorems 1 and 2 is self-contained.

**Notation.** `G = Z^n`, `H = Z^m`, `n >= m >= 1`, `p = m/n <= 1`. `C` is a constant that depends only on `n` and `m` and may change from line to line. Distances are Euclidean in `R^n` and `R^m`; `|g|` is the sum of the absolute values of the coordinates. A *cube of side `N`* in `Z^d` is a translate of `[0,N)^d ∩ Z^d`. Cubes of side `N` with corners in `N Z^d` are called *standard*. "Fraction of a finite set" means proportion of its points.

## 1. Cutting a large cube along a lattice

Let `Γ` be a subgroup of finite index in `Z^d`, and let `w = w(Γ)` be half the length of a shortest nonzero vector of `Γ`. If `Γ_1 ⊃ Γ_2 ⊃ ...` have intersection 0, then `w(Γ_i) -> ∞`, since a ball contains only finitely many vectors.

Let `F` be the Voronoi cell of `Γ`, the set of points of `R^d` that are at least as close to 0 as to any other point of `Γ`. It is a compact convex polytope and contains the ball of radius `w` around 0. Its translates `F + λ`, `λ` in `Γ`, cover `R^d` and have disjoint interiors. The *walls* are the union `W_0` of all `∂F + λ`.

**(1.1)** *The points of `F` at distance less than `r` from `∂F` have at most the fraction `dr/w` of the volume.* Let `0 < s <= 1` and `x = (1-s)y` with `y` in `F`. For a unit vector `u` we have `x + s w u = (1-s) y + s (w u)`, which lies in `F`. So the ball of radius `sw` around `x` lies in `F`. Hence points at distance less than `r = sw` from `∂F` are not in `(1-s')F` for any `s' > s`, and `1 - (1-s)^d <= ds`.

**Lemma 1.** *Let `N >= 1`, `w >= N`, and let `N'` be a multiple of `N` with `N' Z^d ⊂ Γ`. Let `Q = [0,N')^d ∩ Z^d`. There is a family `𝒜` of disjoint cubes of side `N` in `Z^d` that is invariant under `Γ`, with all corners in `N Z^d + Γ`, such that:*

1. *Let `S >= w` be a multiple of `N` that divides `N'`. Then `Q` has a partition into sets with `N^d` points, each contained in a standard cube of side `S`, such that all but at most the fraction `C N/w` of these sets belong to `𝒜`.*
2. *Let `d >= 2`. Then `Q` has a partition into sets with `N^d` points such that all but at most the fraction `C N/w` of them belong to `𝒜`, and the others have diameter at most `K`, where `K` depends only on `d` and `N`.*

*Here `C` depends only on `d`.*

*Proof.* `𝒜` consists of the cubes with corner `a = Nz + λ`, `z` in `Z^d`, `λ` in `Γ`, such that `Nz + [0,N]^d` lies in `F` and has distance at least `2dN` from `∂F`. It is invariant under `Γ`. Two of its cubes with the same `λ` are disjoint or equal, and two with different `λ` lie in the interiors of different cells.

Let `x` be a point of `Z^d`. It lies in some cell `F + λ`, and in one cube `D = Nz + λ + [0,N)^d`. If `D` is not in `𝒜`, then the closed cube has a point at distance less than `2dN` from `∂F + λ` (if it is not contained in `F + λ`, it meets `∂F + λ`). So

**(1.2)** *a point `x` that is in no cube of `𝒜` has distance at most `4dN` from the walls.*

The walls are invariant under `N' Z^d`. By (1.1), applied to the disjoint unit cubes `x + [0,1)^d`, the points `x` of `Q` at distance at most `4dN` from the walls are at most the fraction `d(4dN + d)/w <= C N/w` of `Q`.

*Part 1.* Keep the cubes of `𝒜` that are contained in one standard cube of side `S` in `Q`. A point of `Q` that lies in none of them is as in (1.2), or it lies in a cube of `𝒜` that is not contained in one standard cube of side `S`; then it is at distance at most `dN` from the boundary of its own standard cube. The second case concerns at most the fraction `C N/S <= C N/w`. In each standard cube of side `S` the number of points that are left is divisible by `N^d`. Cut them arbitrarily into sets with `N^d` points.

*Part 2.* Let `Q' = [0,N']^d` in `R^d`. We have `N' >= 2w`, since `N' e_1` is in `Γ`. Keep the cubes of `𝒜` whose closed cubes lie in `Q'` at distance at least `2dN` from `∂Q'`, and let `L` be the set of the points of `Q` that are left. As before, `L` is at most the fraction `C N/w + C N/N' <= C N/w` of `Q`. Let `W = (W_0 ∪ ∂Q') ∩ Q'`.

*Every point of `L` is at distance at most `4dN` from `W`, and every point of `W` is at distance at most `d` from `L`.* The first follows from (1.2), and for points in cubes of `𝒜` that were not kept from the definition; if the closest point of the walls is outside `Q'`, then the segment to it meets `∂Q'`. For the second, a point `u` of `W` has a point `x` of `Q` at distance at most `d^(1/2)`. A cube that was kept has distance at least `2dN` from the walls and from `∂Q'`. So `x` is not in such a cube.

*`W` is connected.* Let `P_1, ..., P_r` be those sets `(F + λ) ∩ Q'` that have inner points. They are convex and compact, have disjoint interiors, and cover `Q'`. A common point of two of them lies in the boundary of both. Since `Q'` is connected, the graph in which `i` and `j` are joined if `P_i` and `P_j` meet is connected. For `d >= 2` the boundaries `∂P_i` are connected. So their union is connected. This union is `W`: a boundary point of `P_i` lies in `∂F + λ` or in `∂Q'`; and a point of `W` in the interior of `P_i` would be an inner point of `Q'` and of a cell, which is impossible for a point of the walls or of `∂Q'`.

Now join two points of `L` if their distance is at most `ρ = 8dN + 2d + 1`. By the two statements this graph on `L` is connected. By a theorem of M. Sekanina (1960) the cube of a finite connected graph with at least 3 vertices has a Hamiltonian path. So the points of `L` can be listed as `x_1, x_2, ...` such that neighbours in the list have distance at most `3ρ`. The number of points of `L` is divisible by `N^d`. Cut the list into sets of `N^d` consecutive points. Their diameter is at most `K = 3ρ N^d`. (If `L` has fewer than 3 points, then it is empty or `N = 1`, and there is nothing to do.) ∎

**Lemma 2.** *Let a finite set have two partitions, both into sets with exactly `c` points. Then there is a bijection between the two partitions such that corresponding sets meet.*

*Proof.* Take `k` sets of the first partition. The sets of the second partition that meet their union cover it, so there are at least `k`. Apply Hall's marriage theorem. ∎

## 2. Stacking pieces that are cubes in both groups

We are given odometers of `G` and `H`. After passing to subsequences and renaming, the `G`-odometer `X` is the inverse limit of `G/Γ_i` over even `i >= 2`, and the `H`-odometer `Y` that of `H/Λ_i` over odd `i >= 3`. Which subsequences are taken is decided during the construction.

We construct integers `1 = t_1 | t_2 | t_3 | ...` and put

    N_j = t_j^m,   A_j = [0,N_j)^n ∩ G,     M_j = t_j^n,   B_j = [0,M_j)^m ∩ H,     c_j = t_j^(nm) = |A_j| = |B_j|,

and bijections `θ_j: A_j -> B_j`. Let `T_j ⊂ G × H` be the graph of `θ_j`. We require for `j >= 1`:

- **(S1)** `N_j G ⊂ Γ_i` for all even `i <= j`, and `M_j H ⊂ Λ_i` for all odd `i` with `3 <= i <= j`.
- **(S2)** `T_(j+1)` contains disjoint translates `T_j + (a, b)`, called its *copies* of `T_j`. They cover all but the fraction `ε_(j+1) < 1`, and the sum of all `ε_j` is finite. Here `a` lies in every `Γ_i` with even `i <= j`, and `b` in every `Λ_i` with odd `3 <= i <= j`.
- **(S3)** If `j + 1` is even, there is a `Γ_(j+1)`-invariant family `𝒜` of disjoint cubes of side `N_j` in `G` such that `A_j + a` is in `𝒜` for every copy `T_j + (a, b)`. If `j + 1` is odd, there is a `Λ_(j+1)`-invariant family of disjoint cubes of side `M_j` in `H` that contains all `B_j + b`.

**The space.** Let `α_j` be the product of all `1 - ε_i` with `i > j`, a positive number, and give each point of `T_j` the mass `α_j/c_j`. Each point of a copy of `T_j` in `T_(j+1)` has a *position* in `T_j`, namely its difference with `(a, b)`. By (S2) the map "position" preserves the masses. Let `Z` be the set of all sequences `(z_j)_(j >= J)`, for some `J`, such that `z_j` is in `T_j`, `z_(j+1)` lies in a copy of `T_j`, and `z_j` is its position; sequences that agree for all large `j` are identified. So `Z` is a standard space with a measure `μ` of total mass `lim α_j = 1`, and the points with a given `z_j` have mass at most `1/c_j`. Write `z_j = (x_j, y_j)`, with `y_j = θ_j(x_j)`. We always start the sequence of a point at the smallest possible `J`. Then `J = 1`, or `z_J` lies in no copy of `T_(J-1)`.

**The actions.** Let `g` be in `G`. If `x_j + g` is in `A_j`, then the same holds for `j + 1`, and the two points `(x_j + g, θ_j(x_j + g))` are again related by "position". The mass of the points `z` for which `x_j` is defined and `x_j + g` is not in `A_j` is at most `|g|/N_j -> 0`; the points for which `x_j` is not defined have mass `1 - α_j -> 0`. So for almost all `z` the sequence `(x_j + g, θ_j(x_j + g))`, for large `j`, is a point `gz` of `Z`. This is a free action of `G` that preserves `μ`. In the same way `H` acts, by `(θ_j^(-1)(y_j + h), y_j + h)`. If `z' = gz`, then `z'_j - z_j` is an element `(g, h)` of `G × H` that does not depend on `j`, for large `j`; so `z' = hz`. Hence almost all orbits of `G` and `H` are the same, and the cocycle of the orbit equivalence `id: Z -> Z` is

    κ(g, z) = θ_j(x_j + g) - θ_j(x_j)     for all large j.

**The `G`-action is `X`, the `H`-action is `Y`.** For even `i`, `x_j` modulo `Γ_i` does not depend on `j >= i`, by (S2). This gives a map `π: Z -> X` that commutes with `G`. The image of `μ` is a probability measure that is invariant under translations by a dense subgroup of a compact group, so it is Haar measure. *The map `π` is injective.* Let `π(z) = π(z')`, and let `i = j + 1` be even and so large that `z_j` and `z'_j` are both defined. Then `x_i` and `x'_i` differ by an element `λ` of `Γ_i`. Let `x_i` be in the cube `A_j + a` and `x'_i` in the cube `A_j + a'` that belong to their copies. By (S3) the cube `A_j + a + λ` is in `𝒜`, and it contains `x'_i`. So `a + λ = a'`, hence `x_j = x_i - a = x'_i - a' = x'_j` and `z_j = z'_j`. This holds for all large odd `j`, so `z = z'`. An injective measurable map that preserves the measure and commutes with `G` is an isomorphism. In the same way the `H`-action on `Z` is isomorphic to `Y`, with (S3) for odd `j + 1`.

**The price.** Let `e` be one of the standard generators of `G` and `φ` nondecreasing. For `j >= 1` let

    D_(j+1)(e, φ)  =  (1/c_(j+1)) · sum of φ(|θ_(j+1)(x + e) - θ_(j+1)(x)|)

over all `x` with `x` and `x + e` in `A_(j+1)` that are not both in the same cube `A_j + a` of a copy. Then

**(2.1)**   `∫ φ(|κ(e, z)|) dμ <= sum over j >= 1 of D_(j+1)(e, φ)`.

For almost every `z` there is a smallest `i >= J` such that `x_i + e` is in `A_i`; then `κ(e, z) = θ_i(x_i + e) - θ_i(x_i)`. We have `i >= 2`, since `A_1` is one point. If `i = J`, then `x_i` is in no cube of a copy. If `i > J`, then `x_i` is in the cube of a copy, and by the choice of `i` the point `x_i + e` is not in the same one. So `z` is counted in `D_i`, with mass at most `1/c_i` for each `x_i`.

For generators `e` of `H` and a function `ψ` define `D_(j+1)(e, ψ)` in the same way with `θ_(j+1)^(-1)`, `B_(j+1)` and the cubes `B_j + b`. Finally, `κ(g, .)` is a sum of `|g|` values of `κ(±e, .)` at points with the same law. The mean of `|g|` numbers is at most the largest. So `∫ φ(|κ(g, .)|/|g|) dμ` is at most the sum over these `|g|` terms of `∫ φ(|κ(e, .)|) dμ`.

*So it is enough to construct the `θ_j` with (S1) - (S3) such that for each `j`, all generators `e`, and the first `j` functions of the given list, `D_(j+1) <= 2^(-j)`.* For each single function the first terms of the sum, which are not controlled, are finite.

## 3. One step

Let `t = t_j`, `N = N_j`, `M = M_j`, `c = c_j` and `θ_j` be given. Let `j + 1` be even. (For odd `j + 1` exchange the roles of `G` and `H`; the differences in the estimates are given below.) We choose `Γ = Γ_(j+1)` far out in the given sequence, so that it is contained in the earlier ones and `w = w(Γ)` is as large as we like, depending on `t`. Let `q` be the index of `Γ` in `G`. We choose `t_(j+1)` as a multiple of `qt`. Then `N_(j+1) G ⊂ Γ`, and (S1) holds for `j + 1`.

**Levels.** Let `t = s_0 | s_1 | ... | s_(k+1) = t_(j+1)`. The *`G`-cubes of level `i`* are the standard cubes of side `s_i^m` in `A_(j+1)`, the *`H`-cubes of level `i`* are the standard cubes of side `s_i^n` in `B_(j+1)`. There are equally many of both, and a cube of level `i + 1` contains equally many cubes of level `i` in both cases. So there is a bijection `R` from the `G`-cubes of level 0 to the `H`-cubes of level 0 such that two cubes lie in the same cube of level `i` if and only if their images do, for all `i`. If `n = m`, take for `R` the identity.

**The new piece.** Lemma 1 for `Γ`, with `d = n` and `N' = N_(j+1)`, gives a partition `𝒫` of `A_(j+1)` into sets with `N^n = c` points. The sets of `𝒫` that belong to `𝒜` are called *good*, the others *bad*. The `G`-cubes of level 0 are another such partition. Lemma 2 gives a bijection `P -> P°` from `𝒫` to the cubes of level 0 such that `P` and `P°` meet. Let `R(P°) = B_j + b`, with `b` in `M H`. For a good `P = A_j + a` let

    θ_(j+1)(a + x) = b + θ_j(x),      x in A_j.

For a bad `P` let `θ_(j+1)` be any bijection from `P` to `B_j + b`. This defines a bijection from `A_(j+1)` to `B_(j+1)`. The copies of `T_j` are the `T_j + (a, b)` for good `P`. Here `a` is in `N G + Γ` and `b` in `M H`. So (S2) for the translations follows from (S1), with `ε_(j+1) <= C N/w`, and (S3) holds.

In the case of odd `j + 1` the partition `𝒫` is one of `B_(j+1)`, by Lemma 1 with `d = m`, a lattice `Λ` and the side `M`; the `G`-side consists of the cubes of level 0, and `θ_(j+1)` maps the cube `R^(-1)(P°)` to `P`. Then `ε_(j+1) <= C M/w`.

It remains to estimate `D_(j+1)`. We say that a pair `x, x + e` *changes at level `i`* if the points lie in different cubes of level `i - 1`. For `i >= 1` this holds for at most the fraction `C/(side of the cubes of level i - 1)`.

## 4. The price in the same dimension

Let `n = m = d`. In this section `t` stands for the common side `N = M`, that is, for `t_j^d` in the notation of Section 2. By symmetry we may take `j + 1` even. Let `S` be the smallest multiple of `t` with `S >= w`; so `S <= 2w` for `w >= t`. Let `t_(j+1)` be a multiple of `qS`. Use part 1 of Lemma 1 with this `S`. Levels are not needed. All sets of `𝒫` lie in standard cubes of side `S`, and `P°` lies in the same standard cube as `P`, since they meet.

*Pairs in `G`.* Let `x` be in `P`, `x + e` in `P'`, not both in the same good set.

- Both good. Then `P != P'`, and `x` lies in a face of the cube `P`. This holds for at most the fraction `C/t`. The points `θ_(j+1)(x)` and `θ_(j+1)(x + e)` lie in `P°` and `P'°`, cubes of side `t` that meet `P` and `P'`. So their distance is at most `Ct`.
- One of them bad. This holds for at most the fraction `C t/w`. All points lie in the same or in neighbouring cubes of side `S`, so the distance is at most `Cw`.

*Pairs in `H`.* Let `y` be in `P°`, `y + e` in `P'°`, not both in the same `P°` with `P` good. If `P`, `P'` are good, then `P° != P'°`, which holds for the fraction `C/t`, and the inverse images lie in `P` and `P'`, at distance at most `Ct`. If one is bad: fraction `C t/w`, distance at most `Cw`. So in all cases

    D_(j+1)(e, ω)  <=  C ω(Ct)/t  +  C ω(Cw) t/w.

Since `ω(r)/r -> 0`, the second term is as small as we like if `w` is large, given `t = t_j`. The first term is as small as we like if `t = t_j` is large, and we may take `t_j` as large as we like for `j >= 2`. (For `j = 1` the first term is some finite number, which does no harm.) This holds for finitely many functions `ω` at the same time, and for `w` so large that `ε_(j+1) <= C t/w <= 2^(-j-1)`. With Section 2 this proves **Theorem 1**.

## 5. The price in different dimensions

Let `n > m`, so `p < 1` and `n >= 2`. Let `I(T) = ∫ from T to ∞ of φ(r) r^(-1-p) dr` and `I'(T) = ∫ from T to ∞ of ψ(r) r^(-1-1/p) dr`. Both tend to 0. Since `φ`, `ψ` are nondecreasing,

**(5.1)**   `φ(T) <= C T^p I(T)`   and   `ψ(T) <= C T^(1/p) I'(T)`.

Let `s_i = 2^i t` for `0 <= i <= k` and `s_(k+1) = q 2^k t`, where `q` is the index of the lattice and `k` is chosen at the end. Let `C_1 >= 1` be a constant that depends only on `n`, `m`. From `∫ from T to 2T of φ(r) r^(-1-p) dr >= c φ(T) T^(-p)` with `T = C_1 s_i^n`, and the same for `ψ` with `T = C_1 s_i^m`, we get for every `i_0 >= 0`

**(5.2)**   sum over `i_0 < i <= k` of `φ(C_1 s_i^n)/s_(i-1)^m  <=  C I(s_(i_0)^n)`,   sum over `i_0 < i <= k` of `ψ(C_1 s_i^m)/s_(i-1)^n  <=  C I'(s_(i_0)^m)`,

since `(s_i^n)^p = s_i^m`, `(s_i^m)^(1/p) = s_i^n`, and the intervals `[T, 2T]` for different `i` do not overlap. By (5.1) the terms with `i = k + 1` satisfy

**(5.3)**   `φ(C_1 s_(k+1)^n)/s_k^m <= C q^m I(s_(k+1)^n)`   and   `ψ(C_1 s_(k+1)^m)/s_k^n <= C q^n I'(s_(k+1)^m)`,

and tend to 0 if `k -> ∞` with fixed `q` and `t`.

### 5a. Even `j + 1`: the lattice is in `G`

Use part 2 of Lemma 1. Bad sets have diameter at most `K`, which depends on `t` but not on `w`, `q`, `k`. Let `K >= N`.

*Pairs in `G`, function `φ`.* Let `x` be in `P`, `x + e` in `P'`, not both in the same good set. Let `i` be the smallest number such that `P°` and `P'°` lie in the same cube of level `i`. Then `θ_(j+1)(x)` and `θ_(j+1)(x + e)` lie in one `H`-cube of level `i`, so their distance is at most `C_1 s_i^n`. If `i >= 1`, then `P°` and `P'°` lie in different cubes of level `i - 1`. All of `x`, `P`, `P°`, `P'`, `P'°` lie within distance `C N` of `x` if both sets are good, and within `C K` in general. So `x` is that close to the boundary of a cube of level `i - 1`.

- *Both good.* Then `P != P'`, so `i >= 1`, and `x` lies in a face of the cube `P`. The cubes `P` within distance `C N` of the boundaries of the cubes of level `i - 1`, which have side `s_(i-1)^m >= N`, contain at most the fraction `C N/s_(i-1)^m` of all points, and at most the fraction `C/N` of the points of `P` lies in a face. Together: the fraction `C/s_(i-1)^m`. By (5.2) and (5.3) these pairs cost at most `C I(t^n) + C q^m I(s_(k+1)^n)`.
- *One bad* (here `P = P'` and `i = 0` are possible). These pairs have at most the fraction `C N/w`, and those with a given `i >= 1` at most the fraction `C K/s_(i-1)^m`. Let `i_0` be the largest `i <= k` with `s_i^m <= w`. For `i <= i_0 + 1`, `i <= k`, use the first bound. By (5.1) the cost is at most `C N/w` times the sum of the numbers `s_i^m I(s_i^n)` over `i <= i_0 + 1`. The numbers `s_i^m` grow at least like a geometric series, the last one is at most `2^m w`, and `I(s_i^n) -> 0`. So this tends to 0 if `w -> ∞` with fixed `t`, uniformly in `q` and `k`. For `i_0 + 1 < i <= k` use the second bound. By (5.2) the cost is at most `C K I(s_(i_0+1)^n) <= C K I(w^(1/p))`, which also tends to 0 if `w -> ∞` with fixed `t`. For `i = k + 1` the cost is at most `C K q^m I(s_(k+1)^n)`, which tends to 0 if `k -> ∞` with fixed `t`, `q`.

*Pairs in `H`, function `ψ`.* Let `y` be in the `H`-cube `R(P°)`, `y + e` in `R(P'°)`, not both in the same one with `P` good. The inverse images lie in `P` and `P'`.

- *The same cube.* Then `P = P'` is bad. The fraction is at most `C N/w`, the distance of the inverse images at most `K`. The cost is at most `C ψ(K) N/w`.
- *Different cubes.* Let `i >= 1` be the smallest number such that they lie in the same `H`-cube of level `i`. The pair changes at level `i`, so its fraction is at most `C/s_(i-1)^n`. `P°` and `P'°` lie in the same `G`-cube of level `i`, and `P`, `P'` meet them. So the distance of the inverse images is at most `C s_i^m` if both are good, and at most `C s_i^m + 2K` otherwise. As `ψ(a + b) <= ψ(2a) + ψ(2b)`, the cost is at most the sum over `i` of `C ψ(C_1 s_i^m)/s_(i-1)^n`, plus `C ψ(4K) N/w`.

By (5.2) and (5.3) the total is at most `C I'(t^m) + C q^n I'(s_(k+1)^m) + C ψ(4K) N/w`.

### 5b. Odd `j + 1`: the lattice is in `H`

Now `𝒫` is a partition of `B_(j+1)`. Let `i_0` be the smallest `i` with `s_i^n >= w`, let `k >= i_0`, and use part 1 of Lemma 1 with `d = m`, side `M` and `S = s_(i_0)^n`. For `w >= t^n` we have `S <= 2^n w`. Every set `P` of `𝒫`, and `P°`, which meets it, lies in one `H`-cube of level `i_0`. Bad sets have at most the fraction `C M/w`.

*Pairs in `H`, function `ψ`.* Let `y` be in `P`, `y + e` in `P'`, not both in the same good set. Let `i` be the smallest number such that `P°` and `P'°` lie in the same `H`-cube of level `i`. The inverse images lie in the `G`-cubes `R^(-1)(P°)`, `R^(-1)(P'°)`, so their distance is at most `C_1 s_i^m`.

- *Both good.* As in 5a, with `M` and `s_(i-1)^n` in place of `N` and `s_(i-1)^m`: the fraction is at most `C/s_(i-1)^n`.
- *One bad, `i <= i_0`.* The fraction is at most `C M/w`, and the distance at most `C_1 s_(i_0)^m <= C w^p`. The cost is at most `C ψ(C w^p) M/w`. By (5.1) it tends to 0 if `w -> ∞` with fixed `t`.
- *One bad, `i > i_0`.* Then `P°` and `P'°` lie in different cubes of level `i - 1 >= i_0`. Such a cube is a union of cubes of level `i_0`. So `P` and `P'`, and also `y` and `y + e`, lie in different cubes of level `i - 1`. The fraction is at most `C/s_(i-1)^n`.

*Pairs in `G`, function `φ`.* Let `x` be in `R^(-1)(P°)`, `x + e` in `R^(-1)(P'°)`, not both in the same one with `P` good.

- *The same cube.* Then `P = P'` is bad: fraction at most `C M/w`, distance of the images at most `C w`.
- *Different cubes.* Let `i >= 1` be the smallest number such that they lie in the same `G`-cube of level `i`. The fraction is at most `C/s_(i-1)^m`. The images lie in `P` and `P'`, which meet the same `H`-cube of level `i`. So their distance is at most `C s_i^n` if both are good, and at most `C s_i^n + C w` otherwise.

So, with `φ(a + b) <= φ(2a) + φ(2b)`, the cost is at most `C φ(C w) M/w`, which by (5.1) and `p < 1` tends to 0 if `w -> ∞` with fixed `t`, plus the sum over `i` of `C φ(C_1 s_i^n)/s_(i-1)^m`.

**Conclusion.** In both cases, for `φ` and for `ψ`,

    D_(j+1)  <=  C I(t^n) + C I'(t^m) + (terms that are small if w is large, given t) + (terms that are small if k is large, given t, w and q).

First `t = t_j` is given; for `j >= 2` it was chosen so large that the first two terms are at most `2^(-j-2)` in sum. Then choose the lattice with large `w`; this fixes `q`. Then choose `k` large, also with regard to the first two terms of the next step. This works for finitely many pairs `(φ, ψ)` at the same time. We also take `w` so large that `ε_(j+1) <= 2^(-j-1)`. With Section 2 this proves **Theorem 2**.

## 6. The lower bound

Let `n > m`, and let an orbit equivalence between free actions be given, with the cocycle `κ` from `G` to `H`. For almost every `x` the map `g -> κ(g, x)` is injective, since the action of `G` is free. Let `e_1, ..., e_n` be the generators of `G`, and

    K(M) = sum over i of ∫ min(|κ(e_i, x)|, M) dμ.

Let `r >= 1` be an integer and `M = c_0 r^(1/p)`. If `c_0` is small, depending on `m` only, and `r` is large, then a ball of radius `M` in `H` has at most `r^n/2` points, since `r^(m/p) = r^n`. Let `E = [0,r)^n ∩ G`. For every `x` and every `g` in `E` at most half of the `g'` in `E` satisfy `|κ(g', x) - κ(g, x)| <= M`. So for at least half of all pairs the distance is larger than `M`. Go from `g` to `g'` inside `E` along a path with at most `nr` steps `±e_i`. The sum of the numbers `min(|step|, M)` along the path is at least `M` for these pairs. The integral of `min(|κ(±e_i, g''x)|, M)` over `x` does not depend on `g''` or on the sign. Taking the mean over all pairs and integrating over `x` gives

    M/2  <=  n r K(M),      so      K(M) >= c M/r = c' M^(1-p).

Since `K` is nondecreasing, `K(M) >= c'' M^(1-p)` for all large `M`. So the functions `|κ(e_i, .)|` have weight at least `β = 1 - p` in the sense of `integral-test-for-random-primitives`. By Theorem 1 of that page `∫ φ(|κ(e_i, .)|) dμ = ∞` for some `i`, if `φ(0) = 0`, `φ` is nondecreasing, `φ(t)/t` is nonincreasing, and `∫ from 1 to ∞ of φ(t) t^(β-2) dt = ∫ from 1 to ∞ of φ(t) t^(-1-p) dt = ∞`. This is **Theorem 3**. (A constant in the argument does not matter: `φ(t/C) >= φ(t)/C` for `C >= 1`.) ∎
