---
rg: 2
id: no-rate-for-amenable-times-hyperbolic-proof
kind: route
title: "Theorem 2: the proof for Z survives on a set of positive measure; Theorem 1: the boundary of H splits the orbit equivalence into fibres"
target: no-rate-for-amenable-times-hyperbolic
requires:
  - no-quantitative-dye-theorem
---

We use the notation and the parts 1 and 2 of `no-quantitative-dye-theorem-proof`, called [Z] here, in its version by cutting and stacking (towers of height `H_j`, blocks, runs): `m_i = 2^i`, `σ_i = 2^(-i)`, `τ_i = 2^(-4i)`, `φ_i(t) = φ(t/i)`; *tiles* of the odometer `S`; *blocks* of level `i` of `T` with their type `ℓ_i` in `{1, ..., m_i}`; runs; the periods `P_(j,k)`; the sizes `v_i` and `u_(j,k)`. The choices of [Z] for `j = i + 1` are:

- (a) `D` with `v_i/φ_j(D) <= τ_j`, then `r_1` with `v_i D <= τ_j R_(j,1)`, where `R_(j,k) = r_k H_i` is the length of the runs in type `k`, and `P_(j,k) = m_i R_(j,k)`;
- (b) a size `u_(j,k)`, not smaller than the ones before, with `P_(j,k) (1/φ_j(√u_(j,k)) + 3/√u_(j,k)) <= τ_j`, for `k = 1, ..., m_j - 1`;
- (c) `D` with `u_(j,k)/φ_j(D) <= τ_j`, then `r_(k+1) > r_k` with `u_(j,k) D <= τ_j R_(j,k+1)`;
- (d) `N`, a common multiple of all `r_k`, with `P_(j,m_j) <= τ_j H_j`.

# Part I. Theorem 2

## 1. The transformation

`T` is the transformation of [Z] for the sizes `n!`, with one more condition in (d): `N` is also a multiple of `j!`. Then every integer divides `H_j` for large `j`. The position of a point in its block of level `j` is a factor map onto the rotation of `Z/H_j`. These maps fit together. So `T` is an extension of the universal odometer. `T` depends on `φ` only. From now on `S` is the universal odometer, on its own space.

Let `E`, `B` be sets of positive measure and `κ: E -> B` an isomorphism up to a constant factor of the measures, which maps the orbits of `T_E` onto those of `S_B`, with `κ(T_E x) = S^(α(x)) κ(x)` and `κ^(-1)(S_B y) = T^(β(y)) κ^(-1)(y)`. So `α` and `β` count steps of `S` and of `T`. **We show that `∫_E φ(|α|/c) < ∞` and `∫_B φ(|β|/c) < ∞` cannot both hold, for any `c`.** This is the statement (*) that is used in part II. We identify `E` with `B` by `κ`. Letters `c_1, c_2, ...` are constants that may depend on `E, B, κ, φ`, but not on `i, j, k`. Measures are taken in the space of `T`; on `B` the measure of `S` differs by a constant factor. For a tile `V` of `S` let `V° = V ∩ B`, a set of points of `E`.

*Theorem 2 follows from (*).* An orbit equivalence between `T_E` and `S_B` has cocycles `α'`, `β'` that count steps of `S_B` and of `T_E`. Then `|α|` is a sum of `|α'|` return times of `S` to `B`, and these are integrable. If `|α'(x)| <= r` and the return times at the points `S_B^i κ(x)`, `|i| <= r`, are at most `r'`, then `|α(x)| <= r r'`. The exceptions have measure at most a constant times `1/φ(r) + (2r+1)/r'`. Choose pairs `(r, r')` for which this is at most `2^(-n)`. As in the loss lemma one gets an unbounded `φ'`, which depends on `φ` only, such that `α` is `φ'`-integrable, and likewise `β`. So Theorem 2 for `φ` follows from (*) for `φ'`.

**Dense points.** Let `η = μ(E)/20`, and let `E°` be the set of all `x` in `E` such that every finite interval `J` of the `T`-orbit that contains `x` satisfies `|J ∩ E| >= η |J|`. *Then `μ(E \ E°) <= μ(E)/10`.* Indeed, consider intervals of length at most `L` with density less than `η`. From those that meet a long piece of an orbit one can choose some that cover the same points and cover no point more than twice. So the points of `E` in them have density at most `2η`. Let `L -> ∞`.

## 2. The bad points

Let `i_0` be large; `v'_(i_0) = 1` and `v'_i = v_i` for `i > i_0`. For `j > i_0`, `i = j - 1`, let `Z_j` be the union of the sets `V°` for the following tiles `V`.

1. For `i > i_0`: tiles of size `v_i` such that `ℓ_i` is not constant on `V°`.
2. For `1 <= k < m_j`: tiles of size `u_(j,k)` with `ℓ_j > k` on `V°` such that `ℓ_i` is not constant on `V°`.
3. For `1 <= k < m_j`: tiles `V` of size `u_(j,k)` with `ℓ_j = k` on `V°` such that for some `l` more than `(1/(η m_i) + σ_j)|V|` points `y` in `V ∩ E°` have `ℓ_i(y) = l`.

**Lemma 1.** `μ(Z_j) <= c_1 2^(-2j)` *for all `j > i_0`, if `i_0 >= c_2`.*

*Proof.* As in [Z], `μ(|α| > s) <= c_3/φ_j(s)` and `μ(|β| > s) <= c_3/φ_j(s)` for `j >= c`.

*Kinds 1 and 2.* Let `V` have size `u`. If `|β| <= D` on `V°`, then neighbours in `V°` in the order of `S` have `T`-distance at most `D`, so `V°` has `T`-diameter at most `uD`. The tiles that contain a point with `|β| > D` have together measure at most `c_4 u/φ_j(D)`. With (a) or (c) this is at most `c_4 τ_j`. For the other tiles of kind 1 or 2 every point of `V°` has distance at most `uD` from an end of its run. As in [Z] these points have measure at most `2τ_j`.

*Kind 3.* Let `P = P_(j,k)`, `u = u_(j,k)`. A block of level `j` and type `k` is cut into consecutive intervals `J` of length `P`, and each `J` contains exactly `P/m_i` points with `ℓ_i = l`, for every `l`. The points `x` of `E` for which `T_E x` is not in the tile of size `u` of `x` have measure at most `c_3/φ_j(√u) + c_5 · 3/√u`, as in (3.2) of [Z]. Let `M` be the set of all points of `E` in intervals `J` for which `J ∩ E` is not contained in one tile of size `u`. Then `J ∩ E` contains one of these `x`. So `μ(M) <= c_6 τ_j` by (b).
Now let `ℓ_j = k` on `V°`. Let `J` run through the intervals that contain a point of `V ∩ E°` outside `M`. They satisfy `J ∩ E ⊂ V°` and `|J ∩ E| >= ηP`. So the number of points in these `J` with `ℓ_i = l` is at most `Σ_J P/m_i <= Σ_J |J ∩ E|/(η m_i) <= |V|/(η m_i)`. Hence a tile `V` of kind 3 has more than `σ_j |V|` points in `M`, and these tiles have together measure at most `c_7 τ_j/σ_j`.

There are fewer than `m_j` values of `k`. So `μ(Z_j) <= c_8 (τ_j + m_j τ_j + m_j τ_j/σ_j) <= c_1 2^(-2j)`. ∎

## 3. Tiles of different type agree at few places

Give `x` in `E°` the colour `ℓ_(i_0)(x)`, and all other points of the space of `S` the symbol `*`. For tiles `V, V'` of the same size let `e(V, V')` be the fraction of the positions at which both have the same colour, not `*`. Let `f_j(V) = |V ∩ Z_j|/|V|`. A tile `V` of size `v'_i` is *pure of type `k`* if `ℓ_i = k` on `V°`. Let `D_i` be the sum of `1/(η m_h) + σ_(h+1)` over `i_0 <= h < i`.

**Lemma 2.** *If `V`, `V'` of size `v'_i` are pure of different types, then `e(V,V') <= D_i + Σ over i_0 < j <= i of (f_j(V) + f_j(V'))`.*

*Proof.* For `i = i_0` tiles are points, and `e = 0`. Let the claim be true for `i`, `j = i + 1`, and let `V`, `V'` of size `v_j` be pure of types `k < k'`. Put `u = u_(j,k)`, and cut `V` into tiles `Q_a` of size `u` and these into tiles `q_(a,b)` of size `v'_i`; the same for `V'`. Consider the positions counted in `e(V,V')`.

- Those where the point of `V` or of `V'` is in `Z_j` are at most the fraction `f_j(V) + f_j(V')`.
- At every other position, in `(a,b)` say, none of the tiles `Q_a, Q'_a, q_(a,b), q'_(a,b)` is of the kinds 1 to 3, since they contain points of `E` outside `Z_j`. So `ℓ_i` has one value `l'` on `Q'_a°` by 2, and one value `l` on `q_(a,b)°` by 1.
  - If `l = l'`, the point of `V` is in `Q_a ∩ E°` and has `ℓ_i = l'`. By 3 the fraction of such positions is at most `1/(η m_i) + σ_j`.
  - If `l ≠ l'`, then `q_(a,b)` and `q'_(a,b)` are pure of different types, and we use the claim for `i`. The mean of `f_h(q_(a,b))` over all `(a,b)` is `f_h(V)`. ∎

## 4. The contradiction

Let `b` be the measure of `κ(E°)` in the space of `S`; `b > 0`. Choose `i_0` so large that `D_i <= b/8` for all `i` and that the sum of the measures of all `Z_j`, `j > i_0`, in the space of `S` is at most `b/16`. Let `V, V'` be independent random tiles of size `v_i`. We let `i -> ∞` with `i_0` fixed.

*From above.* If `V` or `V'` is not pure, the coloured positions in it are in `Z_(i+1)`. By the ergodic theorem for `S` the fraction `|V°|/|V|` is at least half the measure of `B`, except for a set of tiles `V` whose probability tends to 0. For such tiles the probability of "pure of type `k`" is at most `c_9 μ(ℓ_i = k) = c_9/m_i`. So the probability that both are pure of the same type and dense tends to 0. With Lemma 2 the mean of `e(V,V')` is at most `b/8 + 2b/16 + o(1) = b/4 + o(1)`.

*From below.* The levels of `S` generate. So for every `ε` and all large sizes there is a sequence `w` of symbols such that the symbol of a random point differs from `w` at its position with probability less than `ε`. Then the mean of `e(V,V')` is at least the fraction of positions with `w ≠ *`, minus `2ε`, so at least `b - 3ε`. For small `ε` this is a contradiction. ∎

# Part II. Theorem 1

## 5. The actions

Let `R` be the universal odometer on `X_0`. By Ornstein and Weiss `A` has a free action `a_0` on `X_0` with the same orbits as `R`. The cocycles in both directions between `R` and `a_0` are `ψ`-integrable for one concave unbounded `ψ`. Let `φ` be given; we may take it concave, with `φ(0) = 0`, since every nondecreasing unbounded function is, up to the constant 1, above such a function. Let `T` on `X` be the transformation of Theorem 2 for a function `ω` that depends only on `φ`, `ψ` and `A` and is chosen in part 7. As `T` is an extension of `R`, `a_0` lifts to a free action `a` of `A` on `X` with the orbits of `T`, and the cocycles between `T` and `a` have the same laws as those between `R` and `a_0` (lifting lemma).

`a × σ` and `a_0 × σ` are free and ergodic. They are orbit equivalent, since `a` and `a_0` are, by Ornstein and Weiss. Suppose that `θ: X × Y -> X_0 × Y`, `θ = (θ_1, θ_2)`, is an orbit equivalence from `a × σ` to `a_0 × σ` with `φ`-integrable cocycles `α = (α_A, α_H)` and `β`. We write all actions as products `gp`.

## 6. The fibres are respected

**Lemma 3.** *There is a measurable `l: X × Y -> H` such that `ϱ(p) = l(p)^(-1) θ_2(p)` depends only on the coordinate `y` of `p = (x,y)`.*

*Proof.* This is the argument of S. Adams. Let `∂H` be the boundary of `H`. Let `𝓜` be the set of measurable maps `m` from `X × Y` to the probability measures on `∂H` with `m_(sp) = α_H(s,p) m_p` for all `s` in `A`. It is not empty since `A` is amenable. For `h` in `H` put `(h.m)_p = α_H(h, h^(-1)p) m_(h^(-1)p)`. As `h` commutes with `A`, `h.m` is in `𝓜` again.

*(i) There is no measurable `m` with `m_(gp) = α_H(g,p) m_p` for all `g` in `A × H`.* Else `m'_q = m_(θ^(-1) q)` satisfies `m'_((s,h) q) = h m'_q` on `X_0 × Y`, and the mean of `m'` is an `H`-invariant probability measure on `∂H`. There is none, as `H` is not elementary.

*(ii) Some `m` in `𝓜` has almost nowhere a support of at most two points.* The set of points where some `m` in `𝓜` has a larger support (take the union for a suitable sequence of `m`) is invariant under `A` and, because of `m -> h.m`, under `H`. So it is null or everything. Suppose it is null. Choose `m` in `𝓜` such that the set where the support has two points is as large as possible, and let `D_p` be the support of `m_p`. For `m'` in `𝓜` also `(m + m')/2` is in `𝓜`; so the support of `m'_p` is contained in `D_p`. Apply this to `h.m` for all `h`: then `α_H(h,p) D_p = D_(hp)`. So the uniform measures on `D_p` contradict (i). Hence the set is everything. The maps `m` can be glued along `A`-invariant sets, and (ii) follows.

*(iii)* For `m` as in (ii) let `ν_p` be the restriction of `m_p × m_p × m_p` to the space of triples of different points. `ν_p ≠ 0`. `H` acts on this space properly and with a compact set `K` whose translates cover it. So `Σ_h ν_p(hK)` is finite and not 0, and the set `F_p` of those `h` for which `ν_p(hK)` is maximal is finite and not empty. `F_(sp) = α_H(s,p) F_p` for `s` in `A`. The class of `F_p` under left multiplication by `H` is `A`-invariant, so it depends only on `y`. Choose a set `F^y` in this class. As `H` has no torsion, there is exactly one `l(p)` in `H` with `F_p = l(p) F^y`. So `l(sp) = α_H(s,p) l(p)`, and `l(sp)^(-1) θ_2(sp) = l(p)^(-1) θ_2(p)`. As `a` is ergodic, `ϱ` depends on `y` only. ∎

Put `κ_y(x) = θ_1(x,y)`. So `θ(x,y) = (κ_y(x), l(x,y) ϱ(y))`.

**Lemma 4.** *For almost every `y` there are an `h` in `H`, a set `A_y` of positive measure in `X`, on which `l(.,y) = h`, and a set `B_y` in `X_0`, such that `κ_y: A_y -> B_y` is an isomorphism up to a constant factor of the measures, and maps the restriction to `A_y` of the orbit relation of `a` onto that of `a_0` to `B_y`.*

*Proof.* If `κ_y(x)` and `κ_y(x')` are in one orbit of `a_0`, then `θ(x,y)` and `θ(x',y)` are in one orbit, since both second coordinates are in `Hϱ(y)`. So `(x,y)` and `(x',y)` are in one orbit, and as `σ` is free, `x` and `x'` are in one orbit of `a`. The converse is clear.

Lemma 3 for `θ^(-1)` gives a map `ϱ'` with `y` in `H ϱ'(θ_2(x,y))`. As `θ^(-1)` maps orbits to orbits, `ϱ'(hz)` is in `Hϱ'(z)`. So `y` is in `Hϱ'(ϱ(y))`, and `ϱ` is countable-to-one. Divide `Y` into countably many sets on which `ϱ` is injective. For fixed `h` and one of these sets `Y'` the map `θ` on `{(x,y) : y in Y', l(x,y) = h}` is `(x,y) -> (κ_y(x), hϱ(y))`. It is injective and preserves the measure. So `ϱ` maps no set of positive measure in `{y in Y' : l(.,y) = h on a set of positive measure}` to a null set. Decomposing both measures along the second coordinate one finds that for almost every `y` the map `κ_y` is injective on `{x : l(x,y) = h}` and multiplies the measure by a constant that depends on `y`. For almost every `y` one of these sets has positive measure. ∎

## 7. The end of the proof

Fix `y` as in Lemma 4 such that also the functions `x -> φ(|α(s,(x,y))|)` on `X` and `u -> φ(|β(s,(u, hϱ(y)))|)` on `X_0` are integrable for the generators `s` of `A`. Almost every `y` is of this kind. Write `κ, A', B'` for `κ_y, A_y, B_y`.

*From `T` to `R`.* For `x` in `A'` let `T_(A') x = T^n x` be the first return. Let `T_(A')x = g x` with `g` in `A`. Then `|g|` is at most the sum of the lengths of the `n` elements of `A` that belong to the single steps. As `ψ` is concave, the integral of `ψ(|g|)` over `A'` is at most that for a single step of `T` over `X`. So it is finite. Next `κ(gx) = g' κ(x)` with `g' = α_A(g, (x,y))`. If `|g| <= r_1` and `|α(s,(kx,y))| <= r_2` for all generators `s` and all `|k| <= r_1`, then `|g'| <= r_1 r_2`. Finally, if the generators of `A` move all points `k κ(x)`, `|k| <= r_1 r_2`, by at most `r_3` steps of `R`, then `κ(T_(A')x)` and `κ(x)` have `R`-distance at most `r_1 r_2 r_3`. Let `b(r)` be the number of elements of length at most `r` in `A`. The measure of the exceptions is at most a constant times

    1/ψ(r_1) + b(r_1)/φ(r_2) + b(r_1 r_2)/ψ(r_3),

since `a` preserves the measure and `κ` multiplies it by a constant. Choose, once and for all, triples `r^(n)` for which this is at most `2^(-n)`, with increasing products `t_n = r_1 r_2 r_3`, and let `ω(t)` be the number of `n` with `t_n <= t`. Then the `R`-distance of `κ(T_(A')x)` and `κ(x)` is `ω`-integrable over `A'`. (If the distance is at most `t_n`, then `ω` of it is at most `n`; so the integral is at most a constant plus the sum of the measures of the exceptions.) The function `ω` depends on `φ`, `ψ` and `A` only, not on `T` and `y`.

*From `R` to `T`.* This is the same with `θ^(-1)` and `β`: if `u` and `u' = k u` are in `B'`, then `θ` maps `(κ^(-1)u, y)` to `(u, hϱ(y))` and `(κ^(-1)u', y)` to `(u', hϱ(y))`, with the same second coordinate. So `κ^(-1)(u') = β_A(k, (u, hϱ(y))) κ^(-1)(u)`.

So `κ` is an orbit equivalence between `T_(A')` and `R_(B')` for which both distances, measured along `R` and `T`, are `ω`-integrable. By (*) this is impossible for the `T` that belongs to `ω`. ∎
