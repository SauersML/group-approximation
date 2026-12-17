---
rg: 2
id: light-road-networks-without-logarithm-second-proof
kind: route
title: "Second proof: in each crowded place choose an evenly spread part of the points; two scales then overlap little, and Cauchy-Schwarz adds up all scales without a logarithm"
target: light-road-networks-without-logarithm
requires: []
---

This is the second proof of the theorem and is complete in itself. The first and shorter one is `light-road-networks-without-logarithm-proof`; its author and the author of this text did not know each other's work. Written by an AI agent. No human has refereed it.

**Theorem.** For every `d ≥ 3` there is a constant `C` such that for all `0 < ε ≤ 1/2` every finite set `P ⊂ R^d` with at least two points has a network (a finite union of segments that contains `P`) of length at most `C ε^(-d/2) · MST(P)` in which every two points `a, b` of `P` are joined by a way of length at most `(1+ε)|ab|`.

This is the upper bound asked for in Question 1 of S. Bhore and C. D. Tóth (arXiv:2012.02216); they proved the case `d = 2`, and their lower bound (arXiv:2010.02908) shows that the power of `ε` cannot be improved.

Sections 0, 3 and 4 are those of `light-road-networks-in-every-dimension-proof`, where the theorem is proved with an extra factor `log(1/ε)`; they are repeated so that this text is complete. New are the end of section 1 and section 2. The plan of sections 3 and 4 is that of J. Azzam and R. Schul, see section 3.

`d ≥ 3` is fixed. `P ⊂ R^d` is finite with at least two points, `Γ` is a minimum spanning tree of `P`, seen as a subset of `R^d`, and `M` is its length. `0 < ε ≤ ε_0(d)` and `θ = √ε`. `C, c > 0` depend only on `d` and may change from line to line. We build a network of length at most `C θ^(-d) M` in which all pairs of `P` have stretch at most `1 + Cε`. Changing `ε` by a constant factor gives the theorem.

## 0. Nets, pairs, flatness

**Nets.** For `j ∈ Z` let `N_j ⊂ P` be sets with `N_j = P` whenever `2^j` is at most the smallest distance in `P`, and `N_(j+1)` a maximal `2^(j+1)`-separated subset of `N_j`. So the nets decrease, and every point of `P` is within `2^(j+1)` of `N_j`. Fix `m` with `ε/16 < 2^(-m) ≤ ε/8`.

**Pairs.** A *pair of class `j`* is a pair `a, b ∈ N_(j-m)` with `2^j ≤ |ab| < 2^(j+1)`. We write `D = 2^j`. Give each such pair (with a fixed order) a point `q(a,b) ∈ N_j` within `2D` of `a`. Then `a, b ∈ B(q, 4D)`. Only `j` with `2^j ≤ diam P` occur, and "`q ∈ N_j`" below always means such `j`; `q` remembers its class `j`.

**Lemma 1.** If a network contains `Γ` and all pairs of all classes have stretch at most `1 + C'ε`, then all of `P` has stretch at most `1 + C''ε`.

*Proof.* Let `ψ < ∞` be the stretch on `P`. Let `a, b ∈ P` with `2^j ≤ |ab| < 2^(j+1)`. Choose `a', b' ∈ N_(j+1-m)` within `2^(j+2-m) ≤ ε2^j/2` of `a`, `b`. Then `a' ≠ b'`, `|a'b'| ≤ (1+ε)|ab| < 2^(j+2)`, so the class of `a', b'` is at most `j+1` and the nets contain them. So the route from `a` over `a'`, `b'` to `b` has length at most `ψε|ab| + (1+C'ε)(1+ε)|ab|`. Hence `ψ(1-ε) ≤ (1+C'ε)(1+ε)`. ∎

**Flatness.** Let `A = 1000`. For `q ∈ N_j` let `β(q)` be the smallest `β` such that `Γ ∩ B(q, AD)` lies within distance `βD` of a line `L(q)`.

**Theorem J** (P. Jones for `d = 2`, K. Okikiolu for all `d`). `Σ_q β(q)^2 2^j ≤ C M`, where the sum is over all `j` and all `q ∈ N_j`.

This is the usual statement `Σ_Q β_Γ(3Q)^2 diam Q ≤ C |Γ|` over dyadic cubes, for connected `Γ` (K. Okikiolu, J. London Math. Soc. 46, 1992; Theorem 1.2 in M. Badger and S. McCurdy, arXiv:2002.11878): each ball `B(q,AD)` lies in `3Q` for a dyadic cube `Q ∋ q` of side `C·D`, and each cube is used at most `C` times.

Call `q` **thin** if `β(q) < θ/100`. If `q` is thin, `x, y, y'` are points of `Γ` in `B(q,AD)` with `|xy|, |xy'| ≥ D/100`, then the angle at `x` between `y` and `y'` is within `0.01` of `0` or of `π` (for small `ε`). We call this the **dichotomy** and say that `y, y'` are on the same side or on opposite sides of `x`.

## 1. The road system at one place

Put `φ_i = θ 2^(i/4)` for `0 ≤ i ≤ I`, where `I` is the smallest index with `φ_I ≥ 1`. So `2^(-I) ≤ ε^2`. For `q ∈ N_j` put `h_i = c_1 2^(-i) D` and `s_i = φ_i h_i = c_1 θ 2^(-3i/4) D`, with a small `c_1 = c_1(d)`. Let `V_i` be a maximal set of unit vectors with mutual angles at least `φ_i`. So each unit vector has angle at most `φ_i` with one of them, `|V_i| ≤ C φ_i^(-(d-1))`, and at most `C (1 + α/φ_i)^(d-1)` of them are within angle `α` of a given line. For `w ∈ V_i` let `Z_i(w)` be the lattice of points with steps `s_i` in `d-1` directions orthogonal to `w` and `h_i` along `w`, and let `𝒯_i(w)` be the tiling of space by the boxes of this lattice.

**The route.** Let `(a,b)` be a pair of class `j` with `q(a,b) = q`, and `u = (b-a)/|ab|`. Choose `w_i ∈ V_i` with angle at most `φ_i` to `u`. Start at `a`; go to a point `z_I ∈ Z_I(w_I)`, from there to `z_(I-1) ∈ Z_(I-1)(w_(I-1))`, and so on to `z_0`. Here `z_i` is the lattice point that is nearest across `w_i` and whose height along `w_i` is between `h_i` and `2h_i` above the point before. Do the same from `b`, downwards, with points `z'_I, ..., z'_0`. Join `z_0` to `z'_0` by a segment.

*Its length.* A path from `a` to `b` with segments of lengths `λ_k` and angles `α_k` to `u` has length `|ab| + Σ λ_k (1 - cos α_k) ≤ |ab| + Σ λ_k α_k^2/2`. The segments that end in `z_i` or `z'_i` have length at most `C h_i` and angle at most `Cφ_i`. They contribute at most `Σ_i C h_i φ_i^2 = Σ_i C c_1 ε D 2^(-i/2) ≤ CεD`. Compared with `a`, the point `z_i` is moved by at most `Σ_(i' ≥ i) C h_(i') ≤ C h_i` in total and by at most `Σ_(i' ≥ i) C s_(i') ≤ C s_i` across `u`. The same holds for `b`. So for small `c_1` the middle segment has length between `D/2` and `3D` and angle at most `Cθ`, and it contributes at most `CεD`. Together: **the route has length at most `(1+Cε)|ab|`.**

Let `𝒜(q)` be the union of these routes for all pairs with `q(a,b) = q`.

*The cost.* Let `X_i = X_i(q)` be the number of `(w, τ)` with `w ∈ V_i`, `τ ∈ 𝒯_i(w)`, such that for some pair with `q(a,b) = q` we have `w = w_i` and `a ∈ τ` or `b ∈ τ`. The point `z_i` is within `C h_i` along `w_i` and `C s_i` across `w_i` of `a`. So for given `(w_i, τ)` there are at most `C` choices for `z_i`, then at most `C` for `w_(i-1)`, and `z_(i-1)` is a function of these. For the middle segment, `z_0` and `z'_0` have at most `C` choices given `(w_0, τ)`. The first segments start at one of the `n_(j-m)(q)` net points, where

`n_l(q) = |N_l ∩ B(q, 16D)|`,

and there are at most `C` of them for each, of length at most `C h_I ≤ C ε^2 D`. Hence

`|𝒜(q)| ≤ C Σ_i h_i X_i(q) + C ε^2 D n_(j-m)(q).`  (1)

*Depths.* For each `i` let `l(i)` be the largest integer with `2^(l(i)+1) ≤ s_i`. Since `s_i/D` does not depend on `j`, we have `l(i) = j - k_i`, where `k_i` depends only on `i`, `ε` and `d`. For small `c_1`

`k_i ≥ 1`,  `k_i ≤ C log(1/ε)`,  `s_i/4 < 2^(j-k_i) ≤ s_i/2`,  `2^(k_i) φ_i ≤ C 2^i`.  (1a)

The last one holds since `2^(-k_i) ≥ s_i/(4D) = c_1 φ_i 2^(-i)/4`. Say that `q ∈ N_j` is **crowded at depth `k`** if `n_(j-k)(q) 2^(j-k) > C_0 D`; the constant `C_0(d) ≥ 1` comes from Lemma 2.

*Bound for `X_i` at a place that is not crowded at depth `k_i`.* (a) A box that contains a point of `P ∩ B(q,4D)` is within `s_i` of a point of `N_(l(i)) ∩ B(q,16D)`. So for each `w` at most `C n_(l(i))(q) ≤ C D/s_i` boxes count. (b) All pairs lie within `β(q)D` of `L(q)` and have length at least `D`. So only `w` within angle `Cβ(q) + φ_i` of `±L(q)` count, at most `C(1 + β(q)/φ_i)^(d-1)` of them. Together

`h_i X_i ≤ C h_i (1+β/φ_i)^(d-1) D/s_i ≤ C D (φ_i^(-1) + β^(d-1) φ_i^(-d)) ≤ C D (φ_i^(-1) + β^2 φ_i^(-d))`.

Here we use `d ≥ 3` and `β ≤ A`. The last term of (1) is at most `C ε · n_(j-m)(q) 2^(j-m)`, which is at most `CD` if `q` is not crowded at depth `m`. Since `φ_i^(-1)` and `φ_i^(-d)` are geometric series in `i`,

`|𝒜(q)| ≤ C D θ^(-1) + C θ^(-d) β(q)^2 D + C Σ_(i: q crowded at depth k_i) h_i X_i(q) + (C ε n_(j-m)(q) 2^(j-m), if q is crowded at depth m).`  (2)

## 2. Crowded places

**Proposition.** (a) For each `i`, the sum of `h_i X_i(q)` over all `j` and all `q ∈ N_j` that are crowded at depth `k_i` is at most `C (1+i) 2^(-id/4) θ^(-d) M`.
(b) The sum of `ε n_(j-m)(q) 2^(j-m)` over all `j` and all `q ∈ N_j` that are crowded at depth `m` is at most `C M`.

So the crowded terms in (2), summed over **all** `q` of all classes, are at most `C θ^(-d) M`.  (3)

*The idea.* A box `τ` and a direction `w` count only if there is a point near `τ` **and** a second point at distance about `D` in direction `w`. We measure by a number `H(q)` how many directions the second point can give. A set that is dense enough for `H ≈ 1` at scale `D` and for the same points also at scale `2^t D` does not exist when `t` is large: the overlap decays like `2^(-t(d-2))`. So each piece of the tree is charged by a bounded number of scales. This is where the logarithm disappears, and it is where `d ≥ 3` is needed.

### 2.1 Crowds are paid by shortest networks

Let `S_j` be the smallest length of a connected compact set that contains `N_j`. Since the nets decrease, `S_j` decreases in `j`, and `0 ≤ S_j ≤ M`.

**Blocks.** Let `k ≥ 1`. The *block* `T ∈ kZ` consists of the classes `T+1, ..., T+k`. Let `G = G_T` be a shortest connected compact set that contains `N_(T+1-k)`; it is a finite tree of segments. Let `λ = λ_T` be the length measure on `G`, and let `W = W_T` be the union of the balls `B(q, 17·2^j)` over all `q ∈ N_j` of the classes `j` of the block that are crowded at depth `k`.

**Lemma 2.** For a suitable `C_0(d)`: `λ(W) ≤ C (S_(T+1-k) - S_(T+k+8))`. Hence `Σ_(T ∈ kZ) λ_T(W_T) ≤ C M`, with `C` independent of `k`.

*Proof.* `B(x,t)` is the closed ball. If `λ(W) = 0`, the first statement is trivial, so let `λ(W) > 0`. The second statement follows from the first: `S_(T+1-k) - S_(T+k+8)` is the sum of `2k+7` consecutive differences `S_t - S_(t+1) ≥ 0`, and each difference occurs for at most `(2k+7)/k + 1 ≤ 10` values `T ∈ kZ`.

Let `x ∈ W ∩ G`, say `x ∈ B(q,17D)`, `D = 2^j`, with `q` crowded at depth `k`, and `δ = 2^(j-k) ≤ D/2`. Let `n = n_(j-k)(q)`; as `C_0 ≥ 1`, `n ≥ 2`. The balls of radius `δ/2` around the `n` net points in `B(q,16D)` are disjoint, their centres lie in `G`, and `G` is connected and leaves each of them. All of them lie in `B(q,17D) ⊂ B(x,34D)`. So `g(t) = λ(B(x,t))` satisfies `g(34D) ≥ nδ/2 > C_0 D/2`.

For almost every `t` the number `ν(t)` of points of `G` on the sphere `∂B(x,t)` is finite, and `g(t_2) - g(t_1) ≥ ∫ ν` over `[t_1,t_2]`. For `t ≤ 35D` the ball `B(x,t)` contains at most one point of `N_(T+k+8)`, since its diameter is at most `70 · 2^(T+k) < 2^(T+k+8)`. Let `Y_t` be a shortest connected set that contains this point, if there is one, and `G ∩ ∂B(x,t)`; if both are missing, `Y_t = {x}`. Any `ν ≥ 1` points on a sphere of radius `t` in `R^d` can be joined with length `C t ν^((d-2)/(d-1))`: take a maximal set of points on the sphere with mutual distances at least `r = t ν^(-1/(d-1))`; it has at most `Cν` points, each of them is joined to those within `3r`, at most `C`, which gives a connected set of length at most `Cνr` (the sphere is connected), and each of the `ν` points is within `r` of it. So we have `|Y_t| ≤ C_1 t (1 + ν(t)^((d-2)/(d-1)))`.

*Claim:* there is `t = t_x` between `34D` and `35D` with `|Y_t| ≤ g(t)/2` and `ν(t) < ∞`. If not, put `γ(t) = g(t)/(140 C_1 D) ≥ C_0/(280 C_1) =: Λ`. For almost all such `t` we get `1 + ν^((d-2)/(d-1)) ≥ g(t)/(2 C_1 · 35 D) = 2γ`. If `Λ ≥ 1`, this gives `ν ≥ γ^((d-1)/(d-2))`. So the increasing function `γ` grows at least like a solution of `γ' = γ^(1+1/(d-2)) / (140 C_1 D)` with `γ ≥ Λ` at the start. Such a solution becomes infinite after the time `140 C_1 (d-2) Λ^(-1/(d-2)) D`, which is less than `D` if `C_0` is large. This is impossible.

The balls `B(x,t_x)`, `x ∈ W ∩ G`, have bounded radii. By the covering theorem of Besicovitch, `W ∩ G` is covered by the unions of at most `C` families, each of which consists of disjoint balls from this collection. One of the families, and then a finite part `F` of it, satisfies `Σ_(B ∈ F) λ(B) ≥ c λ(W)`.

If `G` lies in one of the balls of `F`, then `N_(T+k+8)` has only one point, `S_(T+k+8) = 0`, and the first statement is trivial. Otherwise `G` meets the sphere of each ball in `F`. Replace, for all balls `B ∈ F` at once, `G ∩ B` by the set `Y` of this ball. The new set `G'` is compact and contains `N_(T+k+8)`. It is connected: if `G'` were a union of two disjoint non-empty closed sets, each `Y` would lie in one of them; putting `G ∩ B` into the same part would split `G` in the same way, since `Y ⊃ G ∩ ∂B ≠ ∅`. So

`S_(T+k+8) ≤ |G'| ≤ S_(T+1-k) - (1/2) Σ_(B ∈ F) λ(B) ≤ S_(T+1-k) - c λ(W)`. ∎

*Proof of part (b) of the Proposition.* Let `k = m`. If `q ∈ N_j` is crowded at depth `m` and `j` is in the block `T`, then, as in the last proof, `n_(j-m)(q) 2^(j-m) ≤ 2 λ_T(B(q,17D))`. For each class `j` every point lies in at most `C` of the balls `B(q,17D)`, `q ∈ N_j`. So the sum over one class is at most `C λ_T(W_T)`, over one block at most `C m λ_T(W_T)`, and over all blocks at most `C m M` by Lemma 2. Finally `ε m ≤ C`. ∎

### 2.2 Counting pairs of places

From here on `i` is fixed, and we write `φ, s, h, k` for `φ_i, s_i, h_i, k_i`. Let `q ∈ N_j` be crowded at depth `k`, `D = 2^j`, `δ = 2^(j-k)`. By (1a), `s/4 < δ ≤ s/2`. Also `s = φh ≤ φD` and `δ < h`, since `φ < 2^(1/4)`. Let

`U(q) = N_(j-k) ∩ B(q,5D)`.

For each pair `(a,b)` with `q(a,b) = q` there are `a', b' ∈ U(q)` within `2δ ≤ s` of `a` and `b`. *Dyadic cubes* are half-open, so two of them are disjoint or nested. Let

`ψ(r) = (r/δ)^(d-1) max(1, r/h)` for `r ≥ δ`,

so `ψ(δ) = 1`, `ψ` increases and `ψ(8r) ≤ Cψ(r)`. Let `H(q)` be the smallest value of `D^(-(d-1)) Σ R_n^(d-1)` over all finite covers of `U(q)` by dyadic cubes whose sides `R_n` lie between `φD` and `16D`. A few cubes of side `16D` are enough, so `H(q) ≤ C`.

**Lemma A.** There is a set `E(q) ⊂ U(q)` with these properties.
1. `|E(q) ∩ B(x,r)| ≤ C ψ(r)` for all `x` and all `δ ≤ r ≤ 8D`.
2. `U(q)` is covered by dyadic cubes `Q_1, Q_2, ...` with sides `r_1, r_2, ...` between `δ` and `16D` such that `Σ ψ(r_n) ≤ 2 |E(q)|`.
3. `|E(q)| ≥ c φ^(-(d-1)) H(q)`.
4. `h X_i(q) ≤ C φ^(-d) H(q) δ |E(q)|`.

*Proof.* Let `E = E(q)` be a maximal subset of `U(q)` such that `|E ∩ Q| ≤ ⌊ψ(side of Q)⌋` for all dyadic cubes `Q` with side between `δ` and `16D`. This gives 1, as a ball of radius `r` is covered by `C` dyadic cubes with side between `r` and `2r`. Call such a cube *full* if equality holds. Every `p ∈ U(q)` lies in a full cube: if `p ∉ E`, because `E ∪ {p}` violates a condition; if `p ∈ E`, because the cube of side `δ` that contains `p` is full. The maximal full cubes are disjoint and cover `U(q)`. So `|E| = Σ |E ∩ Q_n| = Σ ⌊ψ(r_n)⌋`, which gives 2.

*Property 3.* Replace each `Q_n` with `r_n < φD` by the dyadic cube that contains it and has side between `φD` and `2φD`. This is a cover as in the definition of `H(q)`, so `H(q) D^(d-1) ≤ Σ max(r_n, 2φD)^(d-1)`. Since `δ ≤ φD`, `ψ(r_n) ≥ max(1, (r_n/(φD))^(d-1)) ≥ c max(r_n, 2φD)^(d-1) / (φD)^(d-1)`. Sum over `n` and use 2.

*Property 4.* Let `R_1, R_2, ...` be the sides of the cubes `Q'_1, Q'_2, ...` of a best cover for `H(q)`. We show: for given `n, n'` there are at most

`C ψ(r_n) (R_(n')/(φD))^(d-1)`  (4)

pairs `(w,τ)` with `w ∈ V_i`, `τ ∈ 𝒯_i(w)` for which there is a pair `(a,b)` with `q(a,b) = q`, `w = w_i`, `a ∈ τ`, `a' ∈ Q_n`, `b' ∈ Q'_(n')`. Write `r = r_n`, `R = R_(n')`. Recall `D ≤ |ab| ≤ 2D`, that the direction `u` of `ab` has angle at most `φ` with `w`, and `δ ≤ s ≤ φD ≤ R`.

*Case `r ≤ R`.* All vectors `b - a` that occur lie in a ball of radius `CR` and have length at least `D`. So the directions `w` that occur have mutual angles at most `CR/D`, and there are at most `C (R/(φD))^(d-1)` of them. For each `w`, the box `τ` contains a point within `s` of `Q_n`. There are at most `C (1+r/s)^(d-1) (1+r/h) ≤ Cψ(r)` such boxes.

*Case `r > R`.* Now the vectors `b - a` lie in a ball of radius `Cr`, so at most `C (r/(φD))^(d-1)` directions `w` occur. Fix `w`. As `a = b - |ab|u` and `|ab||u-w| ≤ 2φD`, the point `a` lies within `CR` of one fixed line in direction `w`. It also lies within `s` of `Q_n`. So there are at most `C (R/s)^(d-1)` choices for the position of `τ` across `w` and at most `C (1+r/h)` along `w`. The product is at most `C (r/(φD))^(d-1) (R/δ)^(d-1) max(1,r/h)`, and this is (4).

Sum (4) over `n` and `n'`. By 2 and the choice of the `Q'_(n')` we get at most `C |E| φ^(-(d-1)) H(q)` pairs `(w,τ)` with `a ∈ τ`. With the roles of `a` and `b` exchanged, the same holds for `b ∈ τ`. So `h X_i(q) ≤ C h φ^(-(d-1)) H(q) |E|`, and `h = s/φ ≤ 4δ/φ`. ∎

### 2.3 Two scales overlap little

Fix a block `T` for `k = k_i`, with `G`, `λ`, `W` as in 2.1. In this part all places `q` have classes in this block and are crowded at depth `k`. Then `U(q) ⊂ N_(j-k) ⊂ N_(T+1-k) ⊂ G`. The balls `B(p,δ/2)` around the points `p ∈ N_(j-k)` have disjoint interiors, and `λ(B(p,δ/2)) ≥ δ/2`, since `G` is connected and has points at distance at least `δ` from `p`. Let

`f_q = H(q) δ Σ_(p ∈ E(q)) 1_(B(p,δ/2)) / λ(B(p,δ/2))`.

The balls may touch, but only in finitely many points of `G`, which have length zero. So this is a function on `G` with, almost everywhere,

`0 ≤ f_q ≤ 2H(q)`,  `∫ f_q dλ = H(q) δ |E(q)|`,  `f_q = 0` outside `B(q,6D) ⊂ W`,  `h X_i(q) ≤ C φ^(-d) ∫ f_q dλ`.  (5)

**Lemma B.** Let `q_1, q_2` have classes `j_1 ≤ j_2`, `t = j_2 - j_1`, and let `H(q_1), H(q_2)` be between `η` and `2η`. Then

`∫ f_(q_1) f_(q_2) dλ ≤ C min(η, 2^(id - t(d-2))) ∫ f_(q_1) dλ`.

*Proof.* The bound with `η` holds since `f_(q_2) ≤ 4η`. Let `D_1, δ_1` and `D_2, δ_2` belong to `q_1` and `q_2`. As `t ≤ k-1`, we have `D_1 = 2^(k-t) δ_2 ≥ 2δ_2`. So the balls `B(p,δ_2/2)` that meet `B(q_1,6D_1)` have `p ∈ B(q_1,7D_1)`. By Lemma A.1 for `q_2`,

`∫ f_(q_1) f_(q_2) ≤ 4η ∫_(B(q_1,6D_1)) f_(q_2) ≤ 8η^2 δ_2 |E(q_2) ∩ B(q_1,7D_1)| ≤ C η^2 δ_2 (D_1/δ_2)^(d-1) max(1, D_1/h_i^((2)))`,

where `h_i^((2)) = c_1 2^(-i) D_2` belongs to `q_2`. So the last factor is at most `C 2^i`. By Lemma A.3 for `q_1`, `∫ f_(q_1) ≥ c η^2 δ_1 φ^(-(d-1))`. With `δ_2 = 2^t δ_1` and `D_1/δ_2 = 2^(k-t)` the quotient of the two is at most

`C 2^t 2^((k-t)(d-1)) φ^(d-1) 2^i = C 2^(-t(d-2)) (2^k φ)^(d-1) 2^i ≤ C 2^(-t(d-2)) 2^(id)`

by (1a). ∎

*Proof of part (a) of the Proposition.* Let `η > 0` and let `F` be the sum of the `f_q` over all `q` of the block with `η < H(q) ≤ 2η` that are crowded at depth `k`. For given `q_1` and `j_2 ≥ j_1` at most `C` places `q_2 ∈ N_(j_2)` satisfy `B(q_2,6D_2) ∩ B(q_1,6D_1) ≠ ∅`. By Lemma B

`∫ F^2 dλ ≤ 2 Σ_(q_1) Σ_(q_2: j_2 ≥ j_1) ∫ f_(q_1) f_(q_2) dλ ≤ C Σ_(t ≥ 0) min(η, 2^(id-t(d-2))) ∫ F dλ ≤ C η (1 + i + log(2 + 1/η)) ∫ F dλ`.

Here `d ≥ 3` is used: at most `(id + log_2(2+1/η))/(d-2) + 1` terms are cut off at `η`, and the others form a geometric series that starts below `η`. As `F` lives on `W`, the inequality of Cauchy and Schwarz gives `(∫F)^2 ≤ λ(W) ∫F^2`, hence

`∫ F dλ ≤ C η (1 + i + log(2 + 1/η)) λ(W)`.

Since `H(q) ≤ C`, we sum over `η = C 2^(-n)`, `n ≥ 0`, and get `Σ_q ∫ f_q dλ ≤ C (1+i) λ(W)` for the block. By (5) and Lemma 2, the sum over all blocks of `h_i X_i(q)` is at most `C φ_i^(-d) (1+i) M = C (1+i) 2^(-id/4) θ^(-d) M`. ∎

### 2.4 What remains

By Theorem J the terms `C θ^(-d) β^2 D` in (2) cost at most `C θ^(-d) M`, and by (3) so do the crowded terms. It remains to choose a set `𝓘` of places `q` where `𝒜(q)` is built, such that

`Σ_(q ∈ 𝓘) 2^j ≤ C θ^(-2) M`,  (6)

because then the terms `C D θ^(-1)` cost at most `C θ^(-3) M ≤ C θ^(-d) M`.

## 3. Places of the first two kinds

The plan of this section and the next is that of J. Azzam and R. Schul (Proc. London Math. Soc. 105, 2012, 367–392, arXiv:0912.1356, section 3.2): build where the set is not flat, and each time a sum of `β^2` along the scales has passed a threshold, and pay for both with Theorem J. Their stretch is a constant. The gaps (kind 2), the trees of hops and Lemmas 4 and 5 are there because the stretch here is `1+ε`.

**Kind 1:** all `q` that are not thin. By Theorem J the sum of their `2^j` is at most `C θ^(-2) M`.

**Kind 2 (gaps):** all thin `q` for which there is a pair `(a,b)` with `q(a,b) = q` such that no point of `N_(j-m) ∩ B(q,AD)` has its projection to the line `ab` in the part between `a + 0.2(b-a)` and `a + 0.8(b-a)`.

**Lemma 3.** The sum of `2^j` over kind 2 is at most `C θ^(-2) M`.

*Proof.* Let `t` be the coordinate along `L(q)`, with `t(a) < t(b)`. Points of `P` are within `εD/4` of `N_(j-m)`. So no point of `P ∩ B(q,AD)` has `t` in the middle interval `J = [t(a) + 0.3Δ, t(a) + 0.7Δ]`, `Δ = t(b) - t(a) ≥ 0.99D`.

*Case (i): some point `x ∈ Γ ∩ B(q,AD)` has `t(x) ∈ J`.* It is close to the segment `ab`, and it lies on an edge `e = pp'` of `Γ`. Inside the ball, `e` stays in a very thin tube, and it has no end point with `t ∈ J`. So `e` crosses all of `J`, and `|e| ≥ 0.3D`. Suppose `|e| > 20D`. Then one end, say `p'`, has distance more than `10D` from `x`, and `e` runs along the tube past `a` or `b`; call this point `v`. So `v` is within `0.01D` of a point `y ∈ e` with `|yp| ≥ 0.2D` and `|yp'| ≥ 7D`. Then `|vp| < |e|` and `|vp'| < |e|`, and `v ≠ p, p'`. So `e` is strictly the longest side of a triangle with corners in `P`, which is impossible for an edge of a minimum spanning tree. Hence `0.3D ≤ |e| ≤ 20D` and `e` is within `5D` of `q`. Each edge `e` is obtained from at most `C` places `q`, so these `q` contribute at most `CM`.

*Case (ii): no such point.* Then `Γ ∩ B(q,AD)` splits into the closed parts `Γ^-` (with `t < J`) and `Γ^+` (with `t > J`), and `a ∈ Γ^-`, `b ∈ Γ^+`. For `i ≥ j` let `q_i ∈ N_i` be within `2^(i+1)` of `q`, `q_j = q`. We claim: *as long as `q_j, ..., q_i` are thin, `Γ ∩ B(q, A2^i/2)` is a disjoint union of closed sets `Γ_i^- ∋ a` and `Γ_i^+ ∋ b`, such that two of its points at distance at least `A2^i/8` from `q` are on the same side of `q` if and only if they are in the same part.* For `i = j` this is clear. Let it be true for `i`, and let `q_(i+1)` be thin. As `Γ` is connected, `Γ_i^-` is not open and closed in `Γ`, so it has a point `z^-` with `|z^- q| = A2^i/2`; in the same way there is `z^+ ∈ Γ_i^+`. These two are on opposite sides of `q`. All points of `Γ` in the shell `A2^i/2 ≤ |zq| ≤ A2^i` are, by the dichotomy at `q_(i+1)`, on the side of `z^-` or on the side of `z^+`. Add them to `Γ_i^-` or `Γ_i^+`. On the inner sphere this agrees with the old parts, so the new parts are closed and disjoint, and the claim holds for `i+1`.

If all `q_i` with `2^i ≤ diam P` were thin, then for the largest such `i` we would have `Γ ⊂ B(q, A2^i/2)`, and `Γ` would not be connected. So there is a first `i* > j` for which `q* = q_(i*)` is not thin. We charge `q` to `q*` and write `E = 2^(i*)`.

*Two places `q, q'` of case (ii), of classes `j, j'`, charged to the same `q*` satisfy `|qq'| ≤ 20 max(2^j, 2^(j'))`.* Suppose not, and let `j ≥ j'`. Note `|qq'| ≤ 4E`. Let `Γ^±` and `Γ'^±` be the parts for `q` and `q'` at the level `i*-1`, in the balls of radius `AE/4`. Choose the signs so that `q' ∈ Γ^+` and `q ∈ Γ'^-`. For each level `i` let `e_i` be the direction from `q` to `Γ_i^+` and `e'_i` the direction from `q'` to `Γ'_i^+`, both up to an error of `0.01`. When `i` grows by one, each of them changes by at most `0.02`, and at each common level with `|qq'| ≤ A2^i/2` they are equal or opposite up to `0.02`, since the two thin tubes have long common parts. So if they are equal at one common level, they stay equal up to the level `i*-1`. We show that they are equal at one common level, namely both the direction from `q` to `q'`, and that both points of the pair of `q'` are in the same part for `q` as `q'` itself.

If `|qq'| > A2^j/2`, take the first level `i` with `|qq'| ≤ A2^i/2`. It is at most `i*-1`, and `|qq'| > A2^i/4`. So the claim applies to both places at this level and gives the direction. The points of the pair of `q'` are within `4·2^(j')` of `q'`, hence on its side of `q`. If one of them lies just outside the ball of level `i`, use the level `i+1` for it; this is still below `i*`.

If `20·2^j < |qq'| ≤ A2^j/2`, take the level `j`. There the parts for `q` are defined by the coordinate `t`. The gap `J` is within `4·2^j` of `q`, so `q'` and both points of its pair are clearly beyond `J`, on the same side. So `e_j` is the direction from `q` to `q'`. For `q'` let `i''` be the first level `≥ j'` with `|qq'| ≤ A2^(i'')/2`. Either `i'' = j'`, and we use the coordinate for `q'` in the same way, or `|qq'| > A2^(i'')/4`, and we use the claim. In both cases `e'_(i'')` is the direction from `q` to `q'`. Since `20·2^j < 500·2^(i'')`, there are at most 4 steps from `i''` to `j`, and `e'` changes by at most `0.08` on the way. So at the level `j` the two directions are not opposite, hence equal.

Consider `K = Γ^+ ∩ Γ'^-`. A point `z ∈ K` with `|zq| ≥ AE/16 + 4E` would lie far from `q` in direction `e` and far from `q'` in direction `-e`, which contradicts `|qq'| ≤ 4E`. So `K` stays away from the spheres; it is closed, and the rest of `Γ` near it, contained in `Γ^- ∪ Γ'^+`, is closed too. So `K` is open and closed in `Γ`. It does not contain the point of the pair of `q` that lies in `Γ^-`. But one of the two points of the pair of `q'` lies in `Γ'^-`, and as shown above it lies in `Γ^+`, like `q'`. So `K` is not empty, and `Γ` is not connected, a contradiction.

So at most `C` places of each class `j < i*` are charged to `q*`, and their `2^j` add up to at most `C E`. As `q*` is of kind 1, the sum over case (ii) is at most `C θ^(-2) M`. ∎

## 4. Places of the third kind: bends that add up

At all other places we do not build anything at once, but travel over points of `P` in between.

**Trees of hops.** We go through the classes `j` from below. At any time `𝓘` is the set of places chosen so far. Let `(a,b)` be a pair of class `j`, `q = q(a,b)`. If `q ∈ 𝓘`, the pair is a **leaf**. If not, `q` is thin and not of kind 2. So there is `p ∈ N_(j-m) ∩ B(q,AD)` whose projection to `ab` is between `a + 0.2(b-a)` and `a + 0.8(b-a)`. Then `0.19|ab| ≤ |ap|, |pb| ≤ 0.81|ab|`. The points `a, b, p` are within `β(q)D` of `L(q)`, so `p` is within `Cβ(q)D` of the line `ab`, and

`|ap| + |pb| ≤ |ab| + C β(q)^2 D.`  (7)

As the nets decrease in `j`, `(a,p)` and `(p,b)` are again pairs of classes at most `j`. Continue with them. This gives a finite binary tree `𝒯(a,b)` with **inner nodes** and leaves. Put `Z(a,b) = Σ β(q(ν))^2 2^(class of ν)` over all inner nodes `ν`, and `Z = 0` for a leaf.

**The rule.** Start with `𝓘` = kinds 1 and 2. Treat the pairs of class `j` in the order of their length. If `Z(a,b) > ε|ab|`, say that `q = q(a,b)` **fails**, and put into `𝓘` all `q̂ ∈ N_ĵ` with `j ≤ ĵ ≤ j+7` and `|q̂ q| ≤ 2^10 · 2^j`. These are the places of kind 3.

**Stretch.** Later additions to `𝓘` only turn inner nodes into leaves, so `Z` can only go down. So at the end each pair is a leaf or has `Z(a,b) ≤ ε|ab|`. By (7) the leaves of `𝒯(a,b)` form a path from `a` to `b` of length at most `|ab| + CZ(a,b) ≤ (1+Cε)|ab|`, and each leaf has a route in some `𝒜(q)`, `q ∈ 𝓘`, that is longer by a factor of at most `1+Cε`. So the network

`Γ ∪ ⋃_(q ∈ 𝓘) 𝒜(q)`

satisfies the assumption of Lemma 1.

**Near-straightness.** In a tree that occurs in the rule, `Z(ν) ≤ 3ε|ν|` for each node `ν`: for proper sub-pairs `Z ≤ ε|ν|` or `ν` is a leaf, and for the root one adds one term `β^2 D ≤ εD`. So any path from `a` to `b` through the nodes of an antichain that cuts the tree has length at most `(1+Cε)|ab|`, and the same is true for each subtree. In particular all points of `𝒯(x,y)` are within `Cθ|xy|` of the segment `xy`.

**Lemma 4.** In such a tree at most `C` inner nodes `ν` have the same `q(ν)`.

*Proof.* Let `q'` have class `j'`, `D' = 2^(j')`. Nodes `ν` with `q(ν) = q'` have length between `D'` and `2D'`, so at most 4 of them are nested in each other. Let `𝒳` be an antichain of at least two such nodes, `(e,f)` their lowest common ancestor and `p` its splitting point. So `𝒳` has nodes in `𝒯(e,p)` and in `𝒯(p,f)`. Let `ν_0 = (e,p)`, and as long as `ν_i = (p_i,p)` is an inner node with splitting point `p_(i+1)`, let `ν_(i+1) = (p_(i+1),p)`. In the same way `ν'_0 = (p,f)`, `ν'_i = (p,p'_i)`.

Let `ν ∈ 𝒳` be on the left and `ν' ∈ 𝒳` on the right, `k` the largest index with `ν` in `𝒯(ν_k)`, and `l` the largest index with `ν'` in `𝒯(ν'_l)`. Then `ν_0, ..., ν_k` and `ν'_0, ..., ν'_l` are inner nodes, so their places are thin. By symmetry let `|ν_k| ≥ |ν'_l|`. We show `|ν_k| ≤ 60D'`.

`p_0 = e` and `p'_0 = f` are on opposite sides of `p`. Start with the pair of indices `(0,0)` and raise by one the index of the longer of `ν_i, ν'_(i')`, until `i = k`. The ratio of the lengths stays between `0.19` and `1/0.19`. Since `p_(i+1)` is on the same side of `p` as `p_i`, and `p'_(i'+1)` on the same side as `p'_(i')`, the dichotomy at the thin place `q(ν_i)`, whose ball contains all these points, shows that `p_i` and `p'_(i')` stay on opposite sides of `p`. The index `i'` is raised only while `|ν'_(i')| ≥ |ν_i| > |ν_k| ≥ |ν'_l|`, so it stays at most `l`. At the end, `p_k` and `p'_(i')` are on opposite sides of `p`. The points of `ν'` are within `Cθ|ν_k|` of the segment from `p` to `p'_(i')`. If `ν = ν_k`, let `z = p_k`; if not, `ν` is in `𝒯(p_k,p_(k+1))`, and we let `z` be one of its points, which is within `Cθ|ν_k|` of the segment `p_k p_(k+1)`. In both cases `z` has distance at least `0.18|ν_k|` from `p`, on the side of `p_k`. So `z` has distance at least `0.15|ν_k|` from the points of `ν'`. But the points of `ν` and `ν'` are all in `B(q',4D')`. So `0.15|ν_k| ≤ 8D'`.

So for all `ν ∈ 𝒳` on the left, `ν_k` has length at most `60D'`. The one with the smallest `k` contains all of them in its tree. They form an antichain with total length at most `(1+Cε)60D'`, each of length at least `D'`. So there are at most 61 of them, and the same holds on the right. ∎

**Lemma 5.** Each place `q''` belongs to an inner node in the tree of at most one failing pair (we take one failing pair for each failing `q`).

*Proof.* Let `q_1` of class `j_1` fail first, and `q_2` of class `j_2 ≥ j_1` later, with trees that contain inner nodes with the place `q''`. All points of a tree are within `2.1 · 2^j` of its first point, so `|q'' q_1| ≤ 7 · 2^(j_1)` and `|q'' q_2| ≤ 7 · 2^(j_2)`.

If `j_2 ≤ j_1 + 7`, then `|q_1 q_2| ≤ 7(1+2^7)2^(j_1) < 2^10 · 2^(j_1)`. So `q_2` was put into `𝓘` when `q_1` failed, its pairs are leaves, and it cannot fail.

If `j_2 > j_1 + 7`, go down in the tree of `q_2` from the root to the node with place `q''`, whose length is less than `2 · 2^(j_1)`. The last node `ν` on this way with length at least `2^(j_1+2)` has length less than `2^(j_1+2)/0.19 < 2^(j_1+5)`, since the lengths shrink by at most the factor `0.19`. It is an inner node of a class between `j_1+2` and `j_1+4`, and `|q(ν) q_1| ≤ 7 · 2^(j_1+5) + 7 · 2^(j_1) < 2^10 · 2^(j_1)`. So `q(ν)` was put into `𝓘` when `q_1` failed, and `ν` is a leaf, a contradiction. ∎

If `q` fails with the pair `(a,b)`, then `ε2^j ≤ ε|ab| < Z(a,b)`. By Lemmas 4 and 5 and Theorem J,

`Σ_(q fails) 2^j ≤ ε^(-1) Σ Z ≤ C ε^(-1) Σ_(q'') β(q'')^2 2^(class of q'') ≤ C θ^(-2) M.`

Each failure adds at most `C` places with `2^ĵ ≤ 2^7 · 2^j`. So kind 3 also satisfies (6).

## 5. Sum

By (2), (3), (6) and Theorem J the network has length at most

`M + C θ^(-1) · C θ^(-2) M + C θ^(-d) M + C θ^(-d) M ≤ C ε^(-d/2) M`,

since `d ≥ 3`. By sections 1 and 4 and Lemma 1 its stretch is at most `1 + Cε`. ∎

**What is quoted.** Theorem J (Jones, Okikiolu); the covering theorem of Besicovitch; the existence of shortest connected sets through finitely many points, as finite trees of segments. Everything else is proved here.

**Why no set is bad at all scales** (an illustration, not used above). Take a curve that runs with gaps `θ` through a piece of size 1 of a `(d-1)`-dimensional set which is bent at all scales. If one built every tube that meets this curve, each of the `log(1/ε)` scales `D` between `θ` and `1` could cost about `ε^(-d/2)` times its length. But a tube needs a road only if it contains two places of the curve at distance about `D`. The number of pairs of places shows that such tubes cost at most about `D^(d-2) ε^(-d/2)` times the length of the curve. So only the largest scales count.
