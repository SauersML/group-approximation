---
rg: 2
id: regular-rates-osgood-criterion-proof
kind: route
title: "Every giant empire has a history of many crowded squares that no giant had touched before; for these the product bounds for bounded rates hold"
target: regular-rates-percolate-iff-the-osgood-integral-is-finite
requires: [empires-percolate-iff-the-osgood-integral-is-finite]
---

This proof uses Propositions 3 to 6 of `empires-percolate-iff-the-osgood-integral-is-finite-proof`, called [E] below.

## 0. Result

As in [E]: cells are unit squares, `|A|` is the number of cells of `A`, `diam(A)` the side of the smallest square that contains `A` (at most `n` on the torus `(Z/nZ)^2`), distances are in the maximum norm, `B(y,r)` is the set of cells at distance at most `r` from `y`. At time 0 every cell is an empire. Let `h: [1,∞) → (0,∞)` be nondecreasing, `I(h) = ∫_1^∞ dx/(x h(x))`. We call `h` *regular* if there is `D` with

(1) `h(x^2) ≤ D h(x)` for all `x ≥ 1`.

**Theorem.** Let `h` be regular with `I(h) = ∞`, and let adjacent empires on the torus merge at intensities `r(A,B) ≤ h(max(|A|,|B|))`, which may depend on everything, also on the past. Then for every `T`

`sup_n P_n(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`.

**Corollary.** Let `h` be regular and `c h(L(A,B)) ≤ r(A,B) ≤ C h(|A| + |B|)` with constants `c, C > 0`, where `L` is the length of the common border. If `I(h) = ∞`, there is no percolation, in the sense of the Theorem. If `I(h) < ∞`, there is percolation, by part (b) of [E].

*Proof.* `|A| + |B| ≤ 2 max(|A|,|B|)`, and (1) gives `h(2x) ≤ h(x^2) ≤ D h(x)` for `x ≥ 2`; the value `x = 1` only changes the constant. So `C h(|A|+|B|) ≤ C' h(max(|A|,|B|))`, and `C'h` is regular with `I(C'h) = ∞`. ∎

*Remarks.* (1) By (1), `h(x) ≤ C(1 + log x)^p` with `p = log_2 D`. (2) If `h` is not regular, put `φ(v) = h(e^v)` and `φ_p(v) = sup_{w ≥ v} φ(w)(v/w)^p` for `v ≥ 1`. This is the smallest function above `φ` with `φ_p(w) ≤ φ_p(v)(w/v)^p` for `w ≥ v`. It is nondecreasing. So the Theorem also covers every `h` for which `∫_1^∞ dv/φ_p(v) = ∞` for some `p`. Some condition is needed, see Theorem 3 in `rates-of-the-larger-empire`.

**Idea.** Look at squares of side `M(t)`, where `log M` grows with speed about `h(M)`. As long as no empire of diameter `≥ M^β` is near, all rates near the square are at most `h(M^{2β}) ≤ C h(M)`, and the argument of [E] works. Larger empires (*giants*) are rare. The rates next to them are larger, but only by a power of `log diam`, so in the time that counts a giant grows in width by little. It spoils only a small region, and when the scale `M` has become much larger than the giant was, this region no longer matters. To make this rigorous we give every giant a history that consists of many bad squares at which no giant had been before. For these the bounds of [E] hold, with products.

## 1. Constants, steps, giants

`s = 2^-15`; `β = 2560`; `x ≤ 10^-10` is given. `K` is a power of 4, at least 64 and at least `128 A A_3`, with the constants of [E, Propositions 4 and 6]. `M_0` is a power of 4 that is large, depending on `x, K, T, h`. "Large enough" below always means this. Put

`M_j = K^j M_0`, `H_j = M_{j+1}^β`, `F_j = h(H_j^2)`, `t_0 = 0`, `t_{j+1} = t_j + s/(4F_j)`, `J_j = [t_j, t_{j+1})`.

By (1), `F_j ≤ h(M_j^{2^14}) ≤ D^14 h(M_j)`, and `∫_{M_j}^{M_{j+1}} dx/(x h(x)) ≤ log K/h(M_j)`. So `I(h) = ∞` gives `t_j → ∞`. Let `J` be the first index with `t_J ≥ T`. Then `t_J ≤ T + s/(4h(1))`. We take `n ≥ 100 M_J` and look at the process up to time `t_J`.

An empire at a time `t ∈ J_j` is a **giant** if its diameter is at least `H_j`. A set is *touched* by an empire if it has a cell in common with it. Put

`ρ_m = M_1^{40 · 2^m}`, `m = 0, 1, 2, ...`, so `ρ_{m+1} = ρ_m^2` and `ρ_6 = H_0`.

A giant has *class* `m` if its diameter is in `[ρ_m, ρ_{m+1})`. All classes are `≥ 6`.

**Grids of time.** Let `G_m` be the division of `[0,t_J)` into the `J_j`, and of each `J_j` into equal intervals of length at most `s/(4h(ρ_{m+1}^2))`, as few as possible. If `J_j` contains a giant of diameter `< ρ_{m+1}`, then `M_{j+1}^β < ρ_{m+1}`. So the number `Q_m` of intervals of `G_m` in which there can be such giants is at most `log ρ_{m+1} + 4 t_J h(ρ_{m+1}^2)/s + 1`. By the first remark this is at most a constant times a power of `log ρ_m`. So, if `M_0` is large enough,

(2) `Q_m + 1 ≤ ρ_m^{1/2000}` for all `m`.

**Clean squares.** For a square `b` of side `M` let `N(b)` be the set of cells at distance at most `4M` from `b`. If `b` has side `M_i`, then `b` is *clean before `u`* if at no time `t < u` a giant of diameter `≥ M_i^{1/5}` touches `N(b)`. So giants that are much smaller than `M_i` are ignored.

As in [E], `X_b(t) = Σ min(1, diam(C)/M)^3` over the empires `C` that meet `b` at time `t`, for a square `b` of side `M`.

**Leaves.** A *leaf* is `λ = (b, j, m, I)` with a square `b` of side `M_{j+1}` and an interval `I = [u,u')` of `G_m` in `J_j`. Let `E_λ` be the event that `b` is clean before `u`, and that there is `t ∈ I` with `X_b(t) ≥ 1` such that during `[u,t]` no empire of diameter `≥ ρ_{m+1}` touches `N(b)`.

Two squares `b, b'`, perhaps of different side, are *separated* if the distance of `N(b)` and `N(b')` is at least the smaller of the two sides. For equal sides `M` this says that `b` and `b'` have distance at least `9M`, as in [E]. A family of leaves is separated if its squares are.

## 2. Every giant leads to a top

Let `m ≤ n' ≤ m+6`. (We shall use only `n' = m` and `n' = m+5`.) There is an **`(m,n')`-top** at the cell `y` if for some interval `I = [u,u')` of `G_{n'}` and some `t ∈ I`

* `y` belongs at time `t` to a giant with diameter in `[ρ_m, ρ_{n'+1})`,
* no empire of diameter `≥ ρ_{n'+1}` touches `B(y,ρ_m^2)` during `[u,t]`,
* no giant of diameter `≥ ρ_m` touches `B(y,ρ_m^2)` before `u`.

The top is said to happen at time `t`.

**Lemma 1.** Let `y` belong to a giant of class `m` at time `t`. Then there is a chain of cells `y = y_0, y_1, ..., y_a`, each `y_i` in a giant of class `m_i` at a time `≤ t`, with `m = m_0 ≤ m_1 ≤ ... ≤ m_a =: k`, such that there is a `(k,k)`-top at `y_a`, at a time `≤ t`. For each `l`, all `y_i` up to and including the first one with `m_i ≥ l` have distance at most `ρ_{l-1}^{2.1}` from `y`. All `y_i` have distance at most `ρ_k^{2.1}` from `y`.

*Proof.* Let `y_i` belong to the giant `C_i` of class `m_i` at time `s_i`, in the interval `[u,u')` of `G_{m_i}`. If an empire of diameter `≥ ρ_{m_i+1}` touches `B(y_i, ρ_{m_i}^2)` at a time in `[u,s_i]`, then it is a giant, since it is larger than `C_i` and the step `J_j` is the same. Let `y_{i+1}` be a common cell. The class goes up. If not, but a giant of diameter `≥ ρ_{m_i}` touches `B(y_i, ρ_{m_i}^2)` before `u`, let `y_{i+1}` be a common cell. The class goes up, or it stays and the interval of `G_{m_i}` is an earlier one. If neither is the case, there is an `(m_i,m_i)`-top at `y_i`. On the torus the classes are bounded, so the chain ends. In class `m'` it makes at most `Q_{m'}` moves, each by at most `ρ_{m'}^2`. By (2), the moves made in classes `< l` add up to at most `Σ_{m' < l} ρ_{m'}^{2+1/2000} ≤ ρ_{l-1}^{2.1}`. ∎

**Lemma 2.** Let `m ≥ 6`, `z = ρ_{m-6} = ρ_m^{1/64}`. Suppose that no giant of diameter `≥ ρ_m` touches `B(y,ρ_m^2)` before `u`. If a cell `y'` at distance at most `ρ_m^{1.4}` from `y` belongs to a giant of diameter `≥ z` before `u`, then there is an `(m-6,m-1)`-top before `u` at distance at most `z^{2.1}` from `y'`.

*Proof.* The same with the single grid `G_{m-1}`: from `y_i`, in the interval `[u_i,u_i')`, go to a cell of `B(y_i,z^2)` that belongs to a giant of diameter `≥ z` before `u_i`, as long as there is one. There are at most `Q_{m-1}` moves, and `Q_{m-1} z^2 ≤ ρ_m^{1/4000} z^2 ≤ z^{2.1}`. All giants on the way have diameter `< ρ_m`. ∎

## 3. Every top comes from many leaves

For `m ≤ n' ≤ m + 6` we define sets `𝓕_{m,n'}(y)` of separated families of leaves, such that

(3) if there is an `(m,n')`-top at `y` at time `t`, then there is `Λ ∈ 𝓕_{m,n'}(y)` such that `E_λ` holds for all `λ ∈ Λ`, by events up to time `t`;

(4) for all `Λ ∈ 𝓕_{m,n'}(y)` and all squares `b` of leaves in `Λ`, `N(b) ⊂ B(y,ρ_m^{1.6})`, and the side of `b` is at most `ρ_m^{1/20}`;

(5) `Σ_{Λ ∈ 𝓕_{m,n'}(y)} x^{|Λ|} ≤ ρ_m^{-300}`.

The definition is by induction on `m`. Write `ρ = ρ_m`, and let `C`, `I = [u,u') ⊂ J_j` and `t` be as in the definition of a top. Put `M = M_{j+1}`. As `C` is a giant, `M^β ≤ ρ_{n'+1} ≤ ρ^128`, so `M ≤ ρ^{1/20}`.

**A path without larger giants.** Let `m ≥ 6` and `z = ρ^{1/64}`. Take a maximal set of cells in `B(y,ρ^{1.5})`, with mutual distances at least `ρ^{0.3}`, at which there are `(m-6,m-1)`-tops before `u`.

*Case (i): the set has at least `q = 256` elements.* We take `q` of them, `y_1, ..., y_q`, and one family from each `𝓕_{m-6,m-1}(y_i)`. By (4) for `m-6` the union is separated, and (4) holds for it. The sum of `x^{|Λ|}` over all these unions is at most

`(ρ^{3.1} z^{-300})^q = ρ^{793.6 - 1200} ≤ ρ^{-300}/3`.

*Otherwise* the set is `{p_1, ..., p_{q'}}` with `q' < q`. By Lemma 2,

(6) each cell of `B(y,ρ^{1.4})` that belongs to a giant of diameter `≥ z` before `u` has distance at most `2ρ^{0.3}` from some `p_i`.

Since `diam(C) ≥ ρ`, there is a path in `C` from `y` to a cell at distance `⌈ρ/4⌉` from `y`; we stop it when it gets there. The balls `B(p_i, 3ρ^{0.3})` cover at most `q(6ρ^{0.3} + 1)` of the possible distances from `y`. So there is a free interval of `ρ^{0.9}` distances, and a piece `π` of the path that crosses it and meets none of these balls.

If `m ≤ 5`, no giant touches `B(y,ρ^2)` before `u`, since all giants have diameter `≥ ρ_6`. We take the whole path for `π`.

**Squares along the path.** For each `y` and `M` fix a grid of squares of side `M` around `y` that covers `B(y,⌈ρ/4⌉)` and nothing beyond distance `ρ/4 + 2M`. As `ρ ≤ n`, it is less than `0.6n` wide, so squares that are separated in the grid are separated on the torus. The squares that meet `π` form a connected set of at least `ρ^{0.8}` squares. As in [E, Proposition 6], it contains a set `S` of exactly `N = ⌈ρ^{1/2}⌉` separated squares that is connected for the relation "index distance at most 19". For given first square there are at most `5000^N` such sets. Each `b ∈ S` meets `C`, and `diam(C) ≥ ρ ≥ M`, so `X_b(t) ≥ 1`. If `b` is clean before `u`, then `E_λ` holds for `λ = (b,j,n',I)`, since `N(b) ⊂ B(y,ρ^2)`.

*Case (ii): at least `N/2` squares of `S` are clean before `u`.* We take `⌈N/2⌉` of the leaves `(b,j,n',I)`. There are at most `Q_{n'} ≤ ρ^{0.1}` choices for `I`, which determines `j`, at most `ρ^2` for the first square, `5000^N` for `S` and `2^N` for the subset. So the sum of `x^{|Λ|}` is at most `ρ^{2.1} (10^4 x^{1/2})^N ≤ ρ^{2.1} 10^-N ≤ ρ^{-300}/3`, if `M_0` is large enough.

*Case (iii): more than `N/2` squares of `S` are not clean before `u`.* Then `m ≥ 6`. Let `b` be such a square. There are a cell `y' ∈ N(b)` and a giant `C'` that contains `y'` before `u`, with `diam(C') ≥ M^{1/5}`. By (6) and the choice of `π`, `diam(C') < z`. Take the chain of Lemma 1 from `y'`. If it reached a class `≥ m-6`, then at a distance of at most `ρ_{m-7}^{2.1} ≤ ρ^{0.1}` from `y'` there would be a cell in a giant of diameter `≥ z` before `u`, against (6), since `y'` has distance at least `2.5ρ^{0.3}` from all `p_i`. So the chain ends with a `(k,k)`-top at a cell `y_b`, with `k ≤ m-7`. Since `M^{1/5} ≤ diam(C') < ρ_k^2`, we have `M ≤ ρ_k^10`, and the distance of `y_b` from `b` is at most `4M + ρ_k^{2.1} ≤ ρ_k^11`.

As `Σ_k 2^{-k-2} ≤ 1/2`, there is `k ≤ m-7` that belongs to at least `2^{-k-2}N` squares of `S`. At most `9ρ_k^24` squares of the grid are within distance `ρ_k^12` of a given one, and `36 · 2^k ≤ ρ_k`. So we can choose exactly `N_k = ⌈N ρ_k^{-25}⌉` of these squares with mutual distances at least `ρ_k^12`. Here `ρ_k ≤ ρ^{1/128}`, so `N_k ≥ ρ^{0.3}`. We take one family from `𝓕_{k,k}(y_b)` for each chosen `b`. The `y_b` have mutual distances at least `ρ_k^11`, so by (4) for `k` the union is separated, and (4) holds for it.

*Counting in case (iii).* There are at most `ρ^{0.1}` choices for `j`. Walk around a spanning tree of `S`; this takes at most `2N` steps, each by index distance at most 19. Order the chosen squares by the times of the first visits. There are at most `(6N/N_k)^{N_k}` choices for these times. Given the times, there are at most `ρ^2` choices for the first chosen square, and `(39g)^2` for the next one after `g` steps. The product of these numbers of places is at most `ρ^2 (160 N/N_k)^{2N_k}`, since the `g` add up to at most `2N`; the factor `(6N/N_k)^{N_k}` for the times comes on top. For `y_b` there are at most `ρ_k^23` choices for given `b`. As `N/N_k ≤ ρ_k^25`, the sum of `x^{|Λ|}` is, by (5) for `k`, at most

`ρ^{2.1} (10^6 ρ_k^{75 + 23 - 300})^{N_k} ≤ ρ^{2.1} ρ_k^{-ρ^{0.3}}`.

The sum over `k ≤ m` is at most `ρ^{-300}/3`, if `M_0` is large enough. Together the three cases give (3), (4) and (5). ∎

## 4. The probability of leaves

**Proposition.** Let `0 ≤ i ≤ J`. Let `Λ` be a family of leaves `(b,j,m,I)` with `j < i`, and let `c_1, ..., c_r` be squares of side `M_i`, all separated. Then

(7) `E[ Π_{λ ∈ Λ} 1_{E_λ} · Π_k X_{c_k}(t_i) 1{c_k is clean before t_i} ] ≤ x^{|Λ| + r}`.

*Proof.* Induction on `i`. For `i = 0` there are no leaves, and `X_c(0) = M_0^2 M_0^-3 ≤ x`. Suppose (7) holds for `i`. For `i+1` let `Λ_0 ⊂ Λ` be the leaves with `j < i`. Let `𝓑` be the set of all other squares: those of the leaves with `j = i`, and the `c_k`. They have side `M_{i+1}`.

*In time.* For `b ∈ 𝓑` let `ϑ_b` be `t_{i+1}` if `b` is one of the `c_k`, and the first `t ∈ I` with `X_b(t) ≥ 1` if `b` belongs to a leaf `(b,i,m,I)` (`ϑ_b = ∞` if there is none). Let `κ_b` be the first time at which the conditions on giants and empires near `N(b)` are broken: `b` is not clean any more, before `t_{i+1}` or before the start of `I`; or, during `I`, an empire of diameter `≥ ρ_{m+1}` touches `N(b)`. Since `H_i > M_{i+1}^{1/5}`, no giant is ignored during `J_i`: if one touches `N(b)`, then `b` is not clean any more. So from `t_i` to `min(ϑ_b, κ_b)` the pairs of empires that both meet `N(b)` merge at intensity at most `F_i`, and during `I` at most `h(ρ_{m+1}^2)`. The integral of this bound over time is at most `s/4 + s/4`.

Now we argue as in [E, Proposition 5], with these changes. In Proposition 3 the factor `k` gets its own bound `F_k(t)`, a function of time, and the parameter `s - ∫F_k`. The factor is stopped at `ϑ_b` and set to 0 at `κ_b`; for a leaf it is also 0 if `ϑ_b = κ_b`, and it is set to 0 at the end of `I` if `ϑ_b` has not come by then. The product stays a nonnegative supermartingale, because a merger of kind (i) changes one factor only. At the end the parameters are at least `s/2 > 0`. This gives

`E[Π_{b ∈ 𝓑} X_b(ϑ_b) 1{ϑ_b < κ_b, or ϑ_b = t_{i+1} ≤ κ_b} | past up to t_i] ≤ Π_{b ∈ 𝓑} 64 A X_{Λ'_b}(t_i) 1{b is clean before t_i}`,

where `Λ'_b` is the set of cells at distance at most `2M_{i+1} + 1` from `b`, and `X_{Λ'_b}` is formed with `M_{i+1}`. On `E_λ` we have `X_b(ϑ_b) ≥ 1` and `ϑ_b < κ_b`.

*From one scale to the next.* By the proof of [E, Proposition 6], `X_{Λ'_b}(t_i)` is at most a sum of products of variables `X_c(t_i)`, with separated squares `c` of side `M_i` within `M_{i+1}` of `Λ'_b`. If each factor `X_c` is replaced by a number `x' ≤ 10^-4`, the sum is at most `A_3 K^-1 x'`. So we have to show: for all choices of these squares, for all `b ∈ 𝓑`,

(8) `E[ Π_{Λ_0} 1_{E_λ} · Π_b 1{b is clean before t_i} · Π_c X_c(t_i) ] ≤ x^{|Λ_0|} (2x)^{number of the c}`.

Then (7) for `i+1` follows, since `64 A A_3 K^-1 · 2x ≤ x`.

Let `c` belong to `b`. We have `N(c) ⊂ N(b)`, and even the cells at distance at most `M_i` from `N(c)` lie in `N(b)`, since `3M_{i+1} + 1 + 6M_i ≤ 4M_{i+1}`. Suppose `c` is not clean before `t_i`. Then a giant `C'` with `diam(C') ≥ M_i^{1/5}` contains a cell `y' ∈ N(c)` before `t_i`. Follow the chain of Lemma 1 from `y'`. As long as it stays in `N(b)`, all giants on it have diameter `< M_{i+1}^{1/5}`, since `b` is clean. So by Lemma 1 the distance from `y'` stays below `(M_{i+1}^{1/5})^{2.1} ≤ M_i^{1/2}`, and the chain does not leave `N(b)`. It ends with a `(k,k)`-top at a cell `y_c`, with `M_i^{1/10} ≤ ρ_k ≤ M_{i+1}^{1/5}`. By (3) there is `Λ_c ∈ 𝓕_{k,k}(y_c)` such that `E_λ` holds for all `λ ∈ Λ_c`, with `j(λ) < i`. By (4) the sets `N(b')` for its squares `b'` are within `2M_i^{1/2}` of `N(c)`, and their sides are at most `M_i^{1/2}`. So we can replace each `c` that is not clean by the leaves in `Λ_c`, and the whole family stays separated: the other squares of side `M_i` have distance at least `9M_i` from `c`, the squares that belong to other `b ∈ 𝓑` are at distance at least `M_{i+1}` from `N(b)`, and `N(b)` has at least the distance of the side of `b'` from `N(b')` for each square `b'` of a leaf in `Λ_0`.

We always have `X_c ≤ M_i^2`. For `y_c` there are at most `100 M_i^2` choices for each `k`, and there are at most 3 values of `k`. By (5), the sum over `y_c` and `Λ_c` of `X_c x^{|Λ_c|}` is at most `300 M_i^4 · M_i^{-30} ≤ x`. So (7) for `i` gives (8): each clean `c` contributes at most `x`, and each other one at most `x`. ∎

## 5. End of the proof

Let `b` be a square of side `M_J` that contains 0. If the empire of 0 has diameter `≥ M_J` at time `T`, then also at time `t_J`, so `X_b(t_J) ≥ 1` at that time. (At `t_J` we take the state just before.) By (7) the probability of this, with `b` clean before `t_J`, is at most `x`. If `b` is not clean before `t_J`, then by Lemma 1 there is a `(k,k)`-top with `ρ_k ≥ M_J^{1/10}` at a distance of at most `4M_J + ρ_k^{2.1} ≤ ρ_k^11` from `b`. By (3), (5) and (7), without squares `c_k`, the probability of this is at most `Σ_k ρ_k^{23 - 300} ≤ x`, over the `k` with `ρ_k ≥ M_J^{1/10}`. So

`P_n(diam of the empire of 0 at time T ≥ M_J) ≤ 2x` for all `n ≥ 100 M_J`.

`M_J` depends on `x, T, h` only, and `x` can be as small as we like. For `n < 100M_J` the diameter is less than `100M_J`. ∎

*Remark on the plane.* As in `rates-of-the-larger-empire`, the Theorem holds in the plane for all processes that are local limits of processes on tori. In Lemma 1 we used that the chain ends. In the plane it might go on for ever, through larger and larger empires; these are the empires that come in from infinity.

*Where (1) is used.* First, `h(M^{2β}) ≤ C h(M)`: rates next to empires that are larger than typical only by a power are of the usual size. Second, `h(ρ^2)` is smaller than a small power of `ρ`: a giant grows slowly in width, compared with its diameter. The second point needs much less than (1).

## 6. Changes after the second reading

The second reader read a draft without the header. Since then only these places have changed, all at the reader's suggestion:

* the exponent in the definition of `H_j` is called `β`, not `B`, because `B(y,r)` is a ball;
* section 2: the remark in brackets that only `n' = m` and `n' = m+5` are used;
* section 3, counting in case (iii): the sentence on the product of the numbers of places and the factor for the times;
* section 4: the old leaves are called `Λ_0`, not `Λ'`; the sentence with `H_i > M_{i+1}^{1/5}`; and the sentence on when a factor is stopped or set to 0.
