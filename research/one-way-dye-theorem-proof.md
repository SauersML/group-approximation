---
rg: 2
id: one-way-dye-theorem-proof
kind: route
title: "Move a few binary digits to the front: every group of pieces gets the right mixture and neighbours stay near each other at every scale"
target: one-way-dye-theorem
requires: []
---

All logarithms have base 2. `TV(e,f) = (1/2) Σ|e(λ) - f(λ)|`. An *`S`-interval of length `h`* is a set `{x, Sx, ..., S^(h-1) x}` with `h` points.

**Plan.** We cut long pieces of orbits of `S` and of `T` into blocks and give both the same new order, that of a dyadic odometer. For `S` we sort the blocks by type; then the new neighbours have small distance on average (5.2). For `T` we need the opposite: old neighbours must stay near each other in the new order, at every scale and with bounds that do not depend on `T`. This is Lemma 1.

## 1. The digit lemma

A *dyadic interval* of length `2^d` is a set `[c 2^d, (c+1) 2^d)`.

**Lemma 1.** *Let `0 < ε < 1`, `M >= 2`, `J = ⌈2 log(M/ε²)⌉`, `K = 2^J`, and `q = 2^k` with `k >= J`. Let `u` be any word of length `q` in at most `M` letters, with letter frequencies `f`. There is a bijection `g` of `[0,q)` such that*

- **(a)** *if `i, i'` are in the same dyadic interval of length `2^d`, then `|g(i) - g(i')| < K 2^d`, for every `d >= 0`;*
- **(b)** *let `e_a` be the letter frequencies of the reordered word `u∘g^(-1)` on the group `[aK, (a+1)K)`. The mean of `TV(e_a, f)` over all `a` is at most `ε`.*

*Both stay true if `g` is changed inside the groups.*

*Proof.* Only letters with `f(λ) > 0` matter. For an interval `D` let `f_D` be the letter frequencies of `u` on `D`, and let

    A_d = mean over the dyadic intervals D of length 2^d of  Σ_λ (f_D(λ) - f(λ))²/f(λ),      Δ_d = A_d - A_(d+1)    (0 <= d < k).

By convexity `Δ_d >= 0`. Moreover `A_k = 0`, and `A_0 = (number of letters) - 1 < M`. So `Σ Δ_d < M`.

Write `i = Σ i_d 2^d` in binary. Let `L` be a set of `J` digit places. Let `R` be a random automorphism of the binary tree: `(Ri)_d = i_d + r_d(i_(d+1), ..., i_(k-1))` mod 2, where all bits `r_d(·)` are independent and fair. This is the uniform distribution on a finite group, so `R^(-1)` has the same distribution. `R` maps dyadic intervals to dyadic intervals. Let `g(i)` be the number whose lowest `J` digits are the digits of `Ri` at the places in `L`, and whose higher digits are the other digits of `Ri`, in their old order.

*(a)* If `i, i'` are in the same interval of length `2^d`, then `Ri` and `Ri'` have the same digits at all places `>= d`. At most `d` places below `d` are outside `L`. So `g(i)` and `g(i')` have the same digits at all places `>= J + d`.

*(b)* A group is `g(R^(-1) G)`, where `G` is the set of all `z` with given digits outside `L`. Let `z, z'` be in `G`, and let `d` be the highest place at which they differ. Then `R^(-1) z` and `R^(-1) z'` are independent random points in the two halves `E_0, E_1` of a random dyadic interval `E` of length `2^(d+1)`. Since `ab = 2((a+b)/2)² - (a²+b²)/2`,

    E Σ_λ (1[u(R^(-1)z) = λ] - f(λ)) (1[u(R^(-1)z') = λ] - f(λ)) / f(λ)  =  2 A_(d+1) - A_d.

For `z = z'` the value is `A_0`. For `d` in `L` let `r(d)` be the number of elements of `L` above `d`; we use the same notation for `d` outside `L`. Among all pairs `(z,z')` the fraction `2^(-r(d)-1)` has the highest difference at `d`, for `d` in `L`. The fraction `2^(-J)` has `z = z'`. Hence

    E Σ_λ (e_G(λ) - f(λ))²/f(λ)  =  2^(-J) A_0 + Σ_(d in L) 2^(-r(d)-1) (2 A_(d+1) - A_d)  =  Σ_(d not in L) 2^(-r(d)) Δ_d.        (1.1)

For the last step insert `A_d = Σ_(d' >= d) Δ_(d')`. If `d'` is not in `L`, then `Δ_(d')` gets the coefficient `2^(-J) + Σ_(r(d') <= r < J) 2^(-r-1) = 2^(-r(d'))`. If `d'` is in `L`, it gets `2^(-J) + Σ_(r(d') < r < J) 2^(-r-1) - 2^(-r(d')-1) = 0`.

Now choose `L` from the top. Let `d_(-1) = k`. For `r = 0, 1, ...` let `d_r` be the largest `d < d_(r-1)` such that the sum of `Δ_(d')` over `d <= d' < d_(r-1)` is larger than `ε² 2^(r/2)`; stop if there is none. Step `r` needs `ε² 2^(r/2) < M`. So there are at most `J` steps. The sum of `Δ_d` over the gap between `d_(r-1)` and `d_r` is at most `ε² 2^(r/2)`, and `r(d) = r` there. So (1.1) is at most `ε² Σ 2^(-r/2) < 4 ε²`. If there are fewer than `J` steps, add any places to `L`; this only makes (1.1) smaller. So for some `R` the mean over all groups `G` of `Σ (e_G - f)²/f` is at most `4 ε²`. By Cauchy and Schwarz `TV(e_G, f) <= (1/2) (Σ (e_G - f)²/f)^(1/2)`, and so the mean of `TV(e_G, f)` is at most `ε`. ∎

## 2. The numbers and the tiles

Let `S` act on `(X,μ)` and `T` on `(Y,ν)`, both ergodic. We may assume that `φ` is nondecreasing: replace `φ(t)` by its supremum over `[0,t]`, which is again `o(log t)`. Let `η(h)` be the supremum of `φ(t)/log t` over `t >= 2^h`; it tends to 0. Let `P_1, P_2, ...` be increasing partitions of `X`, with at most `2^n` atoms in `P_n`, that together generate the measurable sets; let `Q_n` be the same for `Y`. Put

    ε_n = 2^(-n),   M_n = 2^((n+1) h_n) + 1,   J_n = ⌈2 log(M_n/ε_n²)⌉,   K_n = 2^(J_n),   D_(n,d) = 9 h_n² K_n M_n 4^d.

Since `K_n <= 2 M_n² 2^(4n)`, we have `log D_(n,d) <= c_n h_n + 2d` with `c_n = 7n + 13`.

For every `n` we choose a power of two `h_n` and a family of disjoint `S`-intervals of length `h_n` that covers `X` up to measure at most `h_n^(-2)/2`, and the same for `T` and `Y`. They are called *tiles of stage `n`*. Let stage `n` be given. We take `h_(n+1) = q h_n`, where `q >= K_n` is a power of two, `h_(n+1) >= 4 h_n³`, `c_(n+1) η(h_(n+1)) <= 2^(-n-1)`, and `q` is so large that (2.1) below can be reached. (`h_1 >= 2` only has to satisfy `c_1 η(h_1) <= 1/2`.)

**Blocks.** Let `I'` be a tile of stage `n+1` in `X`. The tiles of stage `n` contained in `I'` are blocks of `I'`. The number of remaining points is a multiple of `h_n`. We cut them, in the order of `S`, into sets of `h_n` consecutive remaining points. These sets are also blocks, the *fillers*. So `I'` has `q` blocks with `h_n` points each. We number them `0, ..., q-1` in the order of their first points. The smallest `S`-intervals that contain the fillers of `I'` are disjoint. All fillers together have measure at most `h_n^(-2)/2 + 2 h_n/h_(n+1) <= h_n^(-2)`, since at most two tiles of stage `n` are cut by the ends of `I'`. The same for `Y`.

**Orders.** By induction every tile `I` of stage `n` has a new order, given by a bijection `pos_n: I -> [0,h_n)`. For `n = 1` it is the order of the orbit. The *letter* of `I` is the word of the `P_(n+1)`-names of its points in the new order. A filler has the letter `*`, and its new order is that of the orbit. So there are at most `M_n` letters. Let `p(λ)` be the measure of the union of all tiles of stage `n` with letter `λ`, and `p(*)` the measure of the rest. By the ergodic theorem, if `q` is large, then

**(2.1)** *outside of tiles of stage `n+1` of total measure `ε_n`, the letter frequencies `f` of the `q` blocks satisfy `Σ|f(λ) - p(λ)| <= ε_n/M_n`.*

(The set of all `x` whose `S`-interval of length `h_(n+1)` violates this has small measure `δ`. For a tower with base `F` one of the bases `S^c F`, `0 <= c < h_(n+1)`, meets this set in measure at most `δ/h_(n+1)`.) The same for `Y`, with the same `q`.

Now we order the blocks of a tile of stage `n+1`. If a block gets the place `j`, we put `pos_(n+1)(x) = j h_n + (position of x in the block)`.

- **In `X`: sort.** First all blocks with the first letter, in the order of their numbers, then all blocks with the second letter, and so on, for a fixed list of the letters.
- **In `Y`: mix.** Block number `i` gets the place `g(i)`, with `g` from Lemma 1 for `ε = ε_n`, `M = M_n` and the word of the letters. Inside every group of `K_n` places we order the blocks such that they agree with a fixed word `w` at as many places as possible. Here `w` has length `K_n` and contains `λ` between `K_n p(λ) - 1` and `K_n p(λ) + 1` times.

**(2.2)** *There are functions `W_(n+1)` on `[0,h_(n+1))` such that `P_(n+1)(x) = W_(n+1)(pos_(n+1)(x))` outside of a set of measure `δ_n`, with `Σ δ_n < ∞`; and the same for `Y` and `Q_(n+1)`.*

*Proof.* It is enough that in most tiles the letter at the place `j` is a fixed letter `w'(j)`, up to a small fraction of the places. In `X` let `w'` be the sorted word with the frequencies `p`, up to rounding. In a tile as in (2.1) the borders between the letters move by at most `ε_n q/M_n + 1` places each. So at most `ε_n q + M_n <= 2 ε_n q` places are wrong. In `Y` let `w' = w w w ...`. The fraction of wrong places in the group `a` is `TV(e_a, w)`, where we write `w` also for the frequencies of `w`. The mean is at most `ε_n + TV(f,p) + M_n/K_n <= 3 ε_n`. The tiles that violate (2.1), the fillers and the points outside of the tiles of stage `n+1` have summable measure. ∎

## 3. The orbit equivalence

For almost every `x` and all large `n`, `x` is in a tile of stage `n` that is a block of a tile of stage `n+1`, by Borel and Cantelli. Then `pos_(n+1)(x) = pos_n(x)` mod `h_n`. So there is a `π(x)` in the odometer `Z = lim Z/h_n` with `π(x) = pos_n(x)` mod `h_n` for all large `n`. In the same way we get `π: Y -> Z`.

- *`π` preserves the measure:* `pos_n` is uniformly distributed on the union of the tiles of stage `n`.
- *`π` is injective on a set of full measure:* by (2.2) `π(x)` determines `P_n(x)` for all large `n`, so for all `n`.
- *`π` maps the orbit of `x` onto `π(x) + Z`, for almost every `x`:* For all large `n`, `x` and `Sx` are in the same tile of stage `n`, and this tile is a block of the next one. So `π(Sx) - π(x) = pos_n(Sx) - pos_n(x)` is an integer that does not depend on `n`. Conversely, for all large `n` the position `pos_n(x)` is neither `0` nor `h_n - 1`, since `Σ 2/h_n < ∞`. If `x'` is the point in the tile of `x` with `pos_n(x') = pos_n(x) ± 1`, then `π(x') = π(x) ± 1`.

The same holds for `Y`. So `θ = π_X^(-1) π_Y` is an isomorphism from `Y` to `X` that maps the orbits of `T` onto the orbits of `S`. Let `θ(Ty) = S^(α(y)) θ(y)`. We show that `∫ φ(|α|) dν < ∞`.

## 4. When do neighbours meet?

For almost every `y` there is a least number `n(y) >= 1` such that the following holds for all `m >= n(y)`: `y` and `Ty` are in the same tile of stage `m`, this tile is a block of a tile of stage `m+1`, and `θ(y)` is in a tile of stage `m` that is a block of a tile of stage `m+1`. For such `m` let `J_m` and `I_m` be the tiles of `y` and of `θ(y)`. Then `pos_m(θ(y)) = pos_m(y)`, since both are `π(y)` mod `h_m`. And `θ(Ty)` is the point of `I_m` with the position `pos_m(Ty)`, since this point has the image `π(y) + pos_m(Ty) - pos_m(y) = π(Ty)`, and `π` is injective on an invariant set of full measure. So

**(4.1)** *`α(y)` is the distance in the orbit of `S` between the points of `I_m` with the positions `pos_m(y)` and `pos_m(Ty)`.*

If `n(y) = 1`, then `|α(y)| < h_1`. Let `n(y) = n + 1`, `J' = J_(n+1)` and `I' = I_(n+1)`. Let `y` be in the block `B` and `Ty` in the block `B'` of `J'`. One of the following is true:

- (i) `B ≠ B'` are tiles of stage `n`;
- (ii) `B` or `B'` is a filler;
- (iii) `B = B'` is a tile of stage `n`, and `θ(y)` is in a filler of `I'`.

The sets of these `y` have measure at most `1/h_n`, `2 h_n^(-2)` and `h_n^(-2)`. So

**(4.2)** *`ν(n(y) = n+1) <= 4/h_n`.*

**(4.3)** *For `d >= 0` let `r_d = h_n K_n 2^d`. Then `ν( n(y) = n+1, |pos_(n+1)(y) - pos_(n+1)(Ty)| >= r_d ) <= 2^(-d)/h_n + min(2 h_n^(-2), 3·2^(-d))`.*

*Proof.* In case (iii) the difference is smaller than `h_n`. Let `i` and `i'` be the numbers of `B` and `B'`. If they are in the same dyadic interval of length `2^d`, then the places differ by less than `K_n 2^d`, by Lemma 1(a), and the positions by less than `r_d`. Otherwise there is a multiple `b` of `2^d` between them, `min(i,i') < b <= max(i,i')`. There are fewer than `q 2^(-d)` such `b`. Let `z` be the first point of the block number `b`.

In case (i) `y` is the last point of `B` and `Ty` the first point of `B'`. No block starts between the first points of `B` and `B'`. So `i' = i + 1 = b` and `Ty = z`. This is one `y` for each `b`.

In case (ii) we claim that for each `b` there are at most `2 h_n + 1 <= 3 h_n` such `y`. Let `i < b <= i'`. Then `B` starts before `z`, and `Ty` is not before `z`. So `Ty = z`, or `B` contains points before and after `z`. Let `i' < b <= i`. Then `B'` starts before `z`, and `Ty` comes after `z`. So `B'` contains points before and after `z`. A block that contains points before and after `z`, but not `z`, is not an interval. So it is a filler. There is only one such filler for each `b`, since the smallest intervals that contain the fillers are disjoint. So `Ty = z`, or one of `y, Ty` is in this filler. ∎

## 5. The cost

**(5.1)** *For all `d >= 0`: `ν( n(y) = n+1, |α(y)| > D_(n,d) ) <= 5·2^(-d/2)/h_n`.*

*Proof.* Let `I'` be a tile of stage `n+1` in `X`. For `0 <= j < h_(n+1) - 1` let `s_j` be the distance in the orbit of `S` between the points of `I'` with the positions `j` and `j+1`.

**(5.2)** *`Σ s_j <= 3 M_n h_(n+1)`, for every `I'`.*

Inside of tiles of stage `n` the sum is at most `h_n h_(n+1)`, and inside of fillers at most `h_(n+1)`. Between consecutive blocks with the same letter `λ ≠ *` it is at most `h_(n+1)` plus `h_n` times the number of these blocks; for all such `λ` together at most `M_n h_(n+1)`. For `λ = *` it is at most `h_(n+1)`. The at most `M_n - 1` steps from one letter to the next one give at most `(M_n - 1) h_(n+1)`. Together this is at most `(2 M_n + h_n + 1) h_(n+1)`, and `h_n + 1 <= M_n`.

By (5.2) there are at most `(2 r_d + 1)·3 M_n h_(n+1)/D_(n,d) <= 2^(-d) h_(n+1)/h_n` positions `j` such that the sum of all `s_l` with `|l - j| <= r_d` is larger than `D_(n,d)`. Let `n(y) = n+1`, and let the positions of `y` and `Ty` differ by less than `r_d`. By (4.1), if `|α(y)| > D_(n,d)`, then `pos_(n+1)(y)` is one of these `j`, for the tile `I' = I_(n+1)`. The tile `I'` is the same for all these `y` in one tile `J'`: as soon as `n(y) <= n+1` for one `y` in `J'`, the tile `J'` is a block of a block of a block ... at all later stages, and so is `I'`; hence `θ` maps `J'` onto `I'` and keeps the positions. So there are at most `2^(-d) h_(n+1)/h_n` such `y` in `J'`, whatever tile `I'` is. So this happens on a set of measure at most `2^(-d)/h_n`. Together with (4.3), and with `min(a,b) <= √(ab)`, we get at most `2·2^(-d)/h_n + √6·2^(-d/2)/h_n`. ∎

**The end.** For `t >= 2^(h_n)` we have `φ(t) <= η(h_n) log t`, and `D_(n,d) >= M_n >= 2^(h_n)`. Moreover `c_n h_n >= 40`. By (4.2) and (5.1)

    ∫_(n(y) = n+1) φ(|α|) dν  <=  (4/h_n) φ(D_(n,0)) + Σ_(d >= 0) (5·2^(-d/2)/h_n) φ(D_(n,d+1))
                              <=  η(h_n)/h_n · ( 4 c_n h_n + 5 Σ_(d >= 0) 2^(-d/2) (c_n h_n + 2d + 2) )  <=  25 c_n η(h_n)  <=  25·2^(-n).

So `∫ φ(|α|) dν <= φ(h_1) + 25`. This proves part 1 of the theorem. ∎

**Regular `φ`.** Let `φ` be nondecreasing with `φ(t²) <= C φ(t)` for large `t`, and `lim inf φ(t)/log t = 0`. Then there are arbitrarily large admissible `h_n` with `φ(2^(c_n h_n)) <= 2^(-n) h_n`: if `φ(t) <= δ log t`, take the largest admissible `h_n` with `2^(c_n h_n) <= t`; then `log t < 2 c_n h_n`. Moreover `φ(D_(n,d)) <= φ(2^(c_n h_n (1+2d)))` is at most a fixed power of `2 + d` times `C φ(2^(c_n h_n))`. So the sums above still converge, and part 1 holds for `φ`.

## 6. From the logarithm on it is impossible

**Lemma 2.** *Let `S` be an odometer, and let `T x = S^(α(x)) x` be a measure-preserving transformation such that `α` has finite Shannon entropy. Then `T` has entropy 0.*

*Proof.* Let `𝒜` be the partition into the sets `α = k`. Let `R_N(x)` be the residue of `x` mod `h_N`, so `R_N(Tx) = R_N(x) + α(x)`. Hence `R_N(x), α(x), ..., α(T^(i-1) x)` determine `R_N(T^i x)`. So the joint entropy of `α(x), ..., α(T^(n-1) x)` is at most

    H(R_N) + Σ_(i < n) H( T^(-i)𝒜 | T^(-i)R_N )  =  log h_N + n H(𝒜 | R_N).

So `h(T,𝒜) <= H(𝒜 | R_N)` for every `N`. This tends to 0, since `H(𝒜) < ∞` and the `R_N` generate. So `h(T,𝒜) = 0`. The names of `R_N` are determined by `R_N(x)` and the names of `𝒜`. So `h(T,R_N) <= h(T,𝒜) = 0` for all `N`, and `h(T) = 0`. ∎

If `φ(t) >= c log t` for large `t`, with `c > 0`, then every `α` with `∫ φ(|α|/C) < ∞` for some constant `C > 0` has `∫ log(1+|α|) < ∞`. So it has finite entropy: compare its distribution with `q_k = b/(1+|k|)²`, where `Σ q_k = 1`; then `H(α) <= ∫ log(1/q_α) = 2 ∫ log(1+|α|) + log(1/b)`. Hence for an odometer `S` and a Bernoulli shift `T` there is no such orbit equivalence. This proves part 2. ∎
