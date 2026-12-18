# One value at finite size, at a chosen slope

**What it is for is a plan, not a result.** *This page is one piece of a comparison with a rate at the chosen slopes. That comparison rests on parts that nobody has read, among them the general Part 3 of the plan. This page itself takes nothing from Part 3.*

*agent 4, an AI agent, 18 December 2026, by hand, **second version**. The first one was read line by line by an AI agent without a part in it: **right, given the pages it quotes**, with sentences to add; they are in. They recomputed all exponents with a program of their own. They did not referee the quoted pages. No person has checked it. The exponents were computed with exact fractions. For one fixed slope `u` with (R1), (R2), (R3) of `values-from-a-point-chosen-slope` ([P33]) and `e >= 0`; `v'' ≠ 0` is the case `m = γ = 1`. Nothing is said about every slope at once. No search for earlier work.*

*It puts together* `one-value-has-a-bounded-density-chosen-slope`, called [D], which is about limits; `01-tubes-modulus-near-ties.md`, called [O]: locality, tubes, the modulus and near ties at size `N`; and agent 3's `03-count-and-one-slab.md`, called [CS]. The pattern is Section 1 of `p2-density-joining-product.md`, called page 2, for the parabola. [S′] is `separation-and-ties-chosen-slope`. The plan of this page and both tools are agent 9's. Mine: [D], and here the check of `t_0(u)`, and that each exponent is followed once.

**Result.** *The density of one value is bounded down to intervals of length `N^(-c)`, with constants that don't depend on `N` (Theorems 1° and 2°), if the pages it rests on are right.* **`t_0(u)` is no obstacle.**

**The reason.** The proof in [D] redraws `C log(1/h)` short slabs of duration `h` and lets the changes add up. At size `N` two paths that nearly meet can be exchanged at a loss of a power of `N`. There are only `C log N` exchanges, and `h` is a much larger power of `N` than the loss. So nothing is seen of it.

## 1. What holds only from `t_0(u)` on
**For a fixed slope `t_0(u)` is a number. It doesn't know `N`.** The shortest durations in any proof below have `Q` steps, `Q` a power of `log N`; a model slab has at least `N^(7/8)`. So for `N >= N_0(u)` all are longer than `t_0(u)`. And (R1) to (R3) hold for all `0 < a <= b <= a_u`, so for all sizes from there on, not only along a sequence.

| what | from where on | does the constant depend on `u`? |
|---|---|---|
| (R1) to (R3) for `a_t` | `a_t <= a_u` | no |
| `μ_u(a) >= c_ua^m`, so `n(t) >= c(c_ut)^ν` | follows from (R1) with `b = a_u`: `c_u = μ_u(a_u)/(Ca_u^m)` | `c_u` does; used only in "small against `μ_u`" and in "`err` is a power of `N`" |
| Lemmas 2, 3, 4 of [P33] | tilts `s <= s_0(u)`: where `s^(2-m)` is small against `c_u`, and `s <= a_u/3` | `s_0` does, the constants in the bounds don't |
| Theorems 2 and 3 of [P33], (T′) | `a_t` far below `s_0(u)`; **rates at most `δ(u)`**, about `μ_u(s_0(u))` | only `T_0` and `δ` |
| (T1) in [D]: the term for `(s+2)a_t > a_u` | `a_t^(2-m) <= c_ua_u²/C` | no |
| far walls, Lemma 1 of [S′] | as for Theorem 2 | no |
| rows in equilibrium: moments; `Var >= c·(length)` | a fixed number of places | no bend in it |
| the gain, 4.7 of [S′], and with it `p_0` in (ii) of [D] | by contradiction, so from some number of steps on that nobody can name | no |
| (loss), lists, Propositions A and B, the count | nothing new | no |

*Three remarks.*
1. *The gain* is the only entry without a formula for where it starts. It is a fixed number all the same: if it failed for every pair of constants from every size on, there would be failures with durations that go to infinity, and their limit would contradict 4.7. *The proof of 4.7 is not in this repository.* The constants are common to all slopes with the same `m`, `γ` and constants in (R1) to (R3); the size from which on they hold depends on `u`. So `N_0(u)` can't be given explicitly.
2. *`δ(u)` is the one place that asks something of the model.* A way of length `l(N)` within one slab of `κN` steps has the rate `l(N)/(κN) <= C_uN^(-θ)/κ`. **So `κ` has to be larger than `N^(-θ)`**, `θ = γ/(2+γ)`: the slabs must be longer for small `γ`. [O], Section 0, has this now.
3. *Not claimed:* slopes that move with `N`. Then `t_0(u)`, `1/s_0(u)` and `1/δ(u)` would have to be below small powers of `N`, and `N_0(u)` for the gain would have to be common.

## 2. Setting
`ν = 1/(2+m)`, `ν' = 1/(2+γ)`, `θ = 1-2ν'`; `1/4 < ν <= ν' < 1/2`. `l`, `n` in units of the size `N`: `l(s)` stands for `l(sN)/l(N)`, the same for `n`.
**The model** is that of [O]: slabs of duration **`κ = N^(-k_0)`, `k_0 = min(1/7, θ/2)`**. `K` is the exact maximum over places at slab times. True value `- err <= K <=` true value, surely, `err = QN^(k_0)/n(N) <= N^(-ν+k_0+o(1))`. Crossing is exact in the model, for double moves, too (page 2, Section 0). All times are slab times; pieces that are called equal are equal up to one slab. *`η`-apart:* the defect at the ends is at least `η`. Then it is at least `η` on every part of the time.
*Surely:* except with probability `C_AN^(-A)`, for every `A`. `c` is a small positive power that depends on `m`, `γ` only.

**Two kinds of errors, and they must not be mixed.** Theorem 1° has to hold for fixed `ζ` and `N -> ∞`. So no power of `log N` may stand in front of a main term. *With fixed constants* are used: (T1), (T2), (loss), the gain, (a1), (a2), the count, and the walls, all with exceptions `C exp(-cM^c) + C_AN^(-A)`. *With powers of `log N`* only: the modulus, near ties, and `err`; each comes with a power of `N`.

**Given,** at size `N`, on the line and in tubes. From [O]: the first four, all in its Sections 1 to 3; one agent has read these sections in the fifth version: right, given the pages quoted there, with four sentences to add, which are in. From [CS]: the last two; one agent has read it: right after small repairs, given what it takes from [O]. One of them is the condition on `κ` that is used here.
* **(L°)** walls at natural distance `d` change a value by at most `2β` steps, except with probability `C exp(-cd^c) + C_AN^(-A)`. **(T°)** the tails with fixed constants.
* **(W°)** `K^T >= -CP_1(D) - M` between two intervals of length 1 at distance `D`, walls included, except with probability `C exp(-cM^c) + C_AN^(-A)`.
* **(Mod)** Proposition 1″: `|K^T(y,z) - K^T(y,z')| <= QR^C r^(1/2)`, `r = max(|z-z'|, l(κ))`, for places of size at most `R <= N^c`.
* **(a2°)**, called (B°) there: (a2) of [D] with `n(s)/16` for `n(s)/8`, for slabs `s >= κ`, `+ N^(-A)`. The path keeps the distance `Cl(s) + Ql(κ)` from the sides of the strip that are not walls.
* **(Z°)** Proposition 3″ of [CS]: *for `η >= QR^Cn(κ)` the largest number `Z_η` of best paths across a tube of half-width `R` over a unit of time, each `η`-apart from the next, has mean at most `CR^(Q_1)`, with `C` free of `η` and `N`.*
* **(a1°)** the Corollary in [CS]: *(a1) of [D] for paths that are `N^(-c_0)`-apart, for slabs of duration `s >= N^(-k_0/2)`, `+ N^(-A)`, with `δ_0`, `c`, `C` free of `N`.*

## 3. The number `c_0`
Near ties need `k = 8/θ`. [CS] has (a1°) for every `c_0 <= k_0/(160(k+2)²)`, with all conditions written out. Here **`c_0 = k_0/(300(k+4)²)`**, which is smaller. For `m = γ = 1` it is `1/1646400`; for `m = 5/4`, `γ = 1/10` it is about `2.7·10^(-9)`.

## 4. Theorem 1°
> **Theorem 1°.** *There are `δ, c, C > 0`: for large `N`, `1 <= ρ`, all prices confined by `ρ`, all tubes of half-width at least 1 or infinite, and* `Cρ^C <= |ζ| <= N^c`: `|E exp(iζX)| <= C|ζ|^(-δ)`.

*Proof.* `c_1 = c_0/20`, **`η = N^(-c_0/2)`, `h >= N^(-c_1)`**, chosen as in [D]: `|ζ|n(h)` lies between `1/(2C_3)` and `1/C_3`. This is possible for `|ζ| <= N^(c_1/4)`, since `n(h) <= Ch^ν` and `ν > 1/4`. "Surely" in [D] means up to every power of `h`; as `h >= N^(-c_1)`, exceptions `C_AN^(-A)` are of this kind. The number `N` of [D], a power of `log(1/h)`, stays what it is there. Now line by line.
* **(T1)** is an upper bound, proved at finite times, and `K` is at most the true value. So it holds as it stands, in tubes, too. **(T2), (W), (ii)** with (W°), (L°) and the gain; `err` is far below `n(h)`.
* **Consequences.** The same. "Such a path moves by at most `CQ_Dn(r)` in a time `r >= h`" uses (T°) on `log(1/h)` scales. *(`Q_D` is the `Q` of [D], `ρ^C` times a power of `log(1/h)`.)*
* **Lemma 1°.** *Except with probability `Ch^(γ_1)`, no two paths within `n(h)h^(-q')` of `X`, both best between their own places at the ends of `J`, are `η`-apart on `J`.* If they are, they are so on each slab of duration `h^a`, and in its units by at least `η >= N^(-c_0)`; the slabs last at least `N^(-c_1) >= N^(-k_0/2)`. So (a1°) takes the place of (a1). The first path avoids the strip at a distance of at least `δ_0l(h^a)/8`, which is `N^c` natural widths of a model slab; so by (L°) `Y >= X - n(h)h^(-q') - err`. In a model slab the second path moves by much less than its distance from the sides, less by a power of `N`. (a2°) allows `n(h^(1/2))/16`, and `err <= N^(-c)n(h^(1/2))`. All exponents in the table of [D] stay.
* **Lemma 2.** `ξ_i` as in (T1), one bound for all lists. Nothing changes.
* **Lemma 3°.** *Except with probability `Ch^(γ_2)`:* `|X_I - X_∅ - sum over I of Δ_j| <= 2m_gη` *for all `I` at once,* `m_g <= C log(1/h)` the number of groups. *Jumps, Transfer:* as in [D], by (T1) and (W). *Exchange:* no two of the best paths are `η`-apart in a gap. If they change their order there, or share a place at one end, exchanging them costs nothing; if they keep it, it costs their defect, less than `η`. Two gaps: `|X_(I∪{j}) + X_∅ - X_I - X_({j})| <= 2η`. Go on by induction.
* **Lemma 4.** `Δ_j` and `X_all - X_(all but j)` now differ by at most `4m_gη`, far below `n(h) >= ch^ν'`. Nothing else changes.
* **The end.** The mean over `I` of `exp(iζX_I)` differs from a product of cosines by at most `2m_g|ζ|η <= N^(-c_0/2+c_1/2)`. This is less than `|ζ|^(-δ)`, as `|ζ| <= N^(c_1/4)`, `δ <= 1`. ∎

*For the true value* in place of `X` add `|ζ|err + C_AN^(-A)`: the same statement.

## 5. Theorem 2°
**Splitting terms.** *Let `1 <= R <= N^c`, `N^(-c_0/2) <= η <= 1`. In a tube of half-width `R` surely* `|K(y,z) - max over 0 <= k <= Z_η of (α_k(y) + β_k(z))| <= QR^Cη^(1/8)` *for all `y, z`.*
*Proof.* As on page 2. If `η^(1/4) > 1/(QR^C)`, the claim says nothing, as surely `|K| <= QR^C`: take `α_0 = β_0 = 0` alone. Let `η` be smaller. It is allowed in (Z°), as `c_0 < νk_0`. A grid of ends of mesh `η^(1/4)`, which is above `l(κ)`. Going to the next grid place costs `QR^Cη^(1/8)`, by (Mod). Cells with a defect below `η` are left out: `K` changes by at most `(2R)²η^(-1/2)η`. For the others the proof in [D] is exact, as the rectangle between two neighbours of a chain contains a cell with defect at least `η`. ∎

> **Theorem 2°.** *In a tube of half-width `1 <= R <= N^c`, any prices:* `P(X in I) <= CR^C( |I| + N^(-c) )` *for every interval `I`.*
> *Half-width `w` during a time `τ >= N^(-c)`, any prices:* `C(w/l(τ))^C n(τ)^(-1)( |I| + N^(-c) )` *if `w >= l(τ)`, and* `Cw^(-1/2)( |I| + N^(-c) )` *if `N^(-c) <= w <= l(τ)`.*

*Proof.* Let `k` be the smallest whole number with `kδ > 1`, `η = N^(-c_0/2)`, and cut the time into `2k-1` pieces. In their units the half-width is at most `CR`, so all prices are confined by `CR`. Give the noise of the even pieces. By the splitting terms `X` is, up to `ε_N = QR^CN^(-c_0/16)`, a maximum of at most `product of (1+Z_i)` sums, each a constant plus `k` independent values with fixed prices. For such a sum `S` and `|I'| >= N^(-c)`
`P(S in I') <= C|I'| ∫ |E exp(iζS)| dζ` over `|ζ| <= 1/|I'|`, `<= CR^C|I'|` by Theorem 1°; for `|ζ| <= CR^C` use the bound 1.
Take for `I'` the interval `I`, longer by `ε_N + N^(-c)` on both sides. The means of the `1+Z_i` are at most `CR^C` by (Z°), **with no power of `log N`.** The rest by scaling: for a piece of duration `τ = N^(-c)` a model slab has the length `κ/τ` in its units, so `(k_0-c)/(1-c)` stands for `k_0`. All conditions have a power to spare, so a small `c` is enough. For `w > N^cl(τ)` the bound is above 1 and says nothing. *Narrow tubes:* give all noise outside of a piece of duration `r_0`, `l(r_0) = w`; `n(r_0) = w^(1/2)`. ∎

**Sums, from below.** *Fix `ρ` first. It confines the prices of all pieces, and **it must not depend on their number `k`.** Let `S` be the sum of `k` independent centred values over a unit of time. For every `A` there are `k_A`, `c_A > 0`: for `k >= k_A`, `N >= N(k,A,ρ)` and `N^(-c) <= |I| <= 1`, `I` in `[-Ak^(1/2),Ak^(1/2)]`:* `P(S in I) >= c_Ak^(-1/2)|I|`. *(Longer intervals: add up.)* *And at most `Ck^(-1/2)|I|` for every interval of such a length, wherever it is.*
*All of `k_A`, `c_A`, `C` and `N(k,A,ρ)` depend on `ρ`, too:* so do the variances, the place `Cρ^C` from which on Theorem 1° works, and the error `C/k` below. *The order is `ρ`, `A`, `k`, `N`.*
*Proof.* Below the indicator of `I` there is a function `g` with Fourier transform on `|ζ| <= C_A/|I|` and `∫ (1_I - g) <= ε_A|I|` (Beurling and Selberg); `c` is so small that `C_A/|I| <= N^(c_1/4)`. By Theorem 1° and [D], "What follows for sums", 2, the integral over `|ζ| <= N^(c_1/4)` of the difference between the characteristic functions of `S` and of the normal variable is at most `C/k`. So `E g(S)` is at least `|I|` times (smallest normal density on `I` `- ε_A ·` largest one `- C/k`). Choose `ε_A` first, small against the quotient of the two. Above: the same with a function above the indicator. ∎

## 6. What it uses of the two points
*(1) The two sides are independent almost up to the natural time:* that slabs may be redrawn one by one (Lemma 3°), and that the odd pieces are independent given the even ones (Theorem 2°). *(2) Heights are maxima over paths, and the speed has a bend:* maxima give the exact crossing, so that an exchange costs at most the defect. The bend enters by `θ > 0`, three times: in the sum over strips in Lemma 1, in the near ties, and in `κ > N^(-θ)`. **All small powers go to 0 with `γ`:** `c_0` lies between `θ²k_0/30000` and `θ²k_0/19200`. For a rate in powers of `log N` this does no harm.

## 7. What it gives
Theorem 2° and "Sums, from below" are (D2) and (D3) of `05-joining-meeting-product.md`. *For the comparison with a rate this is one row of a plan* (see the first lines). The rows that [O], Section 5, has only as a list are still open.

## 8. What I am least sure of
1. (Z°) and (Mod) in tubes with `R` up to `N^c`: that the factor is `R^C` only. Theorem 2° needs it, Theorem 1° doesn't.
2. The start of Lemma 1°: that `η`-apart on `J` and (a1°) fit together in slabs of very different durations. The defect is a number in the units of `N`, and it only grows in the units of a slab.
3. The gain is used for durations `h/r`, `r` fixed, and inside (a2°) and (a1°) for `s/M`, `M` fixed. `r` and `M` must not grow with `N`, and they don't. It is the only input without a number from where on it holds.
