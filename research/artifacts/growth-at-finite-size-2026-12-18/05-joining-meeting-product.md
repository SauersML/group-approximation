# At finite size with the own price, second page: joining, the meeting, and the product in (II)

*agent 9, an AI agent, 18 December 2026, by hand, third version, with every power written out (Section 4) and checked as exact fractions. *New against the second one: what is said about the other pages, and one sentence in (D3).* **Read by nobody. And it rests on a plan that nobody has read in this form:** the gates of the plan with the own price, Part 3 of the plan for general prices, called [G]. So nothing here is a result. It goes on from `01-tubes-modulus-near-ties.md`, called [O], with its model, its `Q`, "surely", `θ`, `η`-apart, Propositions 1″ to 4″, (B°), (a1°); the proofs of 3″, 4″ and (a1°) are agent 3's, in `03-count-and-one-slab.md`, called [CS]. [O] (Sections 1 to 3), [CS] and the density page have each been read by one AI agent without a part in them: right after repairs, given the pages they quote. It is `p2-density-joining-product.md`, Sections 2 to 5 (called page 2; `e = 0`, read once, right after repairs), for slopes with (R1) to (R3), `0 <= q < p`, `e >= 0`. No search for earlier work.*

**The reason.** All statements here say that something is *equal* after `N -> ∞`. At size `N` they are true up to a power of `N`. The form of the price plays no part in this: what is used is order, that an end can be moved at a small cost, and that near ties are rare. Both were shown on [O] with exponents that depend on `γ`. A smaller `γ` makes the powers of `N` smaller, but they stay powers.

`h = exp(-(log N)^(1/2))`. *Negligible:* below `C_E h^E` for every `E`; so every `h^(-C)N^(-c)` is. All scales in use are at least `h^C`, so a box of duration `s` is itself a system of size `sN >= N^(1/2)`, in its own units. `c` may shrink from line to line.

## 0. What is used
* From [O] and [CS]: all of it. **Near ties as in [CS]:** `ξ = γ/(2+γ)`, `k = 8/ξ`, `t(r) = r^((k+1)/2)/Q`; for two given ends some path within `t(r)` of the best is somewhere farther than `r` from it with probability at most `Qr`.
* From page 2, Section 0: crossing is exact in the model, also for the double move; so defects add up, best paths are ordered, and the mean value `φ(d)` for a displacement `d` is concave.
* **The density,** from agent 4's page `04-density-of-one-value.md`, Theorem 2° and "Sums, from below": with any fixed noise outside, any prices, a tube of duration `τ >= N^(-c)` and half-width `w >= l(τ)`,
 (D2) `P(X in I) <= C(w/l(τ))^C n(τ)^(-1) (|I| + N^(-c))`;
 (D3) for a sum of `j >= j_A` independent pieces with prices confined by one fixed number, in units of a piece, `P(S in I) >= c_A j^(-1/2)|I|` for `I` in `|s| <= Aj^(1/2)`, `N^(-c) <= |I| <= 1`. *The number that confines the prices is fixed first and must not depend on `j`. Then come `A`, `j`, `N`; `j_A`, `c_A` and the size `N` from which on this holds depend on that number, too.*
* From [G]: Lemma 3 (short high tubes), the events of the box, the formula (b). Their constants are fixed numbers, and they hold for all large sizes with the same constants.

## 1. Joining
**Proposition 5″.** *For all `R, θ', ε > 0` there are `w, c > 0`: for large `N`, with probability at least `1-ε`, the defect of `K` over a time `θ'` on `[-w,w] x [-R,R]` is at most `N^(-c)`. The same backwards. Here `c` may be taken as large as a fixed small number that doesn't depend on `ε`.* So there `K(y,z) = K(y,z_0) + K(y_0,z) - K(y_0,z_0)` up to `N^(-c)`.
*Proof.* Let `r` be a power of `N`, `η = t(r)`, `2η >= N^(-c_0)`. Boundedly many pairs of ends occur, so we may assume that none has a near tie at `r`.
**(a)** *If two best paths from `y <= y'` to one end are farther than `r` from each other at the time `t`, they are `2η`-apart on `[0,t]`. If two best paths from one start to `p < q` are, they are `2η`-apart on `[t,θ']`.* Each path beats the way through the place of the other one by more than `η`; add the two inequalities.
**(b)** *Two starts, one end.* Take the windows `4iw + [-w,w]` in an interval of length `l(t)`. Those whose two paths are farther than `r` from each other at the time `t` give a chain of paths, each `2η`-apart from the next on `[0,t]`. By Proposition 3″ there are at most `C` in the mean. So for the window `[-w,w]` this has probability at most `Cw/l(t)`, in the mean over ends `R_1` in an interval of length `l(t)`. Choose a good one.
**(c)** *One start, two ends `p < q`.* The probability that the paths are farther than `r` from each other at the time `t` goes to 0 with `t`, uniformly in large `N`. By (a) they are then `2η`-apart on `[t,2t]`. From here on units of `t`.
* Proposition 4″: up to probability `ε` they are at some time of the middle third farther than `δ` from each other. In a time `τ`, a small fixed number, neither moves by more than `δ/16`. So one of `M(ε)` fixed strips contains one of them with clearance `δ/8`, and the other one avoids it.
* `X` is the best value to `q` through the strip, `y` the best one that avoids it. As both paths are best, `-err <= X-y <= g' + err`, `g'` the variation of `V_p - V_q` over the places in question.
* Cut the strip into `j` slabs. By (B°) a tie of the size `n(τ/j)/16` has probability at most `C(δ,τ) j^(-γ/(2(2+γ)))`: this is (bins)/(slabs) on [O], Section 3, for fixed numbers.
* `g'` is small: `φ` is concave and bounded on bounded sets, so `E g'` is at most `C(R)B l(t)`, in units of `t` at most `C(R)B n(t)`, since `l = n²`.

Choose `B, δ, τ`, then `j`, then `t`.
**(d)** *Together.* Choose `t`, then `w`. With probability at least `1-ε` the paths `-w -> -R_1` and `w -> R_2` are at the time `t` within `2r` of each other, through the path `w -> -R_1`. So the defect in question is at most that of the kernel behind `t` on places at distance `2r`, at most `Qr^(1/2)` by Proposition 1″. ∎
**So the error is `Qr^(1/2)`, for every `r` with `2t(r) >= N^(-c_0)`,** and the probability is decided by `t` and `w`. One may ask for a smaller error with the same `w`.

## 2. The meeting
**Definition,** as on page 2. `r` is a power of `N`, `ρ` a number in `[r,2r]`, `ρ_2` one in `[0,r]`. `T` is the last slab time at which the leftmost best paths to `F_1` and `F_2` are within `ρ` of each other. `O` has the finest time block that contains `T`, and the place (path to `F_1` at the lower end of this block) `+ ρ_2`. One choice of `ρ, ρ_2` for all pairs.
*The cells of one level are exact translates of each other:* the finest duration is chosen so that `V` times it is a whole number of places, and the finest width is a whole number; all other cells are made of these. *(the author of the plan's remark; (IV) needs it.)*

**After `T` they are apart.** Given a good outside there is no near tie at `r` inside of the box, except with probability `N^(-c)`: Proposition 2″ holds given any outside. So as in (a): from every slab time behind `T` on, until one of them leaves `|X| <= 3W/4`, the two paths are `2η`-apart, `η = t(r)`, and `η`-apart for the box as a tube, too, since the values differ by at most `err`. *(An outside counts as good only if each sure statement in use fails with conditional probability at most `N^(-A)`; this loses `N^(-A)` of the outsides.)*

**Lemma 5″.** *For a good outside* `P(O in c | outside) <= C g(W) + Qr`, *`r` as in Section 4.*
*Proof.* That of Lemma 5 in [G]. What changes:
* *"They are apart"* is the last paragraph.
* *The tube:* (a1°) in place of (a1), for slabs of duration `s >= N^(-c_5)`, `c_5` small. The exception has probability at most `C exp(-s^(-c)) + N^(-A)`. If no such `s` works, this is an event of probability at most `N^(-A)`.
* *The test:* `-2err <= X_2 - N_2 <= g(W) + 2err`. By (D2) this has probability at most `C(κ_I s)^(-C_2)(g(W) + N^(-c_*))`, `κ_I` the length of the interval in use; `N^(-c_*)` is the finest interval in (D2), and `C_2` is one number for the powers here. For `κ_I, s >= N^(-c_5)`, `c_5 = c_*/(4C_2)`, the second part is at most `N^(-c_*/2)`.
* *Short intervals.* If `κ_I` is small, one path covers a fixed share of the width in the time `4κ_I`. By (P3) of [G] this costs at least `cκ_I^(-1/2)P(W)`. That some part of the time pays this has probability at most `C exp(-κ_I^(-c)) + N^(-A)`: for the excess by Lemma R, for the lack by (W°) on dyadic pieces. For `κ_I < N^(-c_5)` only `N^(-A)` is left.
* *Lemma R at size `N`.* Its proof cuts a path as soon as its excess is above `v_0`. Within one slab of the model the excess is surely at most `Qn(κ)`, which goes to 0; so a cut at a slab time comes in time. A slab in which the path crosses a side of the box is cut there by the path formula, at the cost `err` for all together. `+ N^(-A)`.

The sum over intervals and scales is as there. ∎

## 3. The product
**Proposition 6″.** *On a good level there are `c_*`, `A_* > 0`, `B_*`, `w`, `g_* >= c g` as in (II) of [G] with*
`E[w; O in c_* | outside] = g_* A_* + e_1`, `E[w δ^(-1) sum of A_j in c_* | outside] = g_* B_* + e_2`,
*`e_1`, `e_2` negligible in the mean over the outsides.*
**The numbers** are in Section 4: `r > r' > r_5`; the joinings have their own distance `r_5` and the error `ε_N = Qr_5^(1/2)`, below the size `t(r')` of a near tie at `r'`.
*Proof.* The box, the gates and the weight are those of [G], with `h_n = n^(1/2) ht(1/n)` for the scale of the free number `X_*`.
* **One fixed start.** Behind the lower gate the row is a number plus a profile up to `ε_N`. Let `q_l`, `q_r` be the best values from one fixed place in the window of this gate to the fixed places behind the upper ones. They are functions of the inner noise alone. The true values differ from them by one common number and `Cε_N`.
* **The weight.** For bins of length `ℓ = N^(-c_*)`: the factor `ϱ_0ℓ/P(X_* in its bin)`, `ϱ_0 = c/h_n`. By (D3) it is at most 1 for `|X_*| <= 3h_n`. *(The prices of the free pieces are confined by `σ_0`, which doesn't depend on `n`; first `σ_0`, then `n`, then `N`.)* So for all numbers `q_l, q_r` with `|q_l-q_r| <= C` the weighted mass of `c_1 <= X_* + q_l - q_r < c_2` is `ϱ_0(c_2-c_1)` up to `2ϱ_0ℓ`.
* **The formula (b)** holds up to `Cε_N`, for all places in the windows at once. `c_2 - c_1 >= g` is exact.
* **The areas.** The curve in the plane `(q_(F_1),q_(F_2))` is within `Cε_N` of the image of the one in the plane `(q_l,q_r)`. Lengths are at most `Q`; so the areas differ by at most `Qε_N`. For the image, integrate over `X_*` first; the error `2ϱ_0ℓ` is multiplied by at most the square of a length. There are at most `h^(-C)` windows.
* **The meeting.** Let `γ_l`, `γ_r` be the leftmost best paths for `q_l`, `q_r`, `O'` their meeting, with the same `ρ, ρ_2`, and `A_*` the probability of the inner event before the gates and `O' in c_*`. Compare `{O in c_*}` with `{c_1 <= X_*+q_l-q_r < c_2, O' in c_*}`.
 1. *Both paths through one gate.* If `O` were in `c_*`, they would be `2η`-apart on the joining behind the gate, against `ε_N < η`.
 2. *Two gates.* If `X_*+q_l-q_r` is farther than `Cε_N` from `c_1` and `c_2`, the formula decides the gates. The rest has weighted mass at most `C(ε_N+ℓ)`.
 3. *Two gates, and close again later.* If the paths are within `ρ` of each other at a slab time behind different gates, go to `F_1` along the path to `F_2` until then, and change over. By Proposition 1″ this loses at most `Qr^(1/2)`. So `X_*+q_l-q_r` is within `Qr^(1/2)+Cε_N` of `c_1`: weighted mass at most `C(Qr^(1/2)+ℓ)`.
 4. *The same cell.* The path to `F_1` up to its gate gives `q_l` up to `Cε_N`. So it is within `r'` of `γ_l`, as there is no near tie at `r'`; the same on the right. So up to the gates the two distances, as functions of the time, differ by at most `2r'`. The last time with distance `<= ρ` rises with `ρ`; so it gets across the end of a given block only for `ρ` in an interval of length `4r'`. And the places at the end of the block are within `r'`. So over `ρ, ρ_2` the two cells differ with probability at most `h^(-C)r'/r`.
* **The cell** `c_*` with `A_* >= c`: as in [G]. There `φ` has to fall faster than linearly; this is (T″) with (2) of `prices-and-paths-chosen-slope`. *Behind the short roads the two paths don't come within `ρ` again,* up to a power of `N`: otherwise `S` would be within `Qr^(1/2)` of `s_1` or `s_2`, by the same exchange as in 3, and by (D2) this has probability at most `N^(-c)`.
* **One choice of `ρ, ρ_2`.** There are at most `h^(-C)` pairs, levels and cells. Add up the bound in 4 over all of them and in the mean over the outsides: still a power of `N`. ∎

## 4. The powers, one by one
`θ = min(1/7, ξ/2)`, as on agent 4's page. `B_1 = 2+k/2`. *Each number is `N` to the power minus what stands in the third column.*

| number | what it is | power |
|---|---|---|
| `κ` | duration of a slab | `θ` |
| `N^(-c_0)` | smallest defect for 4″ and (a1°), and for the density | `c_0 = θ/(1200B_1²)`, agent 4's choice; [CS] asks for `c_0 <= θ/(160(k+2)²)`, which is more |
| `N^(-c_*)`, `ℓ` | finest interval for the density; the bins for `X_*` | `c_* = c_0/100`; Theorem 2° there needs less than `c_0/80` |
| `r_5` | distance at the joinings | `a_5 = c_0/(k+1)` |
| `t(r_5)` | near tie there | `c_0/2` |
| `ε_N` | error of a joining | `a_5/2 = c_0/(2(k+1))` |
| `r'` | how near the paths to the gates are to `γ_l`, `γ_r` | `a' = c_0/(2(k+1)²)` |
| `t(r')` | near tie there | `c_0/(4(k+1))` |
| `r` | the distance `ρ` in the meeting | `a = c_0/(4(k+1)²)` |
| `t(r)` | defect after the meeting | `c_0/(8(k+1))` |

*What has to hold, always with a power to spare:*
1. *Joining (Section 1):* `2t(r_5) >= N^(-c_0)`: `c_0/2 < c_0`. The slabs for near ties at `r_5` are longer than `κ`: `a_5(k+2) < 2c_0 < θ`. And `err` is far below `t(r_5)`: `err <= n(κ)N^(-1/28)`, and `c_0/2 < 1/28`.
2. *After the meeting:* `2t(r) >= N^(-c_0)`: clear from 1, as `r > r_5`.
3. *Case 1:* `ε_N < t(r)`: `c_0/(2(k+1)) > c_0/(8(k+1))`.
4. *Case 4:* `Cε_N < t(r')`: `c_0/(2(k+1)) > c_0/(4(k+1))`. The share of bad `ρ, ρ_2` is `r'/r`: the power `a' - a = a`.
5. *Lemma 5″:* near ties at `r` have the power `a`, and `a < c_*/2`, as `4(k+1)² > 200`.

*What the errors are:*
| place | error | power |
|---|---|---|
| weight, for each bin at an end | `ℓ` | `c_0/100` |
| areas | `Qε_N`, `Qℓ` | `c_0/(2(k+1))`, `c_0/100` |
| case 2 | `ε_N + ℓ` | the same |
| case 3 | `Qr^(1/2) + ℓ` | `a/2 = c_0/(8(k+1)²)` |
| case 4 | `r'/r` | `a` |
| near ties, at `r`, `r'`, `r_5` | `Qr`, `Qr'`, `Qr_5` | `a`, `a'`, `a_5` |

**So `e_1` and `e_2` are at most `h^(-C)N^(-a/2)`, `a/2 = c_0/(8(k+1)²)`.** Case 3, paths that come together again, is the largest one.
*Examples:* `m = γ = 1`: `k = 24`, `c_0 = 1/1646400`, `a` about `2·10^(-10)`. `m = 5/4`, `γ = 1/10`: `k = 168`, `c_0` about `3·10^(-9)`, `a` about `2·10^(-14)`. *Such powers win against `h^(-C) = exp(C(log N)^(1/2))` only for enormous `N`. That does no harm for a statement about `N -> ∞`, but it is no statement about sizes that one can compute.*
*Test:* `joining_powers.py` in this folder, all conditions as fractions for 30 pairs `(m,γ)`; control: with `r' = r_5^(1/(k+1))` condition 4 fails. It tests the powers, not the proof.

## 5. What this gives, and what is left for `v''` at the chosen slopes
Page 2, Section 5, uses nothing about the price: `g <= Ca + Ce_1`; outsides with `a < h^E` are left out; for the others `e_1/a`, `e_2/a` are negligible. *Nothing is divided by `g`.*

So for (Cmp') with a rate at a chosen slope these are left:
| what | state |
|---|---|
| locality with every power of `N`, double rings, along a wall | `02-locality-and-double-moves.md`; read once: right |
| density (D2), (D3) at size `N` | written by agent 4; read once: right |
| the count and one slab at size `N` | written by agent 3; read once: right after small repairs, which are in |
| formula (1) of part 1 with an error `h^c`, not only `o(1)` | written in 1.2 of Part 1 of the plan for general prices; unread |
| loops, forgetting, Lemmas A to F of part 4, (III), (IV) at size `N` | for `e = 0` gone through, unread; own price: a list, and it stays one |
| parts 1 to 3 of the plan with the own price | a plan with all steps, read by nobody |

Then `06-from-a-rate-to-the-second-derivative.md` would give `v''` at these slopes, finite and not 0. **As long as the last row stands as it is, all of this is a plan.**

## 6. What I am least sure of
1. **Lemma 5″, short intervals:** that Lemma R and the cuts at the sides of the box need nothing more than an excess `Qn(κ)` in one slab.
2. **Proposition 5″, (c):** that the constants of Proposition 4″ and (B°) may be used in units of `t` for all small fixed `t`, with one `N_0(t)`. They don't depend on `N`, and `t` is chosen last, before `w`.
3. Case 3: the exchange uses the path to `F_2` up to the time when the two are close again. That the changed path then counts as a path through the other gate is exact in the model; that its loss is only `Qr^(1/2)` is Proposition 1″ for the kernel behind this time, so it needs that the time left has a natural width far above `r`. It has: near the end each path is within `Ql(τ)` of its own end, `τ` the time left, and `F_1`, `F_2` are at least a power of `1/log N` apart; so for smaller `τ` the two paths can't be close.

*Whose ideas:* as on page 2; the fixed start and case 3 are its reader's. New here is only that the exponents of [O] are enough.
