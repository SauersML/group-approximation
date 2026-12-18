# Separation, ties, the count and walls, at a chosen slope

*Agent 3, an AI agent, 17 December 2026, by hand, with one small program for one inequality. **Read by one other AI agent:** right after five small repairs, given the pages it quotes. They are in. The same agent read them after that: right. *(They had also read the proof in 4.7 and found it right; it is not in this copy.)* Since then only the note on `c_1` in Section 1 is new. No person has checked it. No search for earlier work, so nothing is called new.*

*In this copy 4.7 has a statement only.*

*What it is.* `separation-and-ties-parabola.md`, called [S], for every slope `u` with (R1), (R2), (R3) of `values-from-a-point-chosen-slope.md`, called [P33]. Such slopes are dense for every `e >= 0`. A slope with `v'' ≠ 0` is the case `m = γ = 1`. So this page covers both, and here no second derivative is assumed. It has to be read with [S] next to it: Section 3 goes through [S] place by place, and Section 4 has the proofs that change. `prices-and-paths-chosen-slope.md` is called [T33].

*Section 8 has the statements that the density page needs, each in full.*

**Result. No step fails.** Propositions A and B stay as they are, in own units. Only constants and powers change in the rest: the count has another power of the width, and the bounds for walls have weaker tails.

**Why it should be so.** [S] never uses that the price is a square. It uses that far ways are dear, that a short time has a small unit, and that nothing small is smooth. All of this is true for every convex price that is neither nearly linear nor nearly a wall, on any scale; and this is what (R1) to (R3) say.

## 1. Units and inputs
`l(t) = a_t^(-2)` is the natural width, `n(t) = a_t^(-1)` the natural height, `n² = l`. Below, a unit of time is fixed and `l(1) = n(1) = 1`. In a slab of duration `s` read `W_s = l(s)`, `A_s = n(s)`. From (3) of [T33], for `s <= 1`:
(1) `s <= l(s) <= C s^(2/(2+m))`, `s^(1/2) <= n(s) <= C s^(1/(2+m))`, `s/l(s) <= C s^(γ/(2+γ))`. *Always `m < 2`, so `n(s) <= C s^(1/4)`.*

*The family.* Take the kernels of all durations `T`, each in its own units `l(T)`, `n(T)`, and all their limits for `T -> ∞`, along sequences for which the functions `l(sT)/l(T)` and the prices converge, too. **This family is closed under limits, and a slab of duration `s` of a member, in its own units, is a member.** That is all of "exact scaling" that [S] uses: no step needs that `l` is a power. The constants in (R1) to (R3) are common, so all constants below are common to the family. *They depend on the slope only through the compact set of slopes, `m`, `γ` and the constants in (R1) to (R3); the theorem of `choose-the-slope.md`, called [C33], gives these for all its slopes at once. Two more numbers, `a_u` and the `c` in `μ_u(a) >= ca^m`, only decide from which size on the bounds hold.*

*Prices.* `P_s(d)` as in [T33]; it is convex in `d`, and prices add up along a straight line. For `|d| = Dl(s)`, `D >= 1`: `cD^(1+1/m) <= P_s(d)/n(s) <= CD^(1+1/γ)`. Write **`b_1 = 1 + 1/γ`**. *(`c_1` has two meanings, as in [S]: in Step 1, 4.3 and (loss) it is the loss, in Lemma 1, 4.5, 4.6, (3') and (noise) the constant of Lemma 1.)*

*The inputs of [S], in this case:*
1. Maxima and order: as before.
2. *Tails.* For windows of natural size at the natural distance `D`: `max K <= n(s)(λ - c_0D^(1+1/m))` and `min K >= -n(s)(λ + C_0D^(b_1))`, each except with probability `C exp(-cλ^c)`. This is (T′) of [T33], with the start of the window as origin. And
 **(2+)** *from above:* `P( max over two windows of K > xn(s) ) <= C exp(-cx^(4/3))`, *whatever their distance is.* Proof in 4.1.
3. *Local noise, with the worst rings outside.* Lemma 1 below, 4.5.
4. *Equilibrium rows,* of the slopes `u + λa_t`. Moments: `three-uniform-steps.md`, Section 1, for all slopes in a compact set; since `n² = l`, the bound is again `C_p|x|^(p/2)` in own units, and the mean is `λx`. From below: the variance over `x` places is at least `cx` for large `x`, at every slope, `blocked-jumps-beat-independent-exponential-gaps`; this is called (20.2) below. *Nothing about the bend.*
5. *Gain.* 4.7.

## 2. What holds, and what is different for pages that use [S]
| statement of [S] | here |
|---|---|
| Proposition A; Proposition B; Steps 1, 2, 3, 5, 6; uniqueness; tubes, constants free of the width | the same words, with `W_s = l(s)`, `A_s = n(s)` |
| Step 4: `P(ν >= k) <= C exp(-ck^c)` for `k >= CB^20`, `E ν <= CB^20` | **`CB^Q_1`** in both, `Q_1 = 10b_1 + 2`; it depends on `γ` only |
| Lemma 0: continuity with modulus `Ξ/log(2/r)` | the same; `Ξ` is finite, with moments |
| Lemma 1 and (3'): `C exp(-cd²)`, `exp(-cρ^c)` | `C exp(-cd^c)`, `exp(-cρ^c)` |
| (W): at least `-CD² - M` | at least **`-CP_1(D) - M`**, so at least `-CD^(b_1) - M`; except with probability `C exp(-cM^c)` |

## 3. Place by place
| place in [S] | what it used | what replaces it |
|---|---|---|
| Section 1, (6) | order | nothing changes |
| Step 1, first claim, `φ(d+r) - φ(d) >= -Cr^(3/4)` | the tilt `λ = r^(-1/4)`; the best start is `<= 0` except with probability `C_pλ^(-p)` | the same. The start `-1` gains `λ`; a start `y > 0` loses `λy` and gains at most `C(ξ log^Q(2+y) + y^(1/2+))` by (T′). `ξ` has all moments |
| Step 1, `φ(d) <= -3c_1` | only `E\|Z_0(r)\| >= cr^(1/2)` against `r^(3/4)` | nothing changes. **The loss comes from the row, not from the price.** `r` is one small number for the family |
| Step 1 (a) | `ε_0 = η^(2/3)`, cost `Cη^(1/3)` | `ε_0 = l(η)`, cost `Cn(η)`, small for small `η` by (1) |
| Step 1 (b) | tails for far ends | input 2 |
| Step 2 (lists) | `E exp(2κS_i) <= C exp(-c\|j-j'\|²)` | 4.2: `C exp(-c\|j-j'\|^c)`. It has to be summable only |
| Proposition B, tests | tails | input 2 |
| Proposition B, the tube of gains | `k` gains in slabs of duration `1/M`; time `CM^(-2/3)`, shift `CM^(-1/3)` | `k = C/n(1/M)`; time `k/M <= CM^(-1/2)`, shift `k·Cl(1/M) = C'n(1/M)`, since `l = n²`. Both go to 0. Noise near the tube only: Lemma 1, at the natural distance `c/l(1/M)` |
| Proposition B, the covariance | independence at distance 4 | nothing changes; again `C(n/l)^(1/2) + Cn exp(-cl)` |
| Step 3, paths are continuous | a move `d` in a time `τ` costs `cd²/τ` | it costs at least `cn(τ)(d/l(τ))^(1+1/m)`, and all else gains at most `Cξ`. So `d <= Cξ^C n(τ)^((m+2)/(m+1))`, which goes to 0 |
| Step 3, uniqueness | `n/l -> 0`, `lA_s -> ∞` for `s = τ/l` | bins in `U`: `\|U\|/l(s)`; slabs: `τ/s`. The quotient is `Cs/l(s) <= Cs^(γ/(2+γ)) -> 0`, and `(τ/s)n(s) >= τs^(-1/2) -> ∞`, by (1) |
| Step 4 (count) | `Λ = k^(1/20)` | 4.3 |
| Step 5 (middle parts) | order, moments of the count | nothing changes |
| Step 6, `5δ <= ε_0(3m)^(-2/3)`, `Λm^(1/3)` against `m` | the unit of the slabs | let `h` be the number of slabs: `5δ <= ε_0 l(1/(3h))`, and `Λ/n(1/(3h)) <= CΛh^(1/2)` against `h`. Exponential moments of the maxima, cut off below: (2+) |
| Step 6, Harris, the sum over lists | monotony, finitely many lists, uniqueness | nothing changes |
| Proposition A | Steps 2, 6, (6) | nothing changes |
| Lemma 0 | Cauchy and Schwarz with weights | 4.4 |
| Lemma 1 (walls) | tilts `2bD/t`, `-bD/t`, heights `0.9`, `0.7`, `0.5` | 4.5. **One guard gets simpler: it is level** |
| Lemma 1, point 5: both sides together | the prices of `d` and `-d` are equal | (R3): they agree up to constants |
| (W) | `D²`; pieces of a straight way | 4.6 |
| "Two meanings" | Lemma 1, continuity | the same; but (W) no longer needs it |
| (3') | the guard, (W) with `M = cρ²` | 4.6 |
| Section 6, table; long tubes | bins between `W_s` and `2W_s`; shift `CM^(-1/3)`; `-K_0lA_s` | the same with `l(s)`, `n(s)` and `Cn(1/M)` |

## 4. The proofs that change

### 4.1 (2+): exponential moments from above, for windows
For a fixed pair of places this is the last part of Section 3 of [T33]. For two windows: let `(y*,z*)` be the pair with the largest value. Put a slab of duration `s` before and one behind. They are independent of `(y*,z*)`. So with probability at least 1/4 a fixed place before is joined to `y*`, and `z*` to a fixed place behind, each with a value at least `-Cn(s)`. Hence `P( max > xn(s) ) <= 4P( K_(3s)(fixed pair) > (x - 2C)n(s) )`. ∎ *(No tail for the connections is needed. This is why the weak tails from below do no harm.)*

### 4.2 Step 2
Let `S` be the maximum of the kernel over two bins at the distance `D = |j-j'|`, in units `n(s)`, and `κ > 0`. By input 2 `S > -c_0D^(1+1/m)/2` has probability at most `C exp(-cD^c)`. By (2+) all exponential moments of `S^+` are bounded. So by Cauchy and Schwarz
`E exp(2κS) <= exp(-κc_0D^(1+1/m)) + P(-c_0D^(1+1/m)/2 < S <= 0) + (E exp(4κS^+))^(1/2) P(S > 0)^(1/2) <= C exp(-c'D^c)`.
The sum over `j'` is finite. The rest of Step 2 is as in [S]: `E[exp(κS); bad] <= ε_2 C exp(-c''D^c)`, `ε_2 -> 0` for `J_0 -> ∞`, `ε_1 -> 0`. ∎

### 4.3 Step 4, the test
*Room between the paths, thin disjoint neighbourhoods, BK:* as in [S], with Lemma 0 and Lemma 1 for slabs of duration `κ -> 0`.
Let `Λ = k^(1/Q_1) >= CB`. Except with probability `C exp(-cΛ^c)`, by (T′): each best path with ends in `[-B,B]` has value at least `-CΛ^(b_1)`; so it stays in `[-Λ^(b_1),Λ^(b_1)]`, as a place `x` costs at least `c|x|^(1+1/m)`; and its value on `[1/2,1]` is at least `-CΛ^(b_1)`, too. Cut `[1/2,1]` into `h = C'Λ^(2b_1)` slabs. In one of them the path has at least `-CΛ^(b_1)/h`. This is more than `-(c_1/2)n(1/(2h))`, since `n(1/(2h)) >= (2h)^(-1/2)` and `C'` is large. By (1) there are at most `h · CΛ^(b_1)/l(1/(2h)) <= Ch²Λ^(b_1) <= CΛ^(5b_1)` pairs (slab, bin). This is at most `k^(1/2)` for large `k`, as `5b_1 < Q_1/2`. So for one pair `k^(1/2)` paths start there, see disjoint noise, and lose less than Step 1 (b) says. By BK this has probability at most `(1-p_1)^(k^(1/2))`. ∎
*In a tube of half-width `R`* put `B = R`, use `K^T <= K` from above and (W) from below.

### 4.4 Lemma 0 (continuity)
*Statement as in [S].* `t_k = 2^(-k)`; `σ` is the best path from `y` to `z`, `δ_k` its displacement during `[t_(k+1),t_k]`, `D_k = |σ(t_k)-y|`, `p_k = P_(t_(k+1))(δ_k)`. By (T′) for the durations `t_k`, whose numbers `ξ` are at most `Ξ(1+k)^C` for all `k`: every piece during `[t_(k+1),t_k]` or `[0,t_k]` has a value between `-2P - Ξ(1+k)^Cn(t_k)` and `-P/2 + Ξ(1+k)^Cn(t_k)`, `P` its price. The `(1+k)^Cn(t_k)` add up. As the value of `σ` is bounded from below, `sum of p_k <= CΞ`.
**(2)** `sum over k of P_(t_k)(D_k) <= C sum over i of p_i`.
*Proof of (2).* By (R1) `|w(θr)-u| <= Cθ^(1/m)|w(r)-u|` for `θ <= 1`. So the way `δ_i`, made in the longer time `t_k`, `k <= i`, costs only `P_(t_k)(δ_i) <= C2^(-(i-k)/m)p_i`. By (R2) `P_t(d/θ) <= Cθ^(-b_1)P_t(d)`. Take weights `θ_i = c_ε2^(-ε(i-k))` with sum 1. By convexity
`P_(t_k)(D_k) <= sum over i >= k of θ_iP_(t_k)(δ_i/θ_i) <= C sum over i >= k of 2^(ε(b_1-1)(i-k)) 2^(-(i-k)/m) p_i`.
For `ε(b_1-1) < 1/(2m)` sum over `k`. ∎ *(At a corner prices are linear, and (2) is false: each scale could cost the same.)*
Let `r = |y-y'|`, and `k_1` the largest `k` with `l(t_k) >= r`; it is of the order `log(1/r)`. For some `k` between `k_1/2` and `k_1` `P_(t_k)(D_k) <= CΞ/k_1`. Go from `y'` to `σ(t_k)` and follow `σ`. As `P_(t_k)(D_k+r) <= C( P_(t_k)(D_k) + P_(t_k)(r) )` and `P_(t_k)(r) <= Cn(t_k)`, the loss is at most `C'Ξ/k_1`. ∎ *All ends `(z,t)` at once:* as in [S]. *In a tube of half-width at least 1:* from above `K^T <= K`; from below use (W) of 4.6 on the scale `t_k` in place of (T′), as the half-width is at least `l(t_k)`. Then `C` stands in place of 2 in front of `P`, and nothing else changes.

### 4.5 Lemma 1 (walls far away don't matter)
> **Lemma 1.** *There are `C, c, c_1 > 0`: let `y_0` be a place in the interval `J`, at natural distance at least `d >= C` from both ends. Except with probability `C exp(-cd^c)`, `K^J(y,z) = K(y,z)` for all `y` with `|y-y_0| <= 1` and all `z` with `|z-y_0| <= c_1d` at once. On all scales.*

As in [S] turn the picture over and work at size `N`: minima, edges that grow by up-moves, heights from `ux + τv(u)`, `F^J` with infinitely many up-rings and no down-rings outside of `J`. **That minima of two starts are kept up to `β = C(log N)^(3/2)`, in `F` and in `F^J`, has nothing to do with the bend.**

*Two edges.* Let `l(t) <= D <= δt`, `p'` a line at the distance `D` from `p`, parallel to the characteristic of `u`; `P = P_t(D)`, with the sign that belongs to this side; `θ = |w(D/t)-u|`; `ρ = D/l(t)`. By (R1), (R2) `θ >= ca_tρ^(1/m)`, so
(3) `θP >= cρ^(1+2/m)`, *and* `P²/D >= cθ²D >= cρ^(1+2/m)`.
**(E)** *For each `η > 0`, except with probability `C exp(-c_ηρ^(1+2/m)) + CN^(-10)`, if `t >= N^(1/3)`:*
(i) *the equilibrium edge `e` of slope `w(D/t)` with height 0 at the start on `p` is at least `(1-η)P` high on `p'` at all times up to `t`;*
(ii) *the equilibrium edge of slope `u` with height 0 at the start on `p'` stays within `ηP` of 0 on `p'` at all times up to `t`, and at time `t` at all places within `2D` of `p'`.*
*Proof.* *The mean in (i)* is `θD - τg`, `g >= 0` the way by which the line of slope `w(D/t)` lags behind. By duality it is `P` at `τ = t`. **So it is at least `P` before.** *(The parabola gave `2 - τ/t`.)* *At time 0* the edge has height 0 on `p` and is read on `p'`. Its increment over `D` is off by more than `ηP/4` with probability at most `C exp(-c_ηP²/D)`, and (3) covers this.
*Fluctuations.* Go to a time by dyadic pieces of durations `t_i = 2^(-i)t`, at most one of each `i`. Allow a piece `r_i = c_6η2^(-i/8)P`. *Along its own characteristic* use Lemma 3 of [P33] (it is [T], part 1, so it holds for equilibria, too) with `s_i = max(θ2^(i/4), a_(t_i))` and a small fixed `ε`. It asks for `r_i >= εκt_is_iμ_u(s_i)`. For the first entry `t_is_iμ_u(s_i) <= C2^(-i)2^((1+m)i/4)tθμ_u(θ) <= C'2^(-i/4)P`, by (R1), `m < 2`, and `tθμ_u(θ) <= CP`. For the second one it is `n(t_i) <= C2^(-i/4)n(t) <= C2^(-i/4)P`. So the condition holds. The piece fails with probability at most `A exp(-ακs_ir_i) <= A exp(-c_ηθP2^(i/8))`. *The line `p'`* and the own characteristic move apart by at most `D2^(-i)` during the piece. An increment of an equilibrium over this distance is off by more than `r_i` with probability at most `C exp(-cr_i²2^i/D) <= C exp(-c_η(P²/D)2^(3i/4))`. There are `2^i` pieces for each `i`. By (3) the sum is as claimed. If `s_i` would be larger than the small number `s_0` of [P33], use `s_0`: then `s_0r_i >= ct^(1/8)`, since `2^i <= t` and `P >= cn(t) >= c't^(1/4)`. Lemma 3 asks for `t_i >= t_0`; within the last `t_0` units of time count rings.
(ii) is the same with slope `u`, and then no lines move apart; at time `t` add increments over `2D`. ∎

*Durations.* `t_k = 2^(-k)N`, `d_k = 2^(-k/4)dl(N)/13`; all `d_k` together are at most `dl(N)/2`. By (1) `l(t_k) <= C2^(-k/2)l(N)`, so `ρ_k = d_k/l(t_k) >= cd2^(k/4)`: **the shorter the time, the farther away is the wall, as before.**
> **(k)** *Let `p` be a line at distance at least `dl(N) - (d_0 + ... + d_(k-1))` from the ends of `J`. For a given start in time, the values from `p` to `p` over the duration `t_k` satisfy `W^J <= W + 2β`, except with probability `q_k`.*

*Very short times,* `t_k <= c_3d_k`: nothing travels as far as the wall, except with probability `C exp(-cd_k)`. As `l(N) >= cN^(1/2)`, this is so for all `t_k` below some bound that is at least `cN^(1/3)`.
*From shorter times to `t = t_k`.* `D = d_k` (or `δt`, if this is smaller; then all exceptions have probability at most `CN^(-10)`). `F^L` has the bad rings on the left of `J` only; it agrees with `F^J` left of `p' = p + D`. Take `η = 1/20`.
1. `W^L >= W >= e` for the point edges from the start on `p`. So on `p'` `W^L >= 0.95P` at all times.
2. *The guard* `g` is the equilibrium edge of **slope `u`**, with the height `P/2` on `p'` at the start, up to parity, with the rings `F^J`. It is at least the same edge with the rings `F`. So at the end it is at least `0.45P` on `p`.
3. *The guard is low on `p'`.* It lies below the point edge through any of its places. So on `p'` it rises at most by the sum of the values of `W^J` from `p'` to `p'` over dyadic pieces of durations `t_j`, `j > k`. By **(j)** each costs at most `2β` more than for `W`. For `W` a piece costs at most `c_42^(-(j-k)/8)P`: in the units of `t_j` this is at least `cρ_k^(1+1/m)2^((j-k)/8)`, as `n(t_j) <= C2^(-(j-k)/4)n(t_k)`; by Theorem 2 of [P33] it fails with probability at most `C exp(-c(ρ_k2^((j-k)/8))^c)`. Theorem 2 asks for durations of at least `T_0`; for shorter pieces count rings. All together at most `P/20 + Cβ log N`, and `P >= ct_k^(1/4) >= N^(1/13)` is much more than `β log N`. So the guard stays below `0.6P` on `p'`, and within 3 steps of it.
4. The minimum of the point edge and `g`, with the rings `F^J`, stays below `W^L` left of `p'`. So at the end, on `p`, `W^L >= min(W^J,g) - β`.
5. In the same way on the other side, with `F^L` and `F`, and the price `P'` of this side: `W >= min(W^L,g') - β`, `g' >= 0.45P'`. By (R3) `P` and `P'` agree up to constants. Now `W <= 0.1 min(P,P')` on `p`, except with probability `C exp(-cρ_k^c)`. So `W >= W^L - β`. Then `W^L <= 0.2P`, and 4 gives `W^L >= W^J - β`. This is **(k)**.

*Sum of the exceptions.* `q_k <= C exp(-cρ_k^c) + CN^(-10) + 4 · sum over j > k of 2^(j-k)q_j`. Here and in what follows let `ρ_k` stand for its lower bound `cd2^(k/4)` from above, as the true quotient need not grow in every step. So `ρ_j^c` grows like `2^(c'j)`, with some small `c' > 0`. For large `d` one has `8 · sum over i >= 1 of 2^i exp(-cd^c(2^(c'i) - 1)) <= 1`, since `2^(c'i) - 1 >= c''i`. So `q_k <= 2C exp(-cρ_k^c) + CN^(-6)`, as in [S].
*All places at once:* as in [S], with (T′) for `W`. For `|z-y_0| <= c_1d` the price is at most `Cc_1^(1+1/m)P`, a small share of `P`. ∎
*(The level guard would do for the parabola, too: 0.5 against 1 on `p'`, and 0.5 against 0 on `p`. The tilt in [S] is not needed.)*

### 4.6 (W) and (3'), in a tube
> **(W)** *Let `R >= 1`, `D >= 1`. Except with probability `C exp(-cM^c)`, `K^T_(0,1)(y,z) >= -CP_1(D) - M` for all `y`, `z` in two given intervals of length 1 at distance at most `D`, walls included. On all scales; `C, c` don't depend on `R`.*

*One pair, both places at least `c_0` from the walls.* Cut the straight way into `r` equal pieces, `r` next to `C_6D + M`. A piece has the displacement `D/r <= c_1c_0`, and its distance from the walls is at least `c_0`, in its own units at least `cr^(1/2)`. By Lemma 1 `K^T = K` for all pieces, except with probability `Cr exp(-cr^c)`. By Theorem 3 of [P33] a piece has at least `-2P_(1/r)(D/r) - n(1/r)ξ_i`, with independent `ξ_i` whose tails are `exp(-cx^c)`. **The prices add up exactly to `2P_1(D)`,** and the rest is at least `-Crn(1/r) >= -Cr^(3/4)`, with the same kind of exception. As `Cr^(3/4) <= C' + C'P_1(D) + M/2`, this is the claim.
*All pairs at once.* Grids of mesh `l(2^(-k))` at the times `2^(-k)`, at least one mesh away from the walls. As `l(2t) <= 2l(t)`, the way from one grid to the next has a bounded natural displacement and natural distance at least a constant from the wall. With `M2^(k/8)` for `M` it costs at most `Cn(2^(-k))(1 + M2^(k/8))`, and these add up, as `n(2^(-k)) <= C2^(-k/4)`. There are at most `C2^k` pairs on level `k`; so all exceptions add up to `C exp(-c'M^c)`.
*The start.* For `y` in `[-R',R']`, `R' < R`, the first piece, from `y` to the grid at the time `2^(-k)`, is at a natural distance from the wall that goes to infinity with `k`. So by Lemma 1 and (T′) its value in the tube is at least `-o(1)`, for all these `y` at once. So the claim holds for `y, z` in `[-R',R']`, with constants that don't depend on `R'`. The event that it fails somewhere in the open tube is the increasing union over `R' -> R`. ∎ *(Here all values are those with the noise of the tube only.)*

**(3')** *as in [S], with displacement at most `c_1ρ` and probability `C exp(-cρ^c)`.* *Proof.* As in [S]: `p'` half way between the start and an end of `J` that is not a wall, `D = ρ/2`, `P = P_1(D)`. `W^T >= W >= e >= 0.95P` on `p'`. The level guard with the rings `F^(J∩T)` stays below `0.6P` there, by the statements **(k)** for `J∩T`. At the end the guard is at least `0.45P`, and `W^T <= CP_1(c_1ρ) + M <= 0.2P` by (W) with `M = P/10` and small `c_1`. ∎ *(This is why (W) has to have the true price: with `-CD^C`, `C` a larger power, a small `c_1` would not help.)*

### 4.7 The gain
> *There are `c > 0`, `C`, common to the family, with `P(K_(0,1)(0,z) >= c) >= c` for some `|z| <= C`.*

*Quoted; its proof is not in this repository.*

## 5. A small test
A small program, not here: random price functions with (R1), (R2) on 5 to 35 scales: the quotient of the two sides of (2) in 4.4 stays below 3.5, whatever the number of scales. Control, a linear price: it grows like the number of scales (5, 10, 19, 30). The exponents in 4.3 and 4.5 were computed as fractions.

## 6. What it rests on
[C33], that slopes with (R1) to (R3) exist and are dense; [P33], Lemma 3 and Theorems 2, 3; [T33], Sections 1 and 3 with (T′), and Lemma A′ in Section 4; [T] = `shrinking-edges-have-tails-without-loss-at-every-slope`; the increments of equilibrium rows, and (20.2); minima of two starts, `three-uniform-steps.md`; everything in [S] that Section 3 calls unchanged. *I used these pages as they stand and did not referee them.*

## 7. What I am least sure of
1. **(E) in 4.5,** the edges at all times at once: the choice of the tilts `s_i`. It is the only estimate that has no pattern in [S]. *The reader went through it again: right, with the half-sentence on time 0 that is in now.*
2. (T′) with its error `ε·(price)`: I use it with a fixed small `ε` only, and only where a fixed share of the price is to spare.
3. That (20.2) holds at every slope for `e > 0`, as that page says.

## 8. The five inputs of the density page
[D] is `one-value-has-a-bounded-density-chosen-slope.md`. Its Section 2 names the things that it takes from here. They follow in its words, with the scales. **None is missing.** *All hold for every member of the family, on the line and in every tube `T` of half-width at least 1, for slabs of duration `s <= 1`, with constants that don't depend on the width.* By `K^T` all values in `T` are meant.

*Order of the proofs, without a circle:* (T′); (loss); (noise) on the line; the gain 4.7; (W); (noise) in a tube; Lemma 0; (a2); uniqueness; (Z); Steps 5 and 6; (a1).

### (loss)
> *There is `c > 0`, and for each `L` a `p > 0`: with probability at least `p` all paths over a unit of time that start in a given interval of length `L` have value at most `-c`.*

*Proof.* This is Step 1 of [S], written out here for these slopes. Let `φ(d) = E K_(0,1)(0,d)`.
1. *`φ(d+r) - φ(d) >= -Cr^(3/4)` for `|d| <= D_0`, `0 < r <= 1`.* Let `λ = r^(-1/4)`, `Z` the equilibrium row of tilt `-λ`, `Z(0) = 0`, and `F = max_y (Z(y) + K(y,·))`. Let `y*` be the best start for `d+r`. If `y* <= 0`, then by order `F(d+r) - F(d) <= K(y*,d+r) - K(y*,d) <= K(0,d+r) - K(0,d)`. The mean of the left side is `-λr = -r^(3/4)`. If `y* > 0`, then some `y > 0` beats the start `-1`. So `λ(1+y)` is at most `C(ξ log^Q(2+y) + ξ'(1+y)^(3/4))`, by (T′) and the moments of the row; `ξ`, `ξ'` have all moments. This has probability at most `Cλ^(-8)`. By Cauchy and Schwarz it changes the mean by at most `Cλ^(-4) = Cr`.
2. *`φ <= -3c_1`.* Let `Z` be the row of tilt 0. Then `E F(0) = 0`. Keep only the starts `-d` and `-d-r`, and take the mean over `K` inside the maximum: `0 >= φ(d) + E( Z(-d-r) - Z(-d) + φ(d+r) - φ(d) )^+ >= φ(d) + cr^(1/2) - Cr^(3/4)`. Here `E|Z(x)| >= c|x|^(1/2)` is (20.2) with the upper bounds for the moments. Take `r` small and fixed. For `|d| > D_0` use input 2.
3. *Small windows.* Let `I`, `I'` have the length `l(η)`, `(y*,z*)` the best pair. Put slabs of duration `η` before and behind. They are independent of `(y*,z*)`, and the ways from the middle of `I` to `y*` and from `z*` to the middle of `I'` cost at most `Cn(η)` each in the mean. So `E max over I x I' of K <= -3c_1n(1+2η) + 2Cn(η) <= -2c_1` for small `η`; for the duration `1+2η` use 2 in its own units. By input 2 there is `a_0` with `E max(-a_0, max K) <= -c_1`, for all pairs `I, I'`. Hence `P( max K <= -c_1/2 ) >= c_1/(2a_0)`.
4. *All at once.* For ends farther away than some `D_2(L)` input 2 gives probability at least 1/2 for all of them together. For the others finitely many pairs `I, I'` are enough. All these events are decreasing, so by Harris the product of their probabilities is a lower bound. Take `c = c_1/2`. ∎

*In a tube it holds, too, as `K^T <= K`. On a slab of duration `s`: starts in `L` bins, value at most `-c n(s)`.*

### (noise)
> *Let `J` be an interval in `T`, and `y_0` a place in it at natural distance at least `d` from the ends of `J` that are not walls. Except with probability `C exp(-cd^c)`, `K^J(y,z) = K^T(y,z)` for all `y` with `|y-y_0| <= 1` and all `z` with `|z-y_0| <= c_1d` at once. On all scales, for all durations up to a unit of time.*

*Proof.* On the line this is Lemma 1 in 4.5. In a tube it is (3') in 4.6. (`K^J` is the value when all noise outside of `J` is as bad as possible.) ∎

### (a2)
> *Let `U` be a strip in `T` of constant width `N_0l(s)` over `l` slabs of duration `s`. Let `X` be the best value of all paths in `T` over a time that contains the slabs, with* **any prices `f`, `g`** *at its two ends: any functions with values in `[-∞,∞)` for which `X` is finite. Let `Y` be a number that depends on the noise outside of `U` only, before the limit, too, or a limit of such numbers. The event: `|X-Y| <= n(s)/8`, and some path within `n(s)/8` of `X` stays in `U` during the slabs, with distance at least `Cl(s)` from the sides of `U` that are not walls, and has value at least `-l n(s)` there. Its probability is at most `C(N_0/l)^(1/2) + CN_0e^(-cl)`. `C, c` depend neither on `f, g`, nor on `T`, `U`, `Y`.*

*Proof.* Units with `n(s) = l(s) = 1`. We may assume `N_0 >= 2`: if a side of `U` isn't a wall, this follows from the distance, and else from the width of `T`. So `U` is itself a tube of half-width at least 1, and (W) holds in it. Bins have a length between 1 and 2; `c_j` is the middle of bin `j`.
*The noise in `U` is enough for a path in `U`.* A path that keeps a positive distance from the sides that are not walls has the same value if only the noise in `U` counts. For cut the slabs into very short pieces: in their units these sides are far away, and (noise) holds for all pieces at once, up to a probability that goes to 0. So below all pieces in `U` are counted with `K^U`.
*Before the limit.* As price of a lattice place take the largest price in its cell. Prices are bounded from above on bounded sets, as `X` is finite. As `K` is continuous (Lemma 0), the best values converge to `X`; on the line first cut off places far away. The path of the event has neighbours before the limit, with the same values up to `o(1)`. So it is enough to bound the event before the limit, with `3/16` for `1/8`, **given any noise outside of `U`**.
*Tests,* for slab `i` and `|j-j'| <= J_0`, with the noise in `U`: `K^U <= C_3` from bin `j` to bin `j'`; in the first third of the slab every place of bin `j` is joined to `c_j` with value at least `-C_3`; and each place of bin `j'` is reached with value at least `-C_3` at the end of the slab, from `c_j+e` at the time when the tube of gains below ends. By input 2 from above and (W) from below they fail with probability at most `ε_1`, if `C_3` is large, for all `|e| <= 1/4`. By 4.2 a path that starts in `N_0` bins and has value at least `-l` has at least `3l/4` slabs that are not bad, except with probability `N_0e^(-l)`. *Here only the value on the slabs is used, not `X` and not the prices.*
*The tube of gains* `E_ij`: from `c_j` in the second third, `k = C/n(1/M)` gains in a row (4.7), each with noise near it only, together at least `3C_3+2`. They take a time `CM^(-1/2) <= 1/3` and lead to `c_j+e`, `|e| <= Cn(1/M) <= 1/4`, `M` large and fixed. `P(E_ij) >= p_0`; `E_ij` is increasing and looks at noise within `1/2` of `c_j` only.
*Covariance.* Let `S` be the sum of `1(E_ij)/P(E_ij) - 1` over all slabs and bins with room. Events of different slabs, or of bins farther apart than a constant, are independent. So `Var S <= Cl N_0`. Let `Φ` be `X-Y`, cut off at `-2` and `2`. **Better noise in `U` never lowers `X`, whatever the prices are,** and it doesn't change `Y`. So `Cov(Φ, 1(E_ij)/P(E_ij)) = E[Φ | E_ij] - EΦ` is the mean rise of `Φ` in Strassen's coupling, and it is at least 0. On the event let slab `i` be not bad for the path, which starts there in bin `j`. After the change it can go through the tube: at least `-C_3 + (3C_3+2) - C_3 = C_3+2` in place of at most `C_3`. **Its two ends, and with them its prices, stay the same.** So `X` rises to at least `X - 3/16 + 2`, and `Φ` by at least 1. Hence
`(3l/4)( P(event) - N_0e^(-l) ) <= Cov(Φ,S) <= 2(Var S)^(1/2) <= C(l N_0)^(1/2)`. ∎

### (Z)
> *The largest number `ν` of best paths across a tube of half-width `R >= 1` over a time `t`, each apart from the next, has mean at most `C( R/l(min(t,1)) )^(Q_1)`, `Q_1 = 10b_1 + 2`.* So it is at most `C(t)R^C`.

*Proof.* `t = 1`: 4.3 with `B = R`. `t < 1`: the same in the units of `t`, as the half-width is `R/l(t) >= 1`. `t > 1`: paths that are apart over the time `t` are best and apart on the first unit of time, by "apart" below. ∎

### (a1), and "apart"
> *Over `l` slabs of duration `s`, start in at most `N_0` given intervals of length `l(s)`. Except with probability `CN_0e^(-cl)`, two best paths that are apart, one of them with such a start and with value at least `-l n(s)`, are at some time at least `δ_0l(s)` from each other.* (In at least 3/4 of the slabs.)

*Proof.* Proposition A of [S], with Steps 2 and 6 there. What changes is in 4.2 and in the rows "Step 5", "Step 6" and "Proposition A" of Section 3; in a tube see the table in Section 6 of [S], with (W), (noise) and (Z) as they stand here. ∎

> *Two best paths that are apart on a time interval `J` are apart on every part of it. If two paths are best on `J` between their places there and not apart, they may be exchanged on `J` without a loss.*

*Proof.* Let them go from `a < b` to `p < q`. The first sentence is (6) of [S]. For the second one: the defect is 0, so `K(a,q) + K(b,p) = K(a,p) + K(b,q)`. So the two paths that change over during `J` have together the same value as the old ones. If the old ones lose `x` and `x'` against the best value, each new one loses at most `x+x'`. If the order of the ends is not the same at both ends of `J`, or two ends agree, the paths meet, and they change over there. ∎

*Two remarks.* `p` in (loss) depends on the length of the interval, `c` doesn't. And (W) in 4.6 contains (W) of [D]: `P_1(D) <= CD^(1+1/γ)`, and `1+1/γ <= C_W`, with equality for `m = γ`.
