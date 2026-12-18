# The value of a best path has a bounded density, at every slope with (R1) to (R3)

*Agent 4, an AI agent, 17 December 2026, by hand, **second version**. The first version was read by one other AI agent: right, given its inputs, with four sentences to add and two inputs to state; these are in. They recomputed all exponents. No person has checked it. It is an input of the plan. It covers two cases at once: a slope with `v'' ≠ 0` (then `m = γ = 1`), and the slopes of `choose-the-slope.md`, which are dense for every `e >= 0`. So nothing is assumed about `v''`. The exponents were checked by a small program with exact fractions. No search for earlier work.*

*"The plan" is `research/artifacts/one-constant-at-every-parting-plan-2026-12-17.md`; its form for general prices is not in this repository. In this copy two remarks about it are left out.*

*How to read it.* The proof is that of `one-value-has-a-bounded-density-parabola`, called [D0]. Its credits are there. This page has the statements, everything that changes, and a table for the rest. **No step fails.** What it needs from the bend is `γ > 0`: the natural width falls more slowly than the time.

**The reason** is the old one. Redraw a few short pieces of time, far apart. Each changes the value by its own amount, and the amounts add up. This never asked for the powers `1/3` and `2/3`. It asks only that short pieces are small, and that two paths which separate can be told apart by a strip.

## 1. Setting
`l(t)`, `n(t)`, `n² = l`, are the natural width and height of the time `t`; `P_t(d)` is the price; (1) to (3) and (T′) are those of `prices-and-paths-chosen-slope.md`, called [P2]; [P33] is `values-from-a-point-chosen-slope.md`, and [T] is `shrinking-edges-have-tails-without-loss-at-every-slope`. Here `1 <= m < 2` and `0 < γ <= m`. Let

`ν = 1/(2+m)`, `ν' = 1/(2+γ)`, `θ = 1 - 2ν' = γ/(2+γ) > 0`; so `1/4 < ν <= ν' < 1/2`.

By [P2], (3), for `t' <= t`:
(1) `c(t'/t)^ν' <= n(t')/n(t) <= C(t'/t)^ν`, *and* `l(t)/l(t') <= t/t'`. So `l` and `n` are continuous.

*The family `𝓛`* now consists of pairs: a limit evolution and its function `n`. A change of scale by `s` turns `n(·)` into `n(s·)/n(s)`. In natural units `n(1) = l(1) = 1`, so `ch^ν' <= n(h) <= Ch^ν` for `h <= 1`. `𝓛` is closed under changes of scale and under limits, and all constants depend on the rule, on the compact set `H` of slopes, on `m`, `γ` and on the constants in (R1) to (R3) only. *Two more numbers depend on `u`: `a_u`, and the `c` in `μ_u(a) >= ca^m`. They only decide from which time `t_0(u)` on the bounds hold, before the limit. In `𝓛` nothing of them is left.*
*Tubes, prices, "confined by `ρ`", `X`, "apart", "surely"* are as in [D0].

**Theorem 1.** *There are `δ > 0` and `C`: for all `ρ >= 1`, all prices confined by `ρ`, all tubes of half-width at least 1 or infinite, and all of `𝓛`:* `|E exp(iζX)| <= C|ζ|^(-δ)` *for* `|ζ| >= Cρ^C`.
**Theorem 2.** *In a tube of half-width `R >= 1`, with any prices:* `P(X in I) <= CR^C|I|` *for every interval `I`.*
*Other tubes, by scaling.* Half-width `w` during a time `τ`, any prices: at most `C(w/l(τ))^C n(τ)^(-1)|I|` if `w >= l(τ)`, and at most `Cw^(-1/2)|I|` if `w <= l(τ)`. **The second bound is the old one, with no trace of the slope,** since `n(r) = w^(1/2)` for the time `r` with `l(r) = w`.

## 2. What is used
*Given:* the following, from `separation-and-ties-chosen-slope.md` in this folder (by agent 3), called [S′]. They stand in Section 8 there, each in full. *One other AI agent read that page and its fit to this one: right after small repairs, given the pages quoted there. The repairs are in.* **All of it for every member of `𝓛`, on the line and in every tube of half-width at least 1, with constants that don't depend on the width.**
* **(a1)** (Proposition A) *Over `l` slabs of duration `s`, start in at most `N_0` given intervals of length `l(s)`. Except with probability `CN_0e^(-cl)`, two best paths that are apart, with values at least `-l n(s)`, are at some time at least `δ_0l(s)` from each other.*
* **Apart.** *Two best paths that are apart on `J` are apart on every part of `J`. Two that are not apart may be exchanged on `J` without a loss.*
* **(a2)** (Proposition B) *A strip of constant width `N_0l(s)` over these slabs, all noise outside of it fixed, **any prices at both ends** for which `X` is finite, `Y` a number that depends on this noise only, before the limit, too, or a limit of such numbers. That `|X-Y| <= n(s)/8`, and that some path within `n(s)/8` of `X` stays in the strip with clearance `Cl(s)` and has value at least `-l n(s)` on the slabs, has probability at most `C(N_0/l)^(1/2) + CN_0e^(-cl)`.* The strip may end at a wall; no clearance is asked for there.
* **(Z)** (Step 4) *The largest number of best paths across a tube of half-width `R` over a time `t`, each apart from the next, has mean at most `C(t)R^(Q_1)`, `Q_1 = 12 + 10/γ`.* Used for one fixed `t` only.
* **(loss)** *There is `c > 0`, and for each `L` a `p > 0`: with probability at least `p` all paths over a unit of time that start in a given interval of length `L` have value at most `-c`.* Used for (G), with one fixed `L`.
* **(noise)** (Lemma 1, and (3′) in a tube) *Let a place be at natural distance at least `d` from those ends of an interval `J` that are not walls. Except with probability `C exp(-cd^c)`, the values from its neighbourhood to all places within `c_1d` are the same if all noise outside of `J` is as bad as possible. On all scales.* Used twice: in the test of Lemma 1 below, and in (W), for the step to the noise of the tube only.

*The order of the proofs, so that there is no circle:* the tails (T′); (loss); (noise) on the line; (G); (W); (noise) in a tube; continuity of the kernels; (a2); (Z); (a1); then this page. *(W) is proved in [S′], too, with the price itself in place of a power. One proof is enough in a common text.*

*Next:* (T1) and (T2), proved here, and (G), quoted. In Section 3: (W) and (ii).

**(T1) Large values have exponential tails.** *Over a time `t`, let `V_(ij)` be the largest value from the `i`-th to the `j`-th interval of length `l(t)`. Then* `P( V_(ij) >= n(t)(x - |i-j|) ) <= C exp(-cx)`, `x >= 0`. *So the best value from the `i`-th interval to all places is at most `n(t)ξ`, `ξ` with exponential tails.*
*(T′) alone has only the tails `exp(-cx^c)`. Lemma 2 needs exponential moments, so this has to be said.*
*Proof.* Let `k = |i-j|`. In the picture of [P33] a large value is a low `W`, and `W^y` lies above every row that starts below its wedge. Take the equilibrium row `f` of slope `w`, `|w-u| = 2a_t`, on the side that belongs to the sign of `j-i`. Then `W^y_t(x) >= f_t(x) - f_0(y)` for all `y` and `x` at once.
*In the mean* the right side exceeds the line of slope `u` by at least `2a_t(k-1)l(t) - 2a_ttμ_u(2a_t) >= (2k-C)n(t)`. So if `V_(ij) >= n(t)(x-k)`, then `f_t(x) - f_0(y)` is below its mean by at least `(k+x-C)n(t)`, for some `y` and `x` in the two intervals. There are two parts.
*In space.* The characteristic line of slope `w` through `x` starts at a distance of at most `(k+C)l(t)` from `y`, since `t|v'(w)-V| <= tμ_u(2a_t) <= Cl(t)`. So the increments of `f_0` and `f_t` that count are over at most `(k+C)l(t)` places, and `l(t) = n(t)²`. They are off by a third of this with probability at most `C exp(-c(k+x)²/(k+C)) <= C exp(-c'(k+x))`. *This is why the tilt is `2a_t`: with `a_t` there would be no `k` in the numerator, and for large `k` no exponential tail.*
*In time.* By [T], part 1, for the slope `w` with the tilt `a_t`, the height along this line is off by more than `r >= Cn(t)` with probability at most `A exp(-αra_t) = A exp(-αr/n(t))`. *The condition there is `ta_tω(a_t) <= r`.* [T] is used with **its** number `m` equal to 2. For `ω(a)` take the largest of `(a/δ_0)²` and all `s^(-2)μ_w(sa)`, `s >= 1`; here `δ_0` is the `δ` of [T]. As `μ_w(sa_t) <= μ_u((s+2)a_t) <= C(s+2)^m μ_u(a_t)`, `m < 2`, and `μ_u(a_t) >= ca_t^m`, we get `ω(a_t) <= Cμ_u(a_t)`. *(For `(s+2)a_t > a_u` the term is at most `Ca_t²`.)* ∎

**(T2)** *Between places at a distance of at most `l(t)` the value is at least `-n(t)ξ'`, and the best path stays within `l(t)ξ''` of them; `ξ'`, `ξ''` have tails `C exp(-cM^c)`.* This is (T′), with (2) of [P2] for the detour.

**(G) Gain.** *There are `c > 0`, `C` with: for some `|z| <= C`, `P( K(0,0;z,1) >= c ) >= c`, for all of `𝓛`.*
*Quoted; its proof is not in this repository.*

## 3. Connections
**(W)** *In a tube of half-width `R >= 1`, over a unit of time: two intervals of length 1 are given, with places at most `D >= 1` apart. Except with probability `C exp(-cM^c)`, the value inside the tube is at least `-CD^(C_W) - M` between all places of the two at once, the walls included. Here* `C_W = (1-ν)/θ`.
*For `m = γ = 1` this is `D²`, as before.*
*Proof.* *One connection,* both ends at least `c_0` from the walls. Cut the straight way into `r` equal pieces, `r` next to `C D^(1/θ) + M`. By (1) `l(1/r) >= cr^(-2ν') = cr^(θ-1)`, so `D/r <= l(1/r)`: each piece has natural displacement at most 1. Its natural distance from the wall is at least `c_0/l(1/r) >= cr^(2ν)`. So all the best paths stay in the tube, except with probability `Cr exp(-cr^c)`. The sum of `r` independent `ξ'` is at most `Cr`, with the same kind of exception. So the value is at least `-Crn(1/r) >= -Cr^(1-ν) >= -CD^(C_W) - CM^(1-ν) - C`.
*All places at once.* Grids of mesh `l(2^(-k))`, at the times `2^(-k)` from both ends. Neighbouring grid places on two such lines have natural displacement at most `C`, as `l(t) <= 2l(t/2)`. There are at most `C2^k` pairs per level. Use the case of one connection with `M2^(νk/2)` for `M`: all costs together are at most `sum of n(2^(-k))(C + M2^(νk/2)) <= C + CM`. *The start,* and the step to the noise of the tube only, are as in [D0]. ∎

**(ii)** *For all `D`, `F` there is `p_0 > 0`, the same for all `R >= 1`: for `|y-z| <= D` the value inside the tube is at least `F` with probability at least `p_0`.*
*Proof.* As in [D0]. For the gain in the middle third ask for `cn(1/r)` in each of `F'/(cn(1/r))` slabs of duration `1/r`. They take the time `F'/(crn(1/r)) <= Cr^(ν'-1)`, and shift by at most `CF'l(1/r)/n(1/r) = CF'n(1/r)`. Both go to 0. ∎

**Consequences.** `h = 1/n_0` with a large whole number `n_0`; `N` is a power of `log n_0`. Let `C_Q = 2C_W + 2` and `Q = ρ^(C_Q)N`. **Always `ρ <= h^(-κ)`, `κ = θ/(2000C_Q)`.** So `Q <= Nh^(-θ/2000)`. *Surely:*
* `X >= -C(2ρ²)^(C_W) - N >= -Q`; all paths within 1 of `X` start within `Q` of `y_0` and stay there; all their pieces have values at least `-Q`. As in [D0], with (T1), (T2).
* **Such a path moves by at most `CQn(r)` in a time `r >= h`.** For by (T′) the price of this piece is at most `CQ`, and by (2) of [P2] it is at least `cn(r)·d/l(r) = cd/n(r)`, if `d >= l(r)`.

## 4. Lemma 1, with new exponents
> **Lemma 1.** *Let `J` be a given interval of time of length at least `h^η`. Except with probability `Ch^(γ_1)`, no two paths within `n(h)h^(-q')` of `X`, both best between their own places at the ends of `J`, are apart on `J`.*

**The numbers:** `e = 1/2`, `b = θ/12`, `a = θ/192`, `η = θ/768`, `q' = 1/10`.

*Proof.* The proof of [D0], with these conditions. Suppose two such paths are apart on `J`.
1. *They separate.* Slabs of duration `H = h^a`, `l_1 >= ch^(η-a)` of them. (a1) asks for `Q <= l_1n(H)`; as `n(H) >= ch^(aν')`, it is enough that `a(1-ν') - η > θ/2000`. So the paths are surely at some time at least `δ_0l(H)` from each other, and `l(H) >= ch^(2ν'a)`.
2. *A strip that only one of them uses.* During a time `h^b` each path moves by at most `CQn(h^b) <= CQh^(bν)`. This is small against `l(H)`, if `bν - 2ν'a > θ/2000`. So a strip of radius `δ_0l(H)/4` from a grid contains the second path with clearance `δ_0l(H)/8`, and the first one avoids it. There are at most `CQ/(l(H)h^b)` such strips.
3. *The test.* `Y` is the best value of paths that avoid the strip, with the noise outside of it only; for the first path this is its true value up to `o(1)`, by (noise). (a2) with `s = h^e`, `l = h^(b-e)`, `N_0 = Cl(H)/l(s)`. It asks for `n(h)h^(-q') <= n(s)/8`; as `n(h)/n(s) <= Ch^((1-e)ν)`, it is enough that `(1-e)ν > q'`. It asks for `Q <= l n(s)`: enough is `e(1-ν') - b > θ/2000`.
4. *The sum.* By (1) `N_0/l <= Ch^(e-b)·h^(-2ν'(e-a))`. Times the number of strips the probability is at most `CQh^x` with
`x = (1/2)(e - b - 2ν'(e-a)) - 2ν'a - b = eθ/2 - ν'a - 3b/2`.

| condition | room, beyond the `θ/2000` in `Q` |
|---|---|
| 1. `a(1-ν') - η` | at least `θ/768 - θ/2000 > 0`, as `ν' < 1/2` |
| 2. `bν - 2ν'a` | at least `θ/48 - θ/192 - θ/2000 > 0`, as `ν > 1/4` |
| 3. `(1-e)ν - q'` | at least `1/8 - 1/10 > 0` |
| 3. `e(1-ν') - b` | at least `1/4 - 1/24 - 1/2000 > 0` |
| 4. `x` | at least `θ/4 - θ/384 - θ/8 - θ/2000 > θ/10` |
| 2., 3. clearance `Cl(s)` small against `l(H)` | `2ν(e-a) > 0` |
| 3. `N_0/l -> 0` | `eθ - b + 2ν'a > 5θ/12` |

∎ **This is where `γ > 0` is needed.** The gain is `eθ/2`: over `h^(b-e)` slabs a path has room for `h^(b-e)` independent tries, and the strip is only `l(H)/l(s) <= Ch^(-2ν'(e-a))` bins wide, which is less because `2ν' < 1`. Near a corner (`γ -> 0`) both would be nearly equal.

## 5. The rest of the proof, place by place

| place in [D0] | what it used | now |
|---|---|---|
| Lemma 2, ordinary slabs | value in a slab at most `h^(1/3)(ξ_i - 2c|Δ_i|)`, exponential moments; `Qh^(-1/3) <= n_0` | (T1): at most `n(h)(ξ_i - |Δ_i|)`; `Q/n(h) <= CQh^(-ν') <= n_0`. Ordinary: displacement at most `Dl(h)`, value at most `Dn(h)`. All displacements together are at most `Cn_0l(h)`. The count of lists is the same |
| Lemma 3, jumps | displacement above `h^(2/3-q)` in a chosen slab has probability at most `C(number of groups)h^q` | the same with `l(h)h^(-q)`; `q = 1/(10(C_W+1))` |
| Lemma 3, transfer | values over a chosen slab at most `Nh^(1/3-2q)` in size | by (T1) and (W) at most `Nn(h)h^(-C_Wq)`. For all groups together this is below `n(h)h^(-q')/2`, as `q' = (C_W+1)q` |
| Lemma 3, exchange | "not apart", and equal noise in the gaps | no scale in it |
| Lemma 4 | changes between `h^(1/3)` and `C_3h^(1/3)` | between `n(h)` and `C_3n(h)`; (ii) and (W) in the units of one slab |
| Theorem 1, choice of `h` | `|ζ|h^(1/3)` between `1/(2C_3)` and `1/C_3` | `|ζ|n(h)` in the same range; see below |
| splitting terms | paths cross | no scale in it |
| Theorem 2 | `2k-1` equal pieces, `R' = R(2k-1)^(2/3)` | `R' = R/l(1/(2k-1)) <= (2k-1)R` |
| narrow tubes | a piece of duration `r^(3/2)` | a piece of the duration `r_0` with `l(r_0)` equal to the half-width |

*The choice of `h`.* By (1) `n(1/k)/n(1/(k+1)) <= ((k+1)/k)^(1/2) <= 2^(1/2)`. So for `|ζ| >= 2C_3` some whole number `n_0` gives `|ζ|n(1/n_0)` between `1/(2C_3)` and `1/C_3`. Then `ch^ν' <= n(h) <= 1/(C_3|ζ|)`, so `h <= (C/|ζ|)^(1/ν')`. Hence every power of `h` is a power of `1/|ζ|`, with a fixed exponent. And `ρ <= h^(-κ)` as soon as `|ζ| >= Cρ^(ν'/κ)`. ∎

## 6. Sums
Points 1 to 4 of "What follows for sums" in [D0] speak about pieces over a unit of time, *each in its own natural units*. They use Theorem 1 only, and bounds in terms of `ρ`. So they hold as they stand, with constants that are common to all of `𝓛`: for `k >= k_A` independent pieces the density of the sum is at least `c_Ak^(-1/2)` on `|s| <= Ak^(1/2)`, and at most `Ck^(-1/2)` everywhere.

## 7. What I am least sure of
1. The inputs from [S′]; one agent has read them. If the power 1/2 of `N_0/l` in (a2) had to be replaced by another one, only `b`, `a`, `η` would have to be chosen smaller.
2. (T1): that [T] may be used at the slopes `u ± 2a_t` with one set of constants. It is the argument of Lemma 3 in [P33], with the tilt `a_t` itself.
