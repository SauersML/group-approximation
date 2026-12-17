**Replaced on 2026-12-17.** The proof is now the page `synchronous-reflected-brownian-motions-exact-rate-proof`; a second AI agent has read this draft line by line, found it correct and asked for five small edits and one more sentence, for the case `Λ(D) = ∞` in (b). All are made there, not here. This draft is kept only as a record. It uses the notation of the proof page of `synchronous-reflected-brownian-motions-converge`.

# The exact rate at which synchronous reflected Brownian motions come together, for every `C^2` domain

`D` is a bounded plane domain with `C^2` boundary, `X` and `Y` are reflected Brownian motions in `D` driven by the same Brownian motion `B`, `Z = Y - X`, `Z_0 ≠ 0`, `λ = Λ(D)/(2|D|)`, which lies in `(0,∞]`.

**Theorem.**
(a) Almost surely `limsup (1/t) log|Z_t| ≤ -λ`, with `log 0 = -∞`. If `Λ(D) = ∞`, the distance decays faster than every exponential.
(b) If `Λ(D) < ∞`, then almost surely on the event that `X` and `Y` never meet, `lim (1/t) log|Z_t| = -λ`.
(c) The restriction in (b) is needed. There are convex `C^∞` domains with `Λ(D) < ∞` and starting points for which `X` and `Y` meet in finite time with positive probability.

Burdzy, Chen and Jones (2006, Theorem 1.2; "BCJ") proved the limit for all pairs of distinct points when the boundary is `C^4`, has finitely many points of zero curvature with nonzero cubic term, and takes each normal direction a bounded number of times. By (c) their conclusion fails for some starting pairs once the boundary may contain a segment; (b) is what remains true for all `C^2` domains.

## 1. Proof of (c)

Let `D` be convex and `C^∞`, with one segment `W` in its boundary, normal `e` there, and nonzero curvature outside the closure of `W`. Points `x, y` with `cos α(x,y)` near `0` have a fixed positive distance from each other, so the kernel is bounded there, and one of the two, say `x`, lies where the curvature is bounded below. Integrate over `x` first: `∫|log cos α(x,y)|dx` is bounded, uniformly in `y`. So `Λ(D) < ∞`. Start with `Y_0 = X_0 + he`, both above the middle of `W`. With positive probability `B` first moves both down to `W`, and both stay above `W` until `Y` has touched it. All pushes up to then are along `e`, so `Z` stays a multiple of `e`. When `Y` is on `W`, `X` is too or would lie below `W`; so `Z = 0` at that time.

## 2. Proof of (a)

Part 2 of the proof page gives more than it states. Let `θ < λ`. Choose `η, M, τ` with `inf_x E_x F_τ > θτ`; since `F_τ` has uniform exponential moments, `sup_x E_x exp(-δF_τ) < exp(-δθτ)` for small `δ`. So (6) there holds with `ρ = exp(-δθτ)` for `|Z_0| ≤ r`. By Theorem 1 there is almost surely an integer `i` with `|Z_{(i+m)τ}| ≤ r` for all `m ≥ 0`. For fixed `i` the expectation of `|Z_{(i+m)τ}|^δ` on the event that this held up to `m-1` is at most `ρ^m r^δ`. By Borel-Cantelli `limsup_m (1/(mτ)) log|Z_{(i+m)τ}| ≤ -θ`, and (5) fills the gaps between these times. Let `θ → λ`. ∎

## 3. Two deterministic facts

Let `ρ` be the signed distance to the boundary (positive in `D`). It is `C^2` near the boundary, `n = ∇ρ` extends the normal, and on the boundary the second derivative of `ρ` is `-ν` in the tangential and `0` in the normal direction. `C` depends only on `D`. All statements are for `|Z|` below a constant that depends only on `D`.

**The balance.** Let `X` be on the boundary. Taylor's formula gives `ρ(Y) = <Z,n(X)> - (1/2)ν(X)|Z_tan|^2 + o(|Z|^2)`. As `|Z|^2 - |Z_tan|^2 = <Z,n(X)>^2 ≤ |Z|(ρ(Y) + C|Z|^2)`, this is `<Z,n(X)> = (1+O(|Z|))ρ(Y) + (1/2)ν(X)|Z|^2 + o(|Z|^2)`. The same holds with `X` and `Y` exchanged. So

(7) `-d log|Z| = [ν(X)/2 + o(1) + (1+o(1))ρ(Y)/|Z|^2] dL^X + [ν(Y)/2 + o(1) + (1+o(1))ρ(X)/|Z|^2] dL^Y`.

The terms with `ρ(Y)` and `ρ(X)` are called the *loss*. They are never negative.

**Lemma 4.** Let `Y` be on the boundary at time `c` and not on it during `(c,u]`; let `r` be the diameter of `Y[c,u]`, at most a constant `r_1` that depends only on `D`. Then in `[c,u]`: `ρ(Y) ≤ Cr|Z|` whenever `X` is on the boundary; `L^X` grows by at most `Cr|Z|`; `|Z|` changes at most by a factor `2`; and the loss is at most `Cr^2`. The same holds with `X` and `Y` exchanged.

*Proof.* Let `ε` be the maximum of `|Z|` on `[c,u]`, and `o_t = ρ(Y_t) - ρ(X_t)`. Let `c ≤ s < t ≤ u`, `w = B_t - B_s` and `N = ∫_s^t n(X)dL^X`. Only `X` is pushed, so `Y_t = Y_s + w` and `X_t = X_s + w + N`. The gradient of `ρ` is Lipschitz, so `ρ(Y_s+w) - ρ(Y_s)` and `ρ(X_s+w) - ρ(X_s)` differ by at most `Cε|w| ≤ Cεr`. All normals involved differ by at most `C(r+ε)`, so `ρ(X_s+w+N) - ρ(X_s+w) ≥ (1/2)(L^X_t - L^X_s)`. Hence

(8) `o_t ≤ o_s + Cεr - (1/2)(L^X_t - L^X_s)`.

At `s = c`, `o_c = -ρ(X_c) ≤ 0`. So `o_t ≤ Cεr`, which is the first claim, since `o_t = ρ(Y_t)` when `X_t` is on the boundary. At the last visit `t` of `X` to the boundary in `[c,u]`, `o_t ≥ 0`, so (8) gives `L^X_u - L^X_c = L^X_t - L^X_c ≤ 2Cεr`. So `|Z|` changes by at most `2Cεr ≤ ε/2`. The loss is at most `(Cεr)(2Cεr)·C/ε^2`. ∎

So a short excursion costs at most the square of its size, and this bound contains only one of the two processes. This is the main point of the proof.

## 4. Large excursions

Let `Λ(D) < ∞`. By (a) there is a constant `γ > 0` with `|Z_t| ≤ e^{-2γt}` for all large `t`, almost surely. Put `ε_j = e^{-2γj}`, `s_j = ε_j^{1/4}`, `I_j = [j,j+1]`. Fix a small `η > 0`. For `j ≥ 1` call `I_j` *bad* if one of these happens:

* (i) an excursion of `X` that starts in `I_j`, from `x` to `y`, has `|cos α(x,y)| ≤ √s_j`;
* (ii) `X` or `Y`, in one excursion, first gets to distance `s_j` from its starting point, later, at a time in `I_j`, is within `2ε_j` of the boundary, and after that moves by `s_j` before it touches the boundary.

*Almost surely only finitely many `I_j` are bad.* For (i): from time `1` on `X` has a bounded density, so the expected number is at most `C m(√s_j)`, where `m(s)` is the integral of `K` over the pairs with `|cos α| ≤ s`. As `√s_j` is a geometric sequence, `Σ_j m(√s_j)` is finite if and only if `∬|log cos α| K` over the pairs with `|cos α| ≤ 1/2` is finite, which holds as `Λ(D) < ∞`. For (ii): the expected number of excursions that reach the distance `s_j` during `I_j` is at most `C/s_j`, and one may be under way at time `j`. After that the first time within `2ε_j` of the boundary is a stopping time, and from there the probability of moving by `s_j` before touching the boundary is at most `Cε_j/s_j`; if this does not happen the excursion ends. So the probability is at most `Cε_j/s_j^2 = Cε_j^{1/2}`.

From now on we are on the event that `X` and `Y` never meet, and at times so late that no `I_j` is bad and `|Z_t| ≤ e^{-2γt}`. Constants `C` in front of `s_j` may change.

**Lemma 5.** Let `(a,b)` be an excursion of `X` or of `Y`, of diameter greater than `η`, that starts in `I_j`. Then there is exactly one excursion of the other process that overlaps it except for pieces near both ends; call the two `(a,b)` for `X` and `(c,d)` for `Y`. The parts of the two paths between `a` and `c`, and between `b` and `d`, have diameter at most `Cs_j`. The loss at the beginning is at most `Cs_j^2`, there are no pushes in the middle, and between `min(b,d)` and `max(b,d)`

`-log|Z|` grows by at most `|log cos α(X_a,X_b)| + C√s_j`.

*Proof.* Let `(a,b)` be the excursion of `X`; the other case is the same. If `Y` is on the boundary at a time `m` in `(a,b)`, then `X_m` is within `|Z|` of the boundary. As (ii) does not happen, `X` has not yet moved by `s_j` since `a`, or it moves by less than `s_j` until `b`. So `Y` has no contact in the middle and makes one long excursion `(c,d)` there. If `c < a`, then `X_a` is on the boundary while `Y` is in this excursion, so `Y_a` is within `|Z|` of the boundary; `Y` moves by more than `s_j` after `a`, so by (ii) it moved by less than `s_j` between `c` and `a`. The end is treated in the same way. This is the statement on the diameters.

*Beginning.* The pushes there are those of `X` in `[c,a]`, if `c < a`, or of `Y` in `[a,c]`, if `a < c`. Lemma 4 with `r ≤ Cs_j` bounds the loss by `Cs_j^2`. It also shows that at the later of the two times one process is on the boundary and the other at distance at most `Cs_j|Z|` from it. So `|<Z,n(X_a)>| ≤ Cs_j|Z|`: from here to `min(b,d)` the constant vector `Z` is tangent at `X_a` up to an angle `Cs_j`.

*End.* Let `b ≤ d`; the other case is the same. In `[b,d]` only `X` is pushed. Let `e' = n(X_b)` and let `P` be the growth of `L^X` up to a time `t` in `[b,d]`. All normals met are within `Cs_j` of `e'`. So `<Z,e'>` falls by at least `P/2`; at the last contact of `X` it is at least `-Cs_j|Z|`; and `|Z_t| ≤ |Z_b| + P`. Together `P ≤ C|Z_b|`. The component of `Z` orthogonal to `e'` changes by at most `Cs_jP`. So, as `|cos α(X_a,X_b)| > √s_j`,

`|Z_t| ≥ |Z_b|(|cos α(X_a,X_b)| - Cs_j) ≥ |Z_b| |cos α(X_a,X_b)| (1 - C√s_j)`. ∎

## 5. Proof of (b)

By (a) only the lower bound is left. Integrate (7) from a late time `t_0` to `t`. A push of `X` happens while `Y` is on the boundary (no loss), or in an excursion of `Y` of diameter at most `η` (loss at most `C` times the square of the diameter, by Lemma 4), or in one of diameter greater than `η` (Lemma 5). The same holds for the pushes of `Y`. The pushes in the end parts of Lemma 5 are bounded there as a whole, with their curvature terms; what they would add to the curvature integrals is at most `C|Z|` each, and is summable. So

`-log|Z_t| ≤ -log|Z_{t_0}| + (1/2)∫ν(X)dL^X + (1/2)∫ν(Y)dL^Y + o(1)(L^X_t + L^Y_t) + C(Q_X(t) + Q_Y(t)) + Σ(|log cos α(X_a,X_b)| + C√s_j) + C`,

where `Q_X(t)` is the sum of the squared diameters of all excursions of `X` up to `t` of diameter at most `η`, `Q_Y(t)` the same for `Y`, and the last sum is over the excursions of `X` of diameter at least `η/2` that start before `t`.

Each term is an additive functional of one single reflected Brownian motion. So the ergodic theorem applies, from every starting point, because the law of `X_1` has a density. The curvature terms give `(1/(2|D|))∫ν dx` after division by `t`. The rate of excursions of diameter at least `r` is at most `C/r` per unit of local time, so `Q_X(t)/t` and `Q_Y(t)/t` have limits at most `C∫_0^η 2r·r^{-1}dr = 2Cη`. The last sum gives at most `(1/(2|D|))∬|log cos α|K dx dy`; the terms `C√s_j` add `o(t)`, as there are `O(t)` such excursions and `s_j → 0`. So

`limsup (1/t)(-log|Z_t|) ≤ Λ(D)/(2|D|) + Cη`,

and `η` was arbitrary. ∎

## What this leaves

The proof does not say for which `C^2` domains meeting has probability zero for all pairs of distinct points; under BCJ's conditions it has.
