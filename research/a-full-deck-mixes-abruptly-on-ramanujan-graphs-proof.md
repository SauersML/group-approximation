---
rg: 2
id: a-full-deck-mixes-abruptly-on-ramanujan-graphs-proof
kind: route
title: "Three cases have pages of their own; for the degrees 5 to 64 one visible ring bounds what the last cards lack, the energy around a random greedy set pays for it, and three numbers per degree decide all layers"
target: a-full-deck-mixes-abruptly-on-ramanujan-graphs
requires: [a-full-deck-on-cubic-graphs-mixes-abruptly, a-full-deck-on-4-regular-graphs-mixes-abruptly, a-full-deck-mixes-abruptly-from-degree-sixty-five-on, a-full-deck-mixes-abruptly-from-degree-five-hundred-on, a-deck-with-blanks-on-random-regular-graphs-has-cutoff, a-short-window-bounds-how-fast-a-blocked-card-spreads, one-visible-ring-bounds-how-fast-a-blocked-card-spreads, a-random-greedy-set-bounds-the-energy-of-a-full-deck]
---

For `d = 3`, `d = 4` and `d >= 65` see the pages in the table of the claim. Let `5 <= d <= 64`. `λ_2 = 1 - 2 sqrt(d-1)/d` is the gap of one card up to `o(1)`, `V = 2λ_2` and `D = d-1`. *Layer `k`* consists of the shapes with `k` boxes below the first row, and `v = 1-k/N`.

Only one eigenvalue is above `2 sqrt(D)/d + o(1)`. So all but `o(N)` places have a tree around them, up to any fixed distance. This follows from a theorem of Abért, Glasner and Virág, see the proof of `a-deck-with-blanks-on-random-regular-graphs-has-cutoff`, paragraph "Ramanujan graphs". We quote:

* **[F]**, `a-deck-mixes-abruptly-from-degree-five-hundred-on-proof`, sections 1 to 3, the beginning of section 5 (which layers disappear in the second half of the time) and section 6. These parts hold for every `d >= 3` and use only the gap and these trees. The condition on negative eigenvalues there belongs to its section 4, and the numbers in the rest of its section 5 to `d >= 500`.
* **[W]**, `a-short-window-bounds-how-fast-a-blocked-card-spreads`, (a) and (b), for the speed `h(u)` of a card when a share `u` of the places is free. In (b), `𝓗` is `D` to the power of the height, and `X_p`, `X_c` are the places of the two cards that start at the ends `p` and `c` of a link.
* **[O]**, `one-visible-ring-bounds-how-fast-a-blocked-card-spreads`: `h(u) >= (uD/d) J(u)`, with an elementary `J`. *A place where one may stumble:* a card that leaves `p` or `c` through a link `ℓ` may meet the other card there, and that one is certainly free. This does no harm. The other card can only have come behind `ℓ` through `ℓ`. So `ℓ` rang before, and its first ring brought a content from behind `ℓ`, which is neither of the two cards. The factor `u` belongs to this content.
* **[E]**, `a-random-greedy-set-bounds-the-energy-of-a-full-deck`: `L >= C(v)λ_2N - o(N)` on every layer.

## 1. From one density to all smaller ones

**Lemma 1.** `h(u) >= (uD/d) J(u_1)` for `0 < u <= u_1 <= 1`.

*Proof.* Let the blockers have density `1-u`. Mark each blocker at time 0 with chance `(1-u_1)/(1-u)`, independently (for `u = u_1` all of them). The marks move with the blockers. So the marked blockers have density `1-u_1`. The paths of the two cards in [W](b) depend on the rings only. So marked blockers and cards together have the law that belongs to `u_1`, and the proof of [O] gives a bounded function `l'` of the paths of the marked blockers near `p` with

    J(u_1)  <=  E[ A(l') 𝓗(X_p) - B(l') 𝓗(X_c) ],        A(l) = l+1-e^{-l},   B(l) = l-1+e^l.                 (1)

The marks are not seen in [W](b) for the density `1-u`, but they can be averaged out. Let `env` be the paths of all blockers, not told apart. Given `env`, the marks depend only on the marks at time 0 and on the rings between two blockers, and the paths of the cards only on the rings between two free places. So `l'` and the cards are independent, given `env`. Let `a = E[𝓗(X_p)|env]`, `b = E[𝓗(X_c)|env]` and `|l'| <= m`. Then the right side of (1) is

    E[ A(l') a - B(l') b ]  <=  E Φ_m(a,b),        Φ_m(a,b) = max over |l| <= m of A(l)a - B(l)b.

The maximum is at `l = log(a/b)`, cut off at `±m`, because the derivative in `l` is `(1+e^{-l})(a-be^l)`. Now let only the blockers within distance `R` of `p` be seen, and let `a_R, b_R` be the means given their paths. The best `l` for `a_R, b_R` is a function as in [W](b), so `(uD/d) E Φ_m(a_R,b_R) <= h(u)`. For `R -> infinity` we have `a_R -> a` and `b_R -> b` in mean, and `Φ_m` is Lipschitz. So `(uD/d) E Φ_m(a,b) <= h(u)`. ∎

## 2. What the last cards lack

Take densities `0 = u_0 < u_1 < ... < u_n`. Let `f_i = (D/(dV)) max(J(u_i), ..., J(u_n))`, and let `f_nu_n > 1`. By Lemma 1

    h(u)/V  >=  f_i u      for u_{i-1} < u <= u_i.                                                             (2)

Let `ρ(u) = V min(1, f_iu)` on these intervals, and `ρ(u) = V` for `u > u_n`. Then `ρ <= h` everywhere, because `h` does not fall by [W](a). In [F], section 2, take this `ρ` in place of `min(2λ_2, u h_1)`. That section uses only that `ρ <= h`, that `ρ <= 2λ_2`, and that `ρ` hardly changes within a class of cards. The last can fail for the at most `n` classes that contain some `u_i`; if there are many classes, their share is as small as we like. So the bound at the end of [F], section 3, holds with

    θ(v)  =  integral over [v,1] of (1-ρ(u)/V) du.

The `f_i` do not grow with `i`. So `f_1` is the largest and `f_n` the smallest, and

    θ(v) <= θ_0 - v + f_1v²/2,      θ_0 = θ(0) = sum over i of the integral over [u_{i-1},u_i] of max(0,1-f_iu) du,      (3)
    θ(v) = 0   for v >= u_e = 1/f_n.

## 3. Three numbers decide all layers

As in [F], section 5, the layers `k >= ρ_0N` disappear in the second half of the time if on them `θ(v)N < L_k/λ_2 - (a fixed positive multiple of N)`, where `L_k` is a lower bound for `L` on layer `k`. By [E] we may take `L_k = C(v)λ_2N - o(N)` with

    C(v)  =  C_0 (1-v)/(1+ζv),        C_0 = Π(1-M)/(2λ_2(Λ+ΠMΓ)),        ζ = ΠΓ(1-M)/(Λ+ΠMΓ).

On these layers `v <= 1-ρ_0`. So it is enough that `C > θ` on `[0,1)`: both sides are continuous, and then the difference has a positive minimum on `[0,1-ρ_0]`. For `u_e <= v < 1` it is clear, because `θ(v) = 0 < C(v)`.

**Lemma 2.** Let `f(v) = 1 - ζθ_0 - C_0 + v(ζ-f_1/2) - v²f_1ζ/2` (a function, not one of the slopes `f_i`). If `C_0 > θ_0`, `f(0) > 0` and `f(u_e) > 0`, then `C(v) > θ(v)` for all `0 <= v <= u_e`.

*Proof.* By (3), and by multiplying out,

    (1+ζv)(C(v)-θ(v))  >=  C_0(1-v) - (1+ζv)(θ_0-v+f_1v²/2)  =  C_0-θ_0+v f(v).

As `f_1ζ >= 0`, the function `f` is concave. So it is positive between 0 and `u_e`. ∎

## 4. The numbers

**The parameters.** In [E] take `b(m_1,m_2) = max(0, (sqrt(m/(xγ))-1)/(m+1))` with `m = m_1+m_2` and `γ = m_1+(2d/D)m_2`, and `b(0,0) = 0`. In [O] take `S = 3`. The densities are `u_i = iw` with `w = 0.001` for `d = 5, 6`, `w = 0.0025` for `7 <= d <= 12` and `w = 0.01` for `d >= 13`.

| `d` | `t` | `x` | `θ_0` at most | `C_0` at least | `C_0-θ_0` at least | `f(0)` at least | `f(u_e)` at least |
|---|---|---|---|---|---|---|---|
| 5 | 0.275 | 0.0207 | 0.19216 | 0.19277 | 0.00062 | 0.720 | 0.206 |
| 6 | 0.325 | 0.0235 | 0.18886 | 0.19023 | 0.00138 | 0.703 | 0.211 |
| 7 | 0.35 | 0.0235 | 0.18646 | 0.18820 | 0.00175 | 0.683 | 0.216 |
| 8 | 0.4 | 0.0207 | 0.18445 | 0.18662 | 0.00218 | 0.653 | 0.218 |
| 9 | 0.425 | 0.0207 | 0.18275 | 0.18532 | 0.00257 | 0.638 | 0.221 |
| 10 | 0.45 | 0.0183 | 0.18127 | 0.18420 | 0.00294 | 0.610 | 0.222 |
| 11 | 0.45 | 0.0183 | 0.17996 | 0.18331 | 0.00336 | 0.597 | 0.224 |
| 12 | 0.475 | 0.0183 | 0.17876 | 0.18253 | 0.00377 | 0.587 | 0.227 |
| 13 to 19 | 0.525 | 0.0143 | 0.17794 | 0.17909 | 0.00369 | 0.495 | 0.227 |
| 20 to 35 | 0.6 | 0.00865 | 0.17204 | 0.17627 | 0.00630 | 0.320 | 0.227 |
| 36 to 64 | 0.7 | 0.00525 | 0.16385 | 0.17462 | 0.01201 | 0.112 | 0.228 |

In the rows for several degrees each column gives the worst value in the block. All conditions of Lemma 2 hold, so `C > θ` on every layer.

**How the numbers are bounded.** The program is `experiments/full-deck-one-ring/table.c`; its output `table.txt` has a line for each degree, with bounds on both sides. Each number is kept as a lower and an upper bound, and each step is rounded outwards. Besides the usual rounding rules for `+ - * /` and the square root, the only assumption is that `exp`, `log`, `sinh` and `cosh` of the computer are wrong by less than 16 units in the last place. In [O] the time `[0,3]` is cut into cells. On a cell every function of `s` in the formulas is replaced by its value at the end where it is smallest (in a lower bound) or largest (in an upper bound). This is right, because `λ, z, e^{-rs}, g, ω, a` fall in `s`, and `c, β, E_0, E_1, E', E'', R, R', O_p, O_c` grow, and `b = λ(1-z)/2` and `a-λe^{-rs} = λ(1-e^{-rs})²/2` are products of such functions. `G_+` grows with `x` and falls with `y`, and `G_-` the other way round, because both are the largest value of a linear function of `x` and `y` over the allowed `l`. The integrals `I_a, I_b, E_0, E_1, E', E''` have closed forms. In [E] put `y = 1-G_1`. The integral of `(G_1-G(t))^k` over `[0,1]` is `A(k,D)`, where

    A(k,p) = integral over [y,1] of (s-y)^k s^{-p} ds,        (p-1) A(k,p) = k A(k-1,p-1) - G_1^k      (by parts),

because `s = 1-G(t)` has `ds = -s^D dt`. It also lies between 0 and `G_1^k`. The law of the partners is then a finite sum of products. Pairs with more than 600 partners at distance 2 are not listed one by one: their total weight is bounded, and for each of them `b(m_1+(2d/D)m_2) <= sqrt(2d/(Dx))`.

## 5. The end

The layers with few cards, the rare event and the lower half are as in [F], section 6. ∎
