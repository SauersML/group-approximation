---
rg: 2
id: one-visible-ring-bounds-a-blocked-card-proof
kind: route
title: "Until the first blocker comes, both ends of the link stay free, so the branches around it are independent, and on each other link the first ring decides"
target: one-visible-ring-bounds-how-fast-a-blocked-card-spreads
requires: [a-short-window-bounds-how-fast-a-blocked-card-spreads]
---

**Setting.** Notation of the claim. [W] is `a-short-window-bounds-how-fast-a-blocked-card-spreads`. There `p` has height 0, `c` is a child of `p`, both are free at time 0, `𝓗(x) = D^{height of x}`, and `X_p`, `X_c` are the places of what lay at `p` and `c`. We call them the *card of `p`* and the *card of `c`*. Their paths depend on the rings only, not on what is free, and each is a simple random walk with rate `r` on every link. `A(l) = l+1-e^{-l}` and `B(l) = l-1+e^l` grow with `l`. Let `L = log D`.

The *outer links* are the `2D` links that join `p` or `c` to another place: one up from `p` (kind 1), `D` down from `c` (kind 2), `D-1` down from `p` (kind 3). `w_ℓ` is the outer end of `ℓ`. Let `σ` be the time of the first *visible* ring: an outer link rings and its outer place is blocked. Before `σ` the places `p` and `c` are always free.

## 1. What has to be bounded

In [W] take `τ = S` and `l = l_k(σ)` if `σ <= S` has kind `k`, and `l = L` if `σ > S`. The `l_k` are bounded functions, chosen below. Let `x_k^*(s) ds` be the mean of `𝓗(X_p(s+))` on the event that `σ` lies in `ds` and has kind `k`, and `y_k^*` the same for the card of `c`. After `σ` the card is still a simple random walk, given everything before, and `𝓗` is harmonic. So `E[𝓗(X_p(S)); σ in ds, kind k] = x_k^* ds`. Without the event the means are 1 and `1/D`, and `A(L)-B(L)/D = (1-1/D)L`. Hence `h(u) >= (uD/d)J^*` with

    J^*  =  (1-1/D)L + sum over k of the integral of (A(l_k)-A(L)) x_k^* - (B(l_k)-B(L)) y_k^*.                     (1)

For `l_k >= L` this gets smaller if `x_k^*` is replaced by a lower and `y_k^*` by an upper bound; for `l_k <= L` the other way round. With bounds `x, y` in place, the best `l` is `log(x/y)`, because `A(l)x-B(l)y` is largest there, with the value `(x-y) log(x/y)`. We take `l_k = max(L, log(x/y))` for the kinds 1 and 2 and `l_3 = min(L, log(x/y))`. Then the integrand is `G_+` or `G_-`. These `l_k` are bounded, since the bounds below are continuous and positive on `[0,S]`. So it remains to show, for each single link of the kind,

    x_1^* >= ωx_1,   x_2^* >= ωx_2,   y_3^* >= ωy_3,   y_1^* <= ωy_1,   y_2^* <= ωy_2,   x_3^* <= ωx_3.                (2)

## 2. New contents

Fix all rings. Then all paths are fixed. Call the content of `w_ℓ` at a ring of `ℓ` *new* if it has not been at `p` or `c` before. Then it lay at time 0 in the branch behind `ℓ`. Different rings of outer links have different new contents, because the ring brings the content to `p` or `c`. So they are free with chance `u`, independently of each other. A content that is not new is free if there was no visible ring yet. Therefore, given the rings, for a ring of `ℓ_0` at time `s`,

    P(this is the first visible ring)  =  q · 1[new at this ring] · u^M,        M = number of earlier outer rings with new content.     (3)

Now look at one card and fix its path up to time `s`. The rings of a link while the card is at one of its ends are steps of the card. At all other times the links ring independently, at rate `r`. For an outer link `ℓ` let `T_ℓ` be the total time up to `s` during which the card is not at its inner end. Let `M_ℓ` be the part of `M` from `ℓ`. Given the path of the card, `M_ℓ` depends only on the rings of `ℓ` and of the branch behind it, because a content at `w_ℓ` is new exactly if it has never left this branch. So the `M_ℓ` are independent, and bounds for the single links may be multiplied.

*(a) Unused links.* Suppose the card does not use `ℓ` before `s`. Then `ℓ` rings only during `T_ℓ`. The first ring of `ℓ` has a new content. So

    e^{-qrT_ℓ}  <=  E u^{M_ℓ}  <=  V(T_ℓ),        V(T) = u+q e^{-rT}.

For the left side count all rings as new. Next, `log V(T)+qrT` does not fall in `T`, because its derivative is `qr(1-e^{-rT}/V(T)) >= 0`. As `T_ℓ <= s`, this gives `V(T_ℓ) <= β e^{-qrT_ℓ}`.

*(b) The link `ℓ_0` of the visible ring.* From below: if `ℓ_0` does not ring during `T_{ℓ_0}`, then its content at `s` is new. This has the chance `e^{-rT_{ℓ_0}} >= g e^{-qrT_{ℓ_0}}`; for `T_{ℓ_0} = 0` the factor `g` is not needed. From above: `β e^{-qrT_{ℓ_0}}` as in (a). (If the card itself is at `w_{ℓ_0}`, the chance is 0. If it has used `ℓ_0` and is elsewhere, the bound from above is the one in (c).)

*(c) Used links.* Suppose the card leaves by `ℓ`, for the first time at `t`. Then `M_ℓ >= 1`, because the first ring of `ℓ` always has a new content: before it nothing has come through `ℓ`, so what lies at `w_ℓ` has never left the branch behind `ℓ`. It does not matter what goes out at this ring, the card itself, the card that started at the other place, or something else. So either `ℓ` rang before `t`, or the content that the card meets at `t` is new. So the factor of `ℓ` is at most `u <= uc e^{-qrT_ℓ}`. From below: with chance `e^{-rT'}`, where `T'` is the part of `T_ℓ` before `t`, there was no earlier ring; then the content at `t` is new and free with chance `u`; and later rings of `ℓ`, while the card is not at its ends, give a factor of at least `e^{-qr(s-t)}`.

*The common factor.* While the card is at `p` or `c`, the `D` outer links at the other place count in `sum T_ℓ`; while it is elsewhere, all `2D` do. So `exp(-qr sum T_ℓ) = e^{-2Dqrs} e^{qrD·(time at p or c)}`. The walk stays at `p` or `c` without a ring with rate `(D+1)r`. Together: after the factor `ω = q r e^{-2Dqrs}` is taken out, the card at `p` or `c` has the weight `e^{-(uD+1)rt}` for staying during `t`, and the weight `r` for the swap of `p` and `c`; elsewhere it is the simple random walk.

*The ring itself.* At the visible ring a card at the inner end moves over the link, all others stay. So `𝓗` after the ring is

| card at | kind 1 | kind 2 | kind 3 |
|---|---|---|---|
| `p` | `D` | 1 | `1/D` |
| `c` | `1/D` | `1/D²` | `1/D` |
| elsewhere | unchanged | unchanged | unchanged |

## 3. Bounds from below

*The card has never been outside.* Its weight is `a` at the place where it started and `b` at the other one. The part without any swap is `λe^{-rs}`. By (b) the factor `g` is enough, and it is not needed for kind 1 if the card of `p` has not moved. With the table this gives the first terms of `x_1, x_2, y_3`; in `y_3` the sum is `g(a+b)/D = gλ/D`.

*The card is outside.* Take only paths that leave once, at time `t`, by a link `ℓ_1 ≠ ℓ_0`, and are not back at time `s`. Let `w` be the outer place and `o` the place it left from. A return within `s-t` has a chance of at most `r(s-t)`, since only one link leads back. As `𝓗` is harmonic,

    E[𝓗(X(s)); not back]  >=  𝓗(w) - r(s-t) 𝓗(o).

* *Card of `p`, no swap before `t`.* Weight `u r e^{-(uD+1)rt} g`: `u` is exact here, because `ℓ_1` cannot have rung before. For kind 2 the way up is open (`𝓗(w) = D`), and for kinds 1 and 2 the `D-1` other ways down (`𝓗(w) = 1/D`). For kind 1 the way up is `ℓ_0`. The integral over `t` gives `u r g(DE_0-E')` and `e`. A negative value may be replaced by 0.
* *Card of `c`, kind 3, no swap.* `D` ways down with `𝓗(w) = 1/D²` and `𝓗(c) = 1/D`: together `u r g(E_0/D-E')`.
* *Card of `c`, kind 3, one swap at some time `t_1 < t`, then up from `p`.* The swap gives `rt`. By (c) the factor of `ℓ_1` is at least `u e^{-rt_1} >= u g e^{-qrt_1}`, and `ℓ_0` gives another `g`. Together `u r² g²(DE_1-E'')`.

These are the bounds `x_1, x_2, y_3`.

## 4. Bounds from above

By (a), (b) and (c) the weights are at most those of section 2 with the following changes: the factor `β^{2D}` for all links together (`β >= 1`); a first exit by a link has at most the weight `uc r`; each later exit by any link has at most the weight `r`, since `uc <= 1`. (Indeed `u = 1-q <= e^{-q}` and `rs <= 1`.)

*Back at `p` or `c`.* Let `Q(t)` be the weight of being at `p` or `c` at time `t` after having been outside, and `F(t)` the part of it at the other place than the start. We leave out the decay. A card outside comes back only from an outer place next to `p` or `c`, at rate `r`, and the weight there is at most what has left so far. A card that was never outside has at most the weight 1, and at most `rt` at the other place. A swap does not change `Q`. Let `c` be taken at time `s`, `K = uDcr²` and `n² = Dr²`. Then for `t <= s`

    Q'(t)  <=  r ∫_0^t (ucDr + DrQ) = Kt + n² ∫_0^t Q,         F'(t)  <=  r ∫_0^t (ucDr·rt' + DrF(t')) dt' + rQ(t).

* `f = (K/n²)(cosh(nt)-1)` solves the first line with equality and `f(0) = 0`. So `Q <= f` and `Q' <= f' = K sinh(nt)/n`. As `K/n² = uc`, we get `Q(s) <= R`.
* The second line, with `F(0) = 0`, is the integrated form of `F'' <= Krt+rQ'+n²F`, and `t <= sinh(nt)/n`. So `F` is at most the solution of `f'' = 2rK sinh(nt)/n + n²f` with `f(0) = f'(0) = 0`. This is `f = (rK/n²)(t cosh(nt) - sinh(nt)/n)`. So `F(s) <= R'`.

*Outside.* The mean of `𝓗` of a card outside, before it comes back, is at most `𝓗` at the place where it went out. One exit from `p` by all links together carries `r(D+(D-1)/D) = Y`, one from `c` carries `r D/D² = Y'`. First exits have the factor `uc`. The weights before an exit are `a` and `b`, or, after a return, at most `Q` at the start and `F` at the other place. The bounds for them, divided by `t²` and `t³`, do not fall, so their integrals over `[0,s]` are at most `sR/3` and `sR'/4`. This gives `O_p` for the card of `p` and `O_c` for the card of `c`.

With the table of section 2 we get `y_1, y_2, x_3`. ∎
