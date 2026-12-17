---
rg: 2
id: noise-makes-the-whole-state-forget-a-local-change-proof
kind: route
title: "A state has no room to remember all the noise of the past"
target: noise-makes-the-whole-state-forget-a-local-change
requires: []
---

Setting as in `noise-makes-the-whole-state-forget-a-local-change`. `I(X;Y)` is mutual information, `H` is entropy. The products `Wv` are written so that the rule and `nu` are invariant under `v -> vg`; for `Z^d` this is `W + v`.

**The noise as separate variables.** Let `δ = |𝒜| p <= 1`. Since every letter has probability at least `p`, the new letter at `i` can be drawn as follows: with probability `δ` it is a uniform letter, independent of everything ("fresh"); otherwise it is drawn from another law that depends on the state before. Let `ω_s(i)` be the fresh letter at place `i` and time `s`, or the sign `*` if the letter there is not fresh. The `ω_s(i)` are independent of each other and of the state at any time before `s`. For a finite set `W` let `ω_s(W)` be the family of the `ω_s(i)` with `i` in `W`.

Let the automaton run with the law `nu` at all times, and let

`k(t) = I( x_t ; ω_0(W) )`, with the whole state `x_t` at time `t >= 0`.

By stationarity and invariance `k(t) = I( x_(s+t) ; ω_s(Wv) )` for all `s` and `v`. Given `x_t`, the state `x_(t+1)` is independent of `ω_0(W)`. So `k(t+1) <= k(t)`.

**Step 1: `k(0) + k(1) + ... + k(S-1) <= w^2 log|𝒜|` for every `S`.** Let `F` be a finite set of places and `k_F(t) = I( x_t on F ; ω_0(W) )`. Then `k(t)` is the supremum of the `k_F(t)` over all finite `F`, and `k_F` increases with `F`. So it is enough to prove the bound for `k_F` and every `F`.

Let `Λ` be a finite set of places, and let `V` be a maximal set of elements `v` with `Fv` in `Λ` and with pairwise disjoint sets `Wv`. Consider the variables `ω_s(Wv)` for `s = 1, ..., S` and `v` in `V`. They are independent of each other. Order them in some way. By the chain rule the sum of the informations

`I( x_S on Λ ; ω_s(Wv) | the variables before it )`

is `I( x_S on Λ ; all of them ) <= H( x_S on Λ ) <= |Λ| log|𝒜|`. If `Y` is independent of `Z`, then `I(X;Y|Z) = I(X,Z;Y) >= I(X;Y)`. So each term is at least `I( x_S on Λ ; ω_s(Wv) ) >= I( x_S on Fv ; ω_s(Wv) ) = k_F(S-s)`. Hence

`|V| ( k_F(0) + ... + k_F(S-1) ) <= |Λ| log|𝒜|`.

Since `V` is maximal, every `u` with `Fu` in `Λ` satisfies `Wu ∩ Wv ≠ {}` for some `v` in `V`, so `u` lies in `W^(-1)W v`. So `|V|` is at least the number of such `u`, divided by `|W^(-1)W| <= w^2`. Because `G` is amenable, there are finite sets `Λ` that are nearly invariant under multiplication from the left by the elements of `F`, and for these the share of these `u` in `Λ` is as close to 1 as we like. This gives the bound. If translates of `W` tile `G`, take for `V` the elements of a tiling with `Fv` in `Λ`. The tiles that meet `Λ` are at least `|Λ|/w` in number, and only a vanishing share of them has `Fv` not in `Λ`, for the same sets `Λ`. So `w` replaces `w^2`.

**Step 2.** Since `k` does not increase, `(t+1) k(t) <= w^2 log|𝒜|`.

**Step 3: overwriting is a possible value of the noise.** The event that `ω_0(i)` is the letter `h(i)` for all `i` in `W` has probability `(δ/|𝒜|)^w = p^w`. It is independent of the state at time -1, which has the law `nu`, and of the noise outside `W`. So given this event, `x_0` shows `h` on `W`, and outside `W` its letters have the same joint law as without it. This is `nu_h`. So given this event `x_t` has the law `nu_h P^t`. Without a condition `x_t` has the law `nu`. Mutual information is the mean of the relative entropy of the conditional law with respect to the law without condition, and all terms are at least 0. So

`k(t) >= p^w D( nu_h P^t | nu )`.

With Step 2 this is the theorem. Pinsker's inequality gives the statement on total variation. ∎

## Remark: a possible stronger form, not confirmed

This remark is only sketched. No second agent has read the text, and nothing uses it.

*Perhaps for every `t >= 0` the mean over `y`, with the law `nu`, of `D( (δ_y P)_h P^t | δ_y P^(t+1) )` is at most `p^(-w) w^2 log|𝒜|/(t+1)`.* Here `(δ_y P)_h` is the law one step after the state `y`, with the letters on `W` replaced by `h`. Then not even an observer who knows the whole state one step before the change can tell later that it happened. Since relative entropy is jointly convex, this would contain the theorem.

*Sketch.* Put `k'(t) = I( x_t ; ω_0(W) | x_(-1) )`. As before it does not increase. In Step 1 order the variables by time, and at each time `s` condition on everything that was drawn before `s`, also on the start and on the letters that are not fresh. Given all this, the `ω_s(Wv)` are independent of each other, and `x_S` depends on it only through `x_(s-1)`. So each term is at least `I( x_S on Fv ; ω_s(Wv) | x_(s-1) )`, and the sum of all terms is still at most `H( x_S on Λ )`. Step 2 is the same. In Step 3 the event has probability `p^w` given `x_(-1) = y`, and it turns the law of `x_0` into `(δ_y P)_h`.
