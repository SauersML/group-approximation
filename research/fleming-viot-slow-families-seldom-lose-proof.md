---
rg: 2
id: fleming-viot-slow-families-seldom-lose-proof
kind: route
target: fleming-viot-slow-families-seldom-lose
requires: []
title: "Proof: until the slow particle comes near an end, in every unit of fast time there is a fixed chance that all others die and are replaced by copies of it that live on"
---

This proves the lemma on the page `fleming-viot-slow-families-seldom-lose`. Notation as there. `S_y(t)` is the probability that a standard Brownian motion from `y` stays in `(0,1)` up to time `t`, and `λ = π²/2`. From every `y`,

`S_y(t) ≤ S_(1/2)(t) ≤ (4/π) e^(-λt)`,   (1)

the second step because `S_(1/2)(t) = (4/π)(e^(-λt) - e^(-9λt)/3 + e^(-25λt)/5 - …)` is an alternating series with decreasing terms.

## The idea

Follow the slow particle that starts at `z`, the *original*, until it dies. While it is well inside, its copies live long on the time scale of the fast ones. So again and again there is a good chance that all others die and each of them is replaced by a copy of the original. The chance that a fast particle is still there falls exponentially, whatever has happened before. Y. Lin and T. Lu use the same idea for the time until one family is left ([arXiv:2610.12589](https://arxiv.org/abs/2610.12589), 2026, Lemma 3.1 and (C.4)).

**Why we stop near an end.** The original could also run along an end for a long time without touching it. Then each of its copies dies almost at once, and at each of these deaths a fast particle may be the one that splits. In this way the fast group is refilled again and again, and there is no fixed chance per unit of time any more. This is the only danger. So we follow the original only until it comes near an end for the first time. The price is a constant factor.

## Proof

Measure time in units of `1/k`. In one unit a particle with clock 1 moves like a Brownian motion at time `1/k`. Let `w = 2`, and call the points at distance at most `w k^(-1/2)` from 0 or 1 *the layer*. Let `θ` be the time, in the new units, at which the original enters the layer. If it starts in the layer, or if the layer is the whole interval, there is nothing to show, see the end of the proof.

Before `θ` the original is alive. If at some time before `θ` no fast particle is left, then all later particles are slow, and the slow group has won. So

`P(the fast group wins) ≤ P(at every time before θ there is a fast particle)`.   (2)

**Deaths do not pile up before `θ`.** Suppose infinitely many deaths happened before `θ` in a finite time. At each death the original splits with probability `1/(N-1)`, so infinitely many copies of it would be born in the last unit of time before the deaths pile up. Each of them lives for at least one unit with probability at least 0.9, by point 3 below, independently of the others. (That is for `w = 2`. For `w = 1.05`, used for three particles, it is at least `1 - 2 erfc(1.05/√2) > 0.41`. Any positive number is enough here.) So infinitely many would be alive together, but there are never more than `N` particles. So before `θ` there are only finitely many deaths in every bounded time, and the state at the beginning of each window below is well defined.

**One window.** Fix the path of the original, and take a window of length 1 that ends before `θ`. Let the other `N-1` particles be anywhere at its beginning. Consider three events.

1. Each of these `N-1` particles that is fast hits an end within the window, if one follows its own path. By (1) and since its clock is at least 1 in the new units, this has probability at least `1 - (4/π) e^(-λ) > 0.99` for each.
2. At each of the first `N-1` deaths in the window, the one that splits is the original. This has probability `(N-1)^(-(N-1))`.
3. Each of the first `N-1` copies of the original that are born in the window lives for at least one unit of time. Such a copy starts at distance at least `w k^(-1/2)` from both ends, so it survives with probability at least `1 - 2 erfc(w/√2) > 0.9`.

The paths of different particles and the choices at the deaths are independent, so all three happen with probability at least

`p = (0.99 · 0.9 / (N-1))^(N-1) > 0`.

If they happen, no copy born in the window dies in it. So only the `N-1` particles from its beginning can die, each once, and each of them is replaced by a copy of the original. At the end of the window all fast ones among them are dead. No fast particle is left.

**All windows.** The bound `p` does not depend on the state at the beginning of the window, nor on the path of the original. So, given this path, a fast particle is present at all times before `θ` with probability at most `(1-p)^m`, where `m` is the largest whole number `≤ θ`. With `c = -log(1-p)` and (2)

`P(the fast group wins) ≤ E (1-p)^m ≤ (1-p)^(-1) E e^(-cθ)`.   (3)

**Back to the lifetime.** Let `φ(x) = E exp(-c k T_x)`. If `x` has distance `d` from an end, the lifetime is at most the time to reach this end, so

`φ(x) ≥ exp(-d sqrt(2ck))`.   (4)

By symmetry `φ` has the same value at the two inner ends of the layer, and by (4) it is at least `e^(-w sqrt(2c))` there. By the strong Markov property `φ(z)` is this value times `E e^(-cθ)`. So `E e^(-cθ) ≤ e^(w sqrt(2c)) φ(z)`, and with (3) the lemma follows with

`C = (1-p)^(-1) e^(w sqrt(2c))`.

If `z` lies in the layer, then `C φ(z) ≥ 1` by (4), and the lemma says nothing. If the layer is the whole interval, every `z` lies in it. ∎

## Three particles: the constants

Now `N = 3`, and the start is right after a death, before the donor is chosen, with the original at `z` and one fast particle at `y`. Time is again in units of `1/k`. Take `w = 1.05` and `c = λ/2`, so `sqrt(2c) = sqrt(λ) = 2.2214`. Let `θ` be as above and let `σ` be the time at which no fast particle is left. Let `M_j` be the supremum of `E exp(c · min(σ, θ, time of the j-th death))` over all paths of the original outside the layer and all `y`.

* With probability 1/2 the original splits. Then either the fast one dies before the copy, and `σ` is reached. Or the copy dies before the fast one, and we are again right after a death with one fast survivor.
* With probability 1/2 the fast one splits. When one of the two fast ones dies, we are again in this situation.

If `θ` comes before the next death, the exponent is smaller than at this death, and the bound below holds too. So

`M_j ≤ ½ E e^(cT_y) + ½ δ M_(j-1) + ½ E e^(c min(T_y, T'_y)) M_(j-1)`,   `δ = sup E[e^(cT̂) ; T̂ < T_y]`,

where `T'_y` is an independent copy of `T_y`, and `T̂` is the lifetime of a slow copy that is born outside the layer.

* `E e^(cT_y) ≤ E e^(cT_(1/2)) = 1/cos(sqrt(2c)/2) = 1/cos(1.1107) < 2.26`.
* `E e^(c min(T_y,T'_y)) = 1 + c ∫ S_y(t)² e^(ct) dt ≤ 1 + c ∫ S_(1/2)(t)² e^(ct) dt < 1.50`, from the series.
* By (1), `δ ≤ (4/π) E e^(-(λ-c)T̂)`. In lengths of the new units the interval has a length `L ≥ 2w`, and the copy starts at distance at least `w` from its ends. So this is at most `(4/π) cosh((L/2-w)·2.2214)/cosh((L/2)·2.2214) ≤ (4/π)/cosh(2.3325) < 0.245`.

Hence `M_j ≤ 1.13 + 0.8725 M_(j-1)` with `M_0 = 1`, so `M_j < 8.9` for all `j`. Before `θ` the deaths do not pile up, so `j → ∞` gives `E e^(c min(σ,θ)) ≤ 8.9`, and so `P(σ > θ | path of the original) ≤ 8.9 e^(-cθ)`. As before `E e^(-cθ) ≤ e^(2.3326) φ(z) < 10.4 φ(z)`, and `8.9 · 10.4 < 100`. ∎

## The bound from below

Let `N = 3`, with survivors at `z` (clock 1) and `1/2` (clock `k`). With probability 1/2 the fast one splits. If then the slow one dies before both fast ones, only fast ones are left. So the fast group wins with probability at least `½ E S_(1/2)(k T_z)²`. By the alternating series `S_(1/2)(t) ≥ (4/π)(2/3) e^(-λt) > 0.848 e^(-λt)`, and `½ · 0.848² > 0.359`. With `2λ = π²` this gives `0.359 · E exp(-π² k T_z)`.
