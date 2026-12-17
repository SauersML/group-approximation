---
rg: 2
id: convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated
kind: claim
title: "In a convex region with one convex hole, two co-adapted reflected Brownian motions can avoid each other for ever only if the region has a rotation symmetry; so the disc with an eccentric round hole has no shy coupling (Benjamini, Burdzy and Chen, open problem 4.5(i), 2007)"
---

**Status.** A written proof exists; nobody but its author has read it. The text is [the draft](artifacts/drafts-1217/convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated-draft.md).

**In plain words.** A point wanders at random in a ring-shaped room and bounces off the walls. A second point does the same, and may react to the first one, but on its own it must look exactly as random. Can it always keep a fixed distance? In a round ring it can: it copies the first point, turned by half a circle. Itai Benjamini, Krzysztof Burdzy and Zhen-Qing Chen asked in 2007 what happens if the round hole is not in the middle. The draft says: then it is impossible. More generally, if the outer wall and the hole are both convex, turning the ring onto itself is the only way to avoid the first point for ever.

## Statement

Let `Ω` be a bounded convex open set in the plane, and `K` a compact convex subset of `Ω` with interior points, both with boundary of class `C^{2,α}` for some `0 < α < 1`. Let `D = Ω \ K`.

A pair `X, Y` of reflected Brownian motions in `D` is **co-adapted** if both are Markov, with the transition probabilities of reflected Brownian motion, for one common filtration. It is a **shy coupling** if for some `ε > 0`, with positive probability, `|X_t - Y_t| ≥ ε` for all `t ≥ 0`.

**Theorem.** `D` has a co-adapted shy coupling if and only if there is a rotation of the plane, other than the identity, that maps `D` onto itself.

**Addition.** If a co-adapted pair is stationary and `|X_t - Y_t| ≥ ε` for all `t` almost surely, then `Y_t = S(X_t)` for all `t`, where `S` is such a rotation. `S` may be random, but it is chosen at time 0 and never changes.

**Corollary.** The domain `B((0,0),3) \ B((1,0),1)` has no co-adapted shy coupling. This is open problem 4.5(i) in I. Benjamini, K. Burdzy, Z.-Q. Chen, *Shy couplings*, Probability Theory and Related Fields 137 (2007), 345-377, [arXiv:math/0509458](https://arxiv.org/abs/math/0509458). Their couplings are co-adapted by definition.

## Why it should be true

Let `h` be the harmonic angle round the hole: it grows by 1 on each round, and its derivative across the walls is zero. So `h(X)` and `h(Y)`, followed continuously, are martingales, and so is their difference `H`.

1. **Nobody can pass.** Suppose `H` is an integer at some moment. Then both points lie on one line `h = const`, which runs from the hole to the outer wall. Push one of them, the one nearer to the hole, with a strong drift. The other one is pushed too, in a way that the coupling decides. The direction of the drift can be chosen so that `H` does not change and the inner point moves outwards. Because both walls are convex, `|∇h|` falls along the line from the hole to the outer wall. This makes the inner point gain on the outer one, whatever the coupling does. So they come as close as we like, with positive probability. (Girsanov's theorem turns the drift into a positive probability.)
2. **So `H` stays between two integers** if the pair is shy. A bounded martingale converges, and in a stationary pair this forces `H` to be constant.
3. **Constant `H` means `|∇h(X)| = |∇h(Y)|`.** Since `|∇h|` is strictly monotone on each line, `Y` is then a function of `X`, and the maximum principle shows that this function is a rotation.

The idea of a pursuit with Girsanov's theorem is that of M. Bramson, K. Burdzy and W. Kendall, *Shy couplings, CAT(0) spaces, and the lion and man*, Annals of Probability 41 (2013), 744-784, [arXiv:1007.3199](https://arxiv.org/abs/1007.3199). Pursuit alone cannot be enough here, since a round ring does have a shy coupling; the martingale `H` is the second ingredient.

## What is still open

* Walls that are not convex, or not smooth. The proof uses convexity in one place only: `|∇h|` has to fall from the hole to the outer wall.
* An example with one hole that has a shy coupling but no rotation. With two holes there is one: [[shy-couplings-need-not-be-rigid]].
* Couplings without a common filtration. The theorem says nothing about them. For convex domains in dimension 3 and more see [[convex-domains-can-have-shy-couplings-that-look-ahead]].

## Attempts

* **Pursuit alone.** In a narrow ring one point can run from the other for ever in the game without noise, even if the hole is not in the middle (a calculation by hand for a round hole, not written out). So the method of the 2013 paper, used alone, cannot give the corollary.
* **Topology alone.** The ring has a self-map without a fixed point, so no fixed point theorem can exclude the coupling.

## Search for earlier answers

On 16 and 17 December 2026: web searches, GitHub code search and this repository. We found no earlier answer to problem 4.5(i). The search on arXiv itself is still to be done.
