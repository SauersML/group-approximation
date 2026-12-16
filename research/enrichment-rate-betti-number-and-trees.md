---
rg: 2
id: enrichment-rate-betti-number-and-trees
kind: claim
title: "Let b be the first L2-Betti number of an infinite group. The rate γ at which everybody can become rich by passing coins on is at least 1+2b (Lyons, Pichot, Vassout), and it is exactly 1+2b only if the group is amenable or its Cayley graph is a tree; the same holds for the growth rate, with 'subexponential growth' for 'amenable'. Two steps already show the difference"
distinct_from:
  how-fast-a-group-can-make-everybody-rich: that page defines the numbers m(r) and the rate γ and computes γ for many groups; this one compares γ with the first L2-Betti number and says when the general lower bound is attained.
---

Let `G` be an infinite group with a finite symmetric generating set `S` that does not contain 1, let `s = |S|`, let `Y` be the Cayley graph, and `B(r)` the ball of radius `r` around 1. As in `how-fast-a-group-can-make-everybody-rich` let

`m(r) = inf |F·B(r)|/|F|` over all finite non-empty `F ⊂ G`, and `γ = lim m(r)^{1/r} = sup m(r)^{1/r}`.

If every place of `G` holds one coin and may pass it on over a distance of at most `r`, then everybody can have `m(r)` coins in the end (rounded down), and not more. Let `v = lim |B(r)|^{1/r}` be the growth rate, so `γ ≤ v`, and let `b` be the first L2-Betti number of `G`. In a free group with `d` free generators `b = d - 1` and `γ = v = 2d - 1 = 1 + 2b`.

**The inequality, in one line.** `v ≥ γ ≥ m(1) ≥ 1 + 2b`, for every infinite `G` and every `S`.

The last step is a theorem of Lyons, Pichot and Vassout, and we thank them for it. It rests on a fact found by Lyons (see also Benjamini, Lyons, Peres and Schramm): the free uniform spanning forest has the expected degree `2 + 2b` at every place, whatever `S` is. And a finite forest has fewer edges than vertices. (Section 3 of their paper, arXiv:0711.0393, counts boundary edges. The form with boundary vertices, which is needed here, is in the note added in proof on p. 598 of the published version, Groups Geom. Dyn. 2 (2008), 595–617, and in the notes of Lyons's talk at MSRI, 19 September 2011; `v ≥ 1 + 2b` follows at once.)

**Theorem (when is it an equality?).** Always `s ≥ 2 + 2b`, with equality if and only if `Y` is a tree. And

`m(2) ≥ (1 + 2b)² + b(s - 2 - 2b)/s³`.

**Corollary.**

1. `γ = 1 + 2b` if and only if `G` is amenable or `Y` is a tree.
2. `v = 1 + 2b` if and only if `G` has subexponential growth or `Y` is a tree.

`Y` is a tree exactly if `G` is a free product of copies of `Z` and of `Z/2`, and `S` consists of one generator of each factor and the inverses. So, for a group without elements of order 2 and with `b > 0`: the rate is as small as `b` allows exactly if the group is free on these generators.

**One step is not enough.** Let `G = Z² * Z` with the natural generators. Here `b = 1`. For a large square `F` in `Z²` the set `F·B(1)` consists of `F`, its two translates in the direction of the third generator, and a few places at the edge of the square. So `m(1) = 3 = 1 + 2b`, as in the free group of rank 2. But `Y` is not a tree, so `m(2) > 9`. A square is good for one step only: two steps together give about 13 places for each place of the square, not 9. After the first step one stands at the corners of many new squares, and there is no longer a cheap way to go on. (Here `γ = v = 2 + √5 = 4.236...`.) The groups with `m(1) = 1 + 2b` are described in `one-step-equality-bridges-and-amenable-islands`.

**Why it is so.** Let `b > 0`, and suppose that a set `F` hardly grows more than it must, in two steps. Then the number of new places is at least `2b|F|`, and the random forest wastes only a small part of them: on average, almost every new place of the first step hangs on the old ones by exactly one edge of the forest. But any two edges at a place are together in the forest with a probability of at least `1/s²`. So almost every new place has only *one* edge of `Y` that leads back, and all its other `s - 1` edges lead on, to places that again have only one edge back. So the second step multiplies the number of new places by `s - 1`. It should multiply it by `1 + 2b`. So `s = 2 + 2b`: the forest has as many edges as `Y`, and `Y` itself is a forest.

**Neighbours.** For torsion-free groups in which every non-trivial element of `ZG` acts without kernel on `ℓ²(G)` Peterson and Thom (arXiv:0708.4327, Corollaries 4.7 and 4.8) proved more than `v ≥ 1 + 2b`: every finite generating set contains `⌈b⌉ + 1` elements that freely generate a free group, so `v ≥ 1 + 2⌈b⌉`. For free groups the equality case is known: M. Koubi (*On exponential growth rates for free groups*, Publ. Mat. 42 (1998), 499–507) proved that for `d ≥ 2` a finite generating set of `F_d` has `v = 2d - 1` only if it is a free basis, up to inverses. Koubi also showed that a group with `k ≥ 2` generators has `v ≤ 2k - 1`, with equality only if it is free on them. Lyons, Pichot and Vassout state the analogue `h ≤ 2k - 2` for their uniform constant `h`, with equality only for the free group `F_k` (`k ≥ 2`). Fujiwara, Kim and Tanaka (arXiv:2607.17444) determine the second and third smallest values of `v` for `F_d`. For a closed orientable surface of genus `g ≥ 2` they prove `v > 4g - 1 - 2/(2g-1)` for every `S`, where `1 + 2b = 4g - 3`. For a torsion-free one-relator group with `k ≥ 3` generators, all of which occur in the cyclically reduced relator, they prove `v ≥ 2k - 1 - 2/(k-1)` for these generators, where `1 + 2b = 2k - 3`. We found no earlier statement of the equality case for groups that are not free (searches on 2026-12-16; MathSciNet was not used).

**Open.** The number `b(s - 2 - 2b)/s³` is certainly not the best one. For fixed `G` with `b > 0` and `S` with more and more elements it tends to 0. Is there a group with `b > 0` for which no `Y` is a tree, but `γ` comes as close to `1 + 2b` as one likes when `S` varies? For hyperbolic groups the answer is no: there `γ = v`, and among the growth rates for all `S` there is a smallest one (Fujiwara and Sela, as reported in arXiv:2607.17444); by the corollary it is larger than `1 + 2b` if no `Y` is a tree. The answer is also no for all groups that satisfy the strong Atiyah conjecture and have a bound for the orders of their finite subgroups (`growth-rates-jump-also-with-torsion`), and for torsion-free groups of this kind the sharp bound for `v` is known (`matroid-of-generators-and-sharp-gaps`).
