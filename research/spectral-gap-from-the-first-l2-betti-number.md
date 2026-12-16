---
rg: 2
id: spectral-gap-from-the-first-l2-betti-number
kind: claim
title: "Every Cayley graph of an infinite group with first L2-Betti number b has the spectral gap (sqrt(1+2b)-1)^2 at least, whatever the finite generating set is; equality holds exactly for amenable groups and for trees, the two extreme cases of Kesten. So groups with b > 0 are uniformly non-amenable in the sense of Osin"
distinct_from:
  enrichment-rate-betti-number-and-trees: that page compares b with vertex expansion and growth; this one with the bottom of the spectrum, and here the gap between trees and all other graphs does not depend on the number of generators.
  one-step-equality-bridges-and-amenable-islands: that page is about the isoperimetric constant, where more groups reach equality.
---

Let `G` be an infinite group with a finite symmetric generating set `S` that does not contain 1, let `s = |S|`, `Y` the Cayley graph, and `b` the first L2-Betti number of `G`. The Laplacian of `Y` is `Δ = s - A`, where `(Af)(g)` is the sum of `f` over the `s` neighbours of `g`. Let `λ_0(G,S)` be the bottom of the spectrum of `Δ` on `ℓ²(G)`. If `ρ` is the spectral radius of the simple random walk on `Y`, then `λ_0 = s(1 - ρ)`.

**Theorem.** For every `S`

`(√(s-1) - 1)² ≥ λ_0(G,S) ≥ (√(1+2b) - 1)²`.

The upper bound is Kesten's (1959), with equality exactly if `Y` is a tree. The lower bound does not depend on `S`. In it, equality holds exactly if `G` is amenable or `Y` is a tree. More precisely, if `b > 0`, then

`λ_0(G,S) ≥ (√(1+2b) - 1)² · (1 + (s - 2 - 2b)/(4(1+b)s))`,

where always `s ≥ 2 + 2b`, with equality only if `Y` is a tree.

**In plain words.** Let a walker cross each road at his place at rate 1, so with more roads he is faster. The probability that he is at home at time `t` is at most `e^{-λ_0 t}`. However cleverly the roads are chosen, he gets lost at least at the rate `(√(1+2b) - 1)²`, where `2 + 2b` is the average number of roads at a place in a certain random forest of roads, the same number for every choice of the roads. Kesten showed what the two extreme cases mean: `λ_0 = 0` for amenable groups, and the largest value for trees. The theorem says that these two are also exactly the cases in which the walker is as slow as `b` allows.

**Corollary 1 (a jump).** Let `b > 0`. If `G` is a free product of copies of `Z` and `Z/2`, then the infimum of `λ_0(G,S)` over all `S` is `(√(1+2b) - 1)²`, and it is attained exactly by the natural generating sets (those for which `Y` is a tree). For all other groups the infimum is larger, at least by the factor `1 + (n - 2 - 2b)/(4(1+b)n)`, where `n` is the smallest integer larger than `2 + 2b` (the smallest even integer larger than `2 + 2b`, if `G` has no element of order 2).

For example, let `d ≥ 2`. In the free group `F_d` the bases are the slowest of all generating sets: `λ_0(F_d,S) ≥ 2d - 2√(2d-1)`, with equality only for bases (and their inverses).

**Corollary 2 (a uniform constant).** Let `α(G,S)` be the infimum over all unit vectors `u ∈ ℓ²(G)` of `max_{x ∈ S} ‖λ(x)u - u‖`, where `λ` is the regular representation, and `α(G)` the infimum of `α(G,S)` over all finite generating sets `S` of `G`. Then

`α(G)² ≥ (√(1+2b) - 1)²/(1+b)`,

with equality for free groups `F_d`, where `α(F_d)² = 2 - 2√(2d-1)/d`, attained by a basis. The value for free groups follows already from Kesten's theorem and an argument of Shalom, see below.

A group with `α(G) > 0` is called uniformly non-amenable in the sense of Osin. Lyons, Pichot and Vassout (arXiv:0711.0393) proved that `h(G) ≥ 2b` for the infimum `h(G)` of the isoperimetric constants. They also show `α(G)² ≤ h(G)` (if there are generators of order 2, their argument gives `α(G)² ≤ 2h(G)`, which is enough here), and write that it seems to be open whether `h(G) > 0` implies `α(G) > 0`. We do not answer this. But for `b > 0` the stronger property holds.

**Corollary 3 (a bound for b).** `b ≤ √λ_0 + λ_0/2` for every `S`.

**Numbers.** For free products of cyclic groups with natural generators one can compute `λ_0`:

| group | `s` | `b` | `λ_0` | `(√(1+2b) - 1)²` |
|---|---|---|---|---|
| `F_2` | 4 | 1 | 0.5359 | 0.5359 |
| `Z * Z/2` | 3 | 1/2 | 0.1716 | 0.1716 |
| `Z/3 * Z` | 4 | 2/3 | 0.3524 | 0.2783 |
| `Z/3 * Z/3` | 4 | 1/3 | 0.1716 | 0.0847 |
| `Z/2 * Z/3` | 3 | 1/6 | 0.0346 | 0.0239 |

**Why it is so.** The free uniform spanning forest is a random forest in `Y` with `2 + 2b` edges at each place on average, whatever `S` is. A wave on `Y` needs at least the energy that it needs on the forest. For a fixed wave take the average of this energy over all the random forests. This average behaves as if the forest was a regular tree of degree `2 + 2b`, also if `2 + 2b` is not an integer, because all that the proof for trees needs is that a finite part of a forest has fewer edges than vertices. (Without the forest this is the usual proof of Mohar's form of Cheeger's inequality. The new point is to give each edge its probability to be in the forest as a weight.) And for a regular tree of degree `D` the bottom of the spectrum is `D - 2√(D-1) = (√(D-1) - 1)²`.

**What is known.** Together with Mohar's form of Cheeger's inequality the bound `h ≥ 2b` gives `λ_0 ≥ s - √(s² - 4b²)`. This is an equality for the same graphs, but for a fixed group it tends to 0 when `s` grows. Uniform bounds for `α` were known for non-elementary hyperbolic groups (Shalom in the residually finite case, Osin), free Burnside groups of large odd exponent (Osin), non-amenable finitely generated linear groups (Breuillard and Gelander) and Golod-Shafarevich groups (Ershov and Jaikin-Zapirain, Appendix A of arXiv:0908.3734, where the same question for the Følner constant with vertex boundary is also called open).

For torsion-free groups with the condition (⋆) of Peterson and Thom (every non-trivial element of `ZG` acts without kernel on `ℓ²(G)`; this follows from the Atiyah conjecture) the lower bound and Corollary 2 follow quickly from known results, even with `k = ⌈b⌉` in place of `b`: by their Freiheitssatz (arXiv:0708.4327, Corollary 4.7) every finite generating set contains `k + 1` elements that freely generate a free group; the other generators only add energy, `ℓ²(G)` is a multiple of the regular representation of this free group, and Kesten's theorem applies. For free groups it is enough that `S` contains `d` elements that are independent in `Q^d`; this argument is in Shalom (Ann. Inst. Fourier 50 (2000), proof of Theorem 8.4). What we did not find in the literature is the bound for all infinite groups, with torsion or without (⋆), the cases of equality, and the jump (searches on 2026-12-16; MathSciNet was not used).

**Open.** Is there a similar jump for growth: if `b > 0` and `G` is not a free product of copies of `Z` and `Z/2`, is the infimum of the growth rates over all `S` larger than `1 + 2b`? For groups that satisfy the strong Atiyah conjecture and have a bound for the orders of their finite subgroups it is (`growth-rates-jump-also-with-torsion`, `matroid-of-generators-and-sharp-gaps`). And let `λ_0(G)` be the infimum of `λ_0(G,S)` over all `S`. Then `α(G)²/2 ≤ λ_0(G) ≤ h(G)`. So `λ_0(G) > 0` lies between Osin's property `α(G) > 0` and `h(G) > 0`. Is it equivalent to one of them, or to both?
