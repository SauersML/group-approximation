---
rg: 2
id: no-set-of-bridges-is-best-for-all-rules
kind: claim
title: On an infinite network no arrangement of bridges is best for all walking rules at once, but some arrangements are as near to it as one likes
distinct_from:
  adding-bridges-makes-every-infinite-graph-fast: that is about the simple random walk, for which one arrangement of bridges is exactly the best; this is about all rules at once, where this is impossible.
  rings-and-sheets-glued-at-random-converge-strongly: that is about finite rings with random bridges and rests on a preprint; this is about one infinite group with constructed bridges, and the proof is self-contained.
artifacts:
  - research/artifacts/bridges/two-round-trips.svg
---

**In plain words.** Take an endless line and give each place one bridge to another place. For the simple random walk one can build the bridges such that the walker gets lost as quickly as on a tree (`adding-bridges-makes-every-infinite-graph-fast`). Is there an arrangement that does this for *all* walking rules at once? A rule may be a longer recipe such as "three steps to the right, over the bridge, five steps to the left". The answer is no, for a simple reason: whoever knows the map around one place can write a recipe that always leads back to it. But one can choose the bridges such that all such recipes are very long. Then every rule with short recipes works almost as well as on the tree, with an explicit bound.

**Definitions.** Let `Γ` be an infinite group with a finite symmetric generating set `S`, for example `Γ = ℤ`, `S = {1, −1}`. Let `d` be the distance in its Cayley graph, `d(v, vs) = 1` for `s ∈ S ∖ {1}`. Let `B` be a perfect matching of `Γ`: every place `v ∈ Γ` has exactly one bridge, to a place `v′ ≠ v`. Let `L = Γ * ⟨β⟩` be the free product of `Γ` and a group `⟨β⟩` with two elements. A *recipe* is an element of `L`, that is, a sequence of steps in `Γ` and of crossings `β` in turn. A walker at `v` can follow it: `v · γ = vγ` for `γ ∈ Γ`, and `v · β = v′`. The *length* `|g|` of a recipe is its word length with respect to `S ∪ {β}`.

A *rule* is a finite sum `a = Σ_g a(g) g` in the group algebra `ℂ[L]`; if the `a(g)` are positive with sum 1, it says "choose the recipe `g` with probability `a(g)` and follow it". It acts on `ℓ²(Γ)` by `(af)(v) = Σ_g a(g) f(v · g)`. Let `‖a‖_B` be the norm of this operator. On the *tree of copies*, that is, on the group `L` itself, the rule acts on `ℓ²(L)` by `(af)(w) = Σ_g a(g) f(wg)`. Let `‖a‖_L` be the norm there.

A *round trip* is a cyclic way over bridges without turning back: a sequence `(b_1, …, b_t)` of places, `t ≥ 1`, with `b_{i+1} ≠ b_i′` for `i = 1, …, t`, where `b_{t+1} = b_1`. (Go over the bridge from `b_i` to `b_i′`, then on foot to `b_{i+1}`.) Its *length* is `Σ_i (1 + d(b_i′, b_{i+1}))`. Let `N_B(m)` be the number of round trips of length at most `m`, and `r(B) = limsup (1/m) log N_B(m)`. Both can be infinite, for example for the bridges `{2n, 2n + 1}` on the line; then part 2 says nothing.

## Statement

**1. (Never all rules.)** For every perfect matching `B` there is a rule `a = (h_1 + h_1⁻¹ + h_2 + h_2⁻¹)/4` with `‖a‖_B = 1` and `‖a‖_L = √3/2`.

**2. (Few round trips are enough.)** Let `a ∈ ℂ[L]`, and let all recipes in `a` have length at most `R`. Then

`‖a‖_B ≤ e^{R · r(B)} · ‖a‖_L`.

**3. (As near as one likes.)** For every `η > 0` there is a perfect matching `B` with `r(B) ≤ η` in which every round trip is longer than `1/η`. For instance, for `Γ = ℤ` the following is enough: number the bridges as `{x_1, y_1}, {x_2, y_2}, …` such that `y_k` has distance at least `(5k + 2)/η` from `x_1, …, x_k, y_1, …, y_{k−1}`, and suppose that every integer is an end of exactly one of them.

**4. (Consequence.)** There are perfect matchings `B_1, B_2, …` of `Γ` such that `‖a‖_{B_j} → ‖a‖_L` for every `a ∈ ℂ[L]`. But `r(B) > 0` for every single one.

![Left: a line with two bridges and two round trips from the same place. Right: on the tree of copies the same two recipes lead away](artifacts/bridges/two-round-trips.svg)

## What this says

- **One rule is another matter.** For the simple random walk the best value is reached exactly (`adding-bridges-makes-every-infinite-graph-fast`). Part 1 says that this cannot be so for all rules at once: the bad rule depends on the map of the bridges.
- **The bad rule has to be long.** By part 2 a rule whose recipes have length at most `R` can lose at most the factor `e^{R r(B)}`. So one number, `r(B)`, bounds the loss for all rules together.
- **Finite and infinite.** For finite rings with a random bridge at each place, ga-reduced showed that the norms of all rules converge to those on the tree when the rings grow (`rings-and-sheets-glued-at-random-converge-strongly`). Part 4 is the counterpart for a fixed infinite group. A single infinite network never reaches the limit.

**Idea of part 1.** Go from a place to one of the ends of a bridge, over the bridge and back on foot. Do the same with a second bridge. Both recipes lead from this place back to it. In the tree of copies they lead away, and they have no relation with each other.

**Idea of part 2.** The rule, applied many times, brings the walker back to the start only along a round trip, with a way to it and the same way back. On the tree of copies this is a way from one end of the "same way" to the other. Cut it at the first bridge of the round trip. The two halves are then vectors in `ℓ²`, and by the inequality of Cauchy and Schwarz the sum over all ways to a *fixed* round trip is not essentially larger than on the tree. So only the number of round trips counts.

## What was known

That a coset representation `ℓ²(L/H)` is weakly contained in the regular representation exactly if `H` is amenable is well known. Here `H` is the group of all recipes that lead from a place back to it. It is a free group of infinite rank, so part 1 is a special case. The proof of part 2 is a variant of the inequality of U. Haagerup for free groups, which says that norms on a tree are controlled by lengths; for free products such inequalities are due to P. Jolissaint and others (cited from memory). For finite permutation representations convergence of all norms is called strong convergence; see the surveys of R. van Handel, [arXiv 2510.12520](https://arxiv.org/abs/2510.12520), and M. Magee, [arXiv 2503.21619](https://arxiv.org/abs/2503.21619). We found no earlier statement of parts 2, 3 and 4 (this graph and two web searches, 2026-12-16; short searches, seen in search results only).

## Questions

1. Is there for each *finite* list of rules with positive coefficients one matching that is exactly the best for all of them?
2. Let `r₀` be the supremum of all numbers `r` such that `r(B) ≤ r` implies `‖P‖_B = ‖P‖_L` for the simple random walk `P` on the line with bridges. By the formula of Grigorchuk and Northshield for closed paths without backtracking `r₀ ≥ (log 2)/2` (a remark, not part of the reading). Is this the exact value?
