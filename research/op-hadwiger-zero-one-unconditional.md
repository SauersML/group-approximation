---
rg: 2
id: op-hadwiger-zero-one-unconditional
kind: claim
title: Hadwiger's covering bound holds in R^5 for 1-unconditional bodies whose extreme points have coordinates 0, 1 and -1, and in every R^d for the flag ones
artifacts: [research/artifacts/op-convex/zero_one_unconditional_dim5.py]
---
**Statement.** Let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior) that is invariant under all sign changes of coordinates and whose extreme points all lie in `{-1,0,1}^d`. Then the illumination number satisfies `I(K) <= 2^d` in each of these cases:

1. `d <= 5`;
2. `d` is arbitrary and `K` is *flag*: whenever `F ⊆ {1,...,d}` and `e_i + e_j in K` for all `i != j` in `F`, then `Σ_{i in F} e_i in K`.

By [[op-illumination-equals-covering]], `K` is then covered by `2^d` smaller positive homothets.

These bodies are the convex hulls of unions of coordinate cubes `[-1,1]^F`, `F` a face of a simplicial complex on the vertex set `{1,...,d}` in which every `{i}` is a face.

**Context (checked 2026-12-15).** For general 1-unconditional bodies the bound is known for `d = 3, 4` ([[op-hadwiger-unconditional-dims-3-4]]) and open for `d >= 5`. Sun–Vritsiou, https://arxiv.org/abs/2407.11331 , prove it for `d >= 5` when the projection of `K` to some coordinate hyperplane equals that of its bounding box (Theorem 2), when the same holds for all coordinate subspaces of dimension `d-2` (Proposition 3), and when no extreme point has a zero coordinate (Theorem 5). Case 1 needs none of these conditions; of the 179 complexes that occur for `d = 5`, 150 satisfy neither the first nor the second.

**Later.** [[op-hadwiger-zero-one-dim-seven]] proves the bound for `d <= 7` without a computer; [[op-hadwiger-zero-one-all-dims]] has what is known in all dimensions.

**Open here.** The same statement for non-flag bodies of this kind with `d >= 8` in general (some are covered by the theorems just quoted), and the equality case. The proof gives a sufficient condition that is a finite question about each simplicial complex on `d` vertices: `ν(Δ) <= 2^d`, with `ν` defined there. If this condition ever fails, then for a complex with the fewest vertices for which it fails all pairs of vertices are faces. (A failure would not by itself disprove the bound for `K`.)

## Attempts

These concern `ν(Δ) <= 2^d` for all complexes `Δ`. Details and notation, in particular `M(a)`, are in the note `notes/op-convex/zero-one-unconditional-open-step.md`.

1. **Induction on `d` by removing a vertex `a`.** `ν(Δ) <= 2M(a) + ν(Δ-a)`, so `M(a) <= 2^{d-2}` for one `a` would be enough. The fractional form is proved in the note, for `a` outside a largest facet. *Where it breaks:* the integral form. Removing a further vertex `u` in the same way bounds `M` by twice one term plus another; even if both terms satisfied the bound for `d-1`, the sum would be `3/2` times what is needed. *What would revive it:* a rule that treats faces with and without `u` together. As the fractional form always holds, a linear program cannot give a counterexample; one would need an argument about integers, such as vertex Turán numbers of the hypercube.
2. **Volumes.** The fractional form for `a` would follow from `|K ∩ {x_a = 1/2}| <= (1/2)|K ∩ {x_a = 0}|` (volumes of dimension `d-1`). *Where it breaks:* if `Δ` consists of all proper subsets of `[d]`, `d >= 3`, the part of `K` with nonnegative coordinates is `{x in [0,1]^d : Σx_i <= d-1}`. With `n = d-1`, the two sections of this part have volumes `1 - 2^{-n}/n! > 1/2` and `1`, for every `a`. Not needed any more.
3. **Choosing `a` by a simple rule.** In tests by linear programming, "in the fewest facets" and "in a smallest non-face" fail for some complexes, already for the fractional form. "In the fewest faces" never failed for `d <= 7` (evidence only).
4. **Keep a facet `F_0` with `d-2` elements together and move one other vertex above or below it.** *Where it breaks:* the sign vectors with that vertex above must meet every 2-dimensional subcube in the directions of `F_0`, which needs a density near `1/3` for large `d`, and `1/4` is available. *What revived it:* changing the order inside `F_0` as well; see [[op-hadwiger-zero-one-codim-two]].
