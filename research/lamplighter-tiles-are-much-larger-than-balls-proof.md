---
rg: 2
id: lamplighter-tiles-are-much-larger-than-balls-proof
kind: route
title: The centres of a tiling are a code, so Plotkin's bound applies; a greedy linear code gives a tile
target: lamplighter-tiles-are-much-larger-than-balls
requires:
  - tiles-of-bounded-size-in-rooted-tree-groups
---

An element of `L` is a pair `(σ, k)`: a finite set `σ ⊂ Z` of lamps that are on, and the position `k ∈ Z` of the walker. The lamp group `A` consists of the elements `(σ, 0)`; it is a vector space over `F_2`, with symmetric difference as addition. The length of `(σ, k)` is `|σ|` plus the length of a shortest walk from 0 to `k` that visits all points of `σ`. A tile is a finite set `T` with `L = ⊔_{d ∈ D} Td`; passing to inverses gives the same sizes for translates on the other side, since `B(n)^{-1} = B(n)`.

## Step 1. The ball

Let `[−a, b]` be the smallest interval that contains `0`, `k` and `σ`, and `w = a + b + 1`. The walk has at least `a + b` steps, so the length is at least `w − 1 + |σ|`. For given `w` there are `w` choices of `(a, b)` and at most `w` of `k`. In `B(n)` we have `w + |σ| ≤ n + 1`. So

    |B(n)| ≤ (n+1)^2 Σ_{K ≤ n+1} Σ_{w+s=K} C(w, s) ≤ (n+1)^2 Σ_{K ≤ n+1} φ^K ≤ (n+1)^2 φ^{n+3},

because the inner sum is a Fibonacci number: it is 1 for `K = 0` and `K = 1`, each is the sum of the two before it, so it is at most `φ^K`; and `1/(φ − 1) = φ`.

## Step 2. The lower bound

Let `B(n) ⊆ T` and `L = ⊔_{d ∈ D} Td`. For `d ≠ d'` in `D` the sets `B(n)d` and `B(n)d'` are disjoint. Every element of `B(2n)` is `x^{-1}y` with `x, y ∈ B(n)`. So

    (1)   d d'^{-1} ∉ B(2n)   for all d ≠ d' in D.

Let `w = ⌊4n/5⌋ + 1`, and let `W ≤ A` be the group of all `(σ, 0)` with `σ ⊆ {0, …, w−1}`. It has `2^w` elements. An element of `W` with `s` lamps has length at most `2(w−1) + s`. So by (1), if `d ≠ d'` lie in the same coset `Wg`, then `dd'^{-1} ∈ W` has at least

    δ = 2n − 2(w − 1) + 1

lamps. So `D ∩ Wg` corresponds to a set of 0-1-words of length `w`, any two of which differ in at least `δ` places. Since `w ≤ 4n/5 + 1`, we have `2δ − w = 4n + 6 − 5w ≥ 1`.

*Plotkin's bound.* Let `M ≥ 2` words of length `w` differ pairwise in at least `δ` places. The sum of the distances of all pairs is at least `δM(M−1)/2`. Each place contributes at most `M^2/4` to it. So `δ(M−1) ≤ wM/2`, and `M ≤ 2δ/(2δ − w) ≤ 2δ`.

As `w > 4n/5`, we have `w − 1 ≥ (4n − 4)/5` and `δ ≤ 2n − (8n − 8)/5 + 1 = 2n/5 + 13/5`. So

    |D ∩ Wg| ≤ max(1, 2δ) ≤ 4n/5 + 26/5 ≤ n + 6   for every g.

`L` is amenable; let `μ` be a left-invariant mean on the bounded functions on `L`. The sets `tD`, `t ∈ T`, partition `L`, so `|T| μ(1_D) = 1`. The average of the functions `g ↦ 1_D(ug)`, `u ∈ W`, is `|D ∩ Wg|/2^w ≤ (n+6)/2^w`. So `1/|T| = μ(1_D) ≤ (n+6)/2^w`, and `|T| ≥ 2^w/(n+6) ≥ 2^{4n/5}/(n+6)`.

Only (1) and `|T| μ(1_D) ≤ 1` were used, so the same bound holds for packings: if the sets `B(n)d`, `d ∈ D`, are disjoint, then `|B(n)| μ(1_D) ≤ |B(n)|(n+6)/2^{4n/5}`, which tends to 0 exponentially.

## Step 3. The upper bound

*Greedy subspace.* Let `V` be a finite vector space over `F_p` and `S ⊆ V∖{0}`. Let `U` be a maximal subspace with `U ∩ S = ∅`. For every `v ∉ U` the space `U + F_p v` meets `S`. So every line of `V/U` contains the image of an element of `S`. For `p = 2` a line has one nonzero vector, and `|V/U| ≤ 1 + |S|`.

Let `N = 2n + 1` and let `Q = F_2^N ⋊ Z/N` be the finite lamplighter group on a circle, a quotient of `L`. The ball `B(n)` maps injectively to `Q`: if `x, y ∈ B(n)` have the same image, their positions differ by at most `2n < N` and are equal, and their lamps lie in `[−n, n]`, whose points are different modulo `N`.

Let `S` be the image of `(B(2n) ∩ A)∖{1}` in `V = F_2^N`. It does not contain 0: an element of `B(2n)` is `x^{-1}y` with `x, y ∈ B(n)`, and if its image is trivial, then `x = y`. Let `U` be a maximal subspace of `V` with `U ∩ S = ∅`. If `x, y ∈ B(n)` have images in the same coset `qU` in `Q`, the image of `x^{-1}y ∈ B(2n)` lies in `U ≤ V`. So the position of `x^{-1}y` is divisible by `N` and at most `2n` in absolute value, so it is 0, and `x^{-1}y ∈ B(2n) ∩ A`. As `U ∩ S = ∅`, `x^{-1}y = 1`. So `B(n)` meets every coset `qU` at most once, and there is a set `T̄` of representatives of these cosets that contains the image of `B(n)`. Then `Q = ⊔_{u ∈ U} T̄u`, so `T̄` is a tile of `Q`. By Lemma 1(b) in the proof of `tiles-of-bounded-size-in-rooted-tree-groups` it lifts to a tile `T ⊇ B(n)` of `L`, and

    |T| = |Q|/|U| = N·|V/U| ≤ (2n+1)·|B(2n) ∩ A|.

*Counting.* Let `(σ, 0) ∈ A`, let `[−a, b]` be the smallest interval that contains 0 and `σ`, and `w = a + b + 1`. The length is `2(w−1) + |σ|`. So `2w + |σ| ≤ 2n + 2` in `B(2n)`, and `w ≤ n + 1`. For given `w` there are `w` choices of `(a, b)`. The numbers `P_K = Σ_{2w+s=K} C(w, s)` satisfy `P_K = P_{K−2} + P_{K−3}` with `P_0 = 1`, `P_1 = 0`, `P_2 = 1`, so `P_K ≤ ρ^K`, since `ρ^3 = ρ + 1`. Therefore

    |B(2n) ∩ A| ≤ (n+1) Σ_{K ≤ 2n+2} ρ^K ≤ (n+1) ρ^{2n+3}/(ρ − 1) = (n+1) ρ^{2n+7},

because `ρ^4(ρ − 1) = 1`: indeed `ρ^5 − ρ^4 − 1 = (ρ^3 − ρ − 1)(ρ^2 − ρ + 1)`.

## Step 4. The by-product

Let `F` be a set of `m` vectors of a vector space over `F_p`. We may replace the space by the finite space `V` spanned by `F` (Lemma 1(a) of the page cited above). Let `S` be the set of the differences `f − f'`, `f ≠ f'`, and `U` as in Step 3. Every line of `V/U` contains the image of some pair `±(f − f')`, so there are at most `m(m−1)/2` lines, and `|V/U| ≤ 1 + (p−1)m(m−1)/2`. Different elements of `F` lie in different cosets of `U`. So `F` lies in a set of representatives of the cosets of `U`, and this is a tile with `|V/U|` elements.

## Step 5. The rate given the conjecture on codes

Let `τ = ρ^{−3}`. From `ρ^3 = ρ + 1` we get `ρ^{−2} + ρ^{−3} = 1`, so `1 − τ = ρ^{−2}`, and

    H(τ) = 3τ log_2 ρ + 2(1 − τ) log_2 ρ = (2 + τ) log_2 ρ.

In Step 2 take for `w` the largest integer with `(2 + τ)w ≤ 2n + 3`, and `δ = 2n + 3 − 2w`. Then `δ ≥ τw` and `(2 + τ)w = 2n + O(1)`. The argument there gives `|T| ≥ 2^w/M`, where `M` is the largest number of words of length `w` that differ pairwise in at least `δ` places. If `M ≤ 2^{w(1−H(τ)) + o(w)}`, then `|T| ≥ 2^{wH(τ) − o(w)} = ρ^{(2+τ)w − o(w)} = ρ^{2n − o(n)}`. With Step 3 this gives `t(n)^{1/n} → ρ^2`. ∎
