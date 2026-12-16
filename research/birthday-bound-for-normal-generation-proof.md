---
rg: 2
id: birthday-bound-for-normal-generation-proof
kind: route
title: Count the pairs of random elements that differ by a given generator modulo N, and use Chebyshev
target: birthday-bound-for-normal-generation
requires: []
---

**One generator.** Fix `a ∈ A`. Let `k = floor(K/2)`, so `k >= K/3`. For `1 <= i <= k < j <= 2k` let `E_ij` be the event

```text
r_i ∈ U,   r_j a^-1 ∈ U,   r_i N = r_j a^-1 N .
```

If some `E_ij` happens, then `r_i^-1 r_j ∈ N a = aN` because `N` is normal, so `a ∈ N⟨⟨r_1, ..., r_K⟩⟩`.

For a coset `s ∈ G/N` put `φ(s) = |U ∩ s| / |V|`. Then `Σ_s φ(s)^2 = β`. Since `Ua ⊆ V`, the event "`r_j a^-1 ∈ U ∩ s`" has probability `φ(s)`, as has
"`r_i ∈ U ∩ s`". So `P(E_ij) = β`. Two events with no common index are independent. Two different events with one common index happen together with probability
`Σ_s φ(s)^3 <= β^(3/2)`.

Let `X` be the number of pairs `(i,j)` for which `E_ij` happens. Then `E X = k^2 β` and `Var X <= k^2 β + 2 k^3 β^(3/2)`. By Chebyshev, with `κ = K β^(1/2)`,

```text
P(X = 0)  <=  1/(k^2 β) + 2/(k β^(1/2))  <=  9/κ^2 + 6/κ .
```

If `κ >= 1` this is at most `15/κ`. If `κ < 1` the bound `15/κ` exceeds `1` and there is nothing to prove.

**All generators.** Add this up over `a ∈ A`. Outside an event of probability at most `15|A|/κ`, the subgroup `N⟨⟨r_1, ..., r_K⟩⟩` contains `A`, so it is `G`.

**Random subsets.** `K` independent elements form a set of at most `K` elements. Given its size, it is a uniformly random set of that size, so it can be completed to a uniformly
random set of `K` elements, and a larger set has a larger normal closure.

**The bounds for `β`.** (1) is the Cauchy--Schwarz inequality for `φ`, which has sum `|U|/|V|` and is supported on `|UN/N|` cosets. For (2), every `n ∈ N ∩ S_2l` can be
written `n = x^-1 y` with `|x| = |y| = l`, by cutting a shortest word in the middle. Then `xN = yN`, and different `n` give different pairs.
