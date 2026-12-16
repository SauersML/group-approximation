---
rg: 2
id: finite-targets-die-after-boundedly-many-relators
kind: claim
title: "Maps from a random quotient to a fixed finite group: the exact limit law for the number of relators, and no sharp threshold"
distinct_from:
  density-random-groups-no-finite-quotients-below-exp-k: "that excludes finite quotients of growing order at positive density; this gives the exact limiting probability for a fixed finite target and a fixed number of relators, for any base group"
---

**Question.** A group `G` with random relators keeps a nontrivial map to a fixed finite group `H` for some time. When does it lose the last one?

**Setting.** `G` is a finitely generated group. For each `l` let `μ_l` be a probability measure on `G` that becomes uniform in every finite quotient of `G` as `l → ∞`. For the free group on `M >= 2` generators one may take a random reduced word of length `l` or `l+1`, each with probability `1/2`. Let `Q_(k,l)` be the quotient of `G` by `k` independent elements with law `μ_l`.

**Theorem 1 (simple quotients).** Let `𝒮` be a finite set of finite simple groups. For a prime `p` let `n_p` be the dimension of `Hom(G, Z/p)`, and for a nonabelian `S` let `n_S` be the number of normal subgroups `N` of `G` with `G/N ≅ S`. Then, as `l → ∞`,

```text
P( Q_(k,l) has no quotient in 𝒮 )  →  ∏_(Z/p ∈ 𝒮) ∏_(i=0)^(n_p - 1) (1 - p^(i-k))  ·  ∏_(S ∈ 𝒮 nonabelian) (1 - |S|^-k)^(n_S) .
```

**Theorem 2 (any finite target).** Let `H` be a finite group, and let `N_1, ..., N_s` be the maximal elements among the kernels of nontrivial maps `G → H`. Then, as `l → ∞`,

```text
P( Q_(k,l) has no nontrivial map to H )  →  Σ_(I ⊆ {1,...,s}) (-1)^|I| [G : ∩_(i∈I) N_i]^(-k) .
```

If `s >= 1` the limit is smaller than `1` for every `k`, and it tends to `1` as `k → ∞`.

**Theorem 3 (a bound for all `l`).** Let `G` be free on `M >= 2` generators, `q = 2M-1`, `l >= 3` odd, and take `K` independent uniform reduced words of length `l`. A nontrivial map to a finite group `H` survives with probability at most `|H|^M e^(-K/q)`.

**What it says about thresholds.** For a finite target the right scale is the number of relators, not a density: the threshold density is `0`. And there is no sharp threshold. For every fixed large `k` the limit as `l → ∞` lies strictly between `0` and `1`. The formula contains only the maximal kernels of maps from `G` to `H` and the indices of their intersections. The growth of `G` does not occur. (For the free group and even `l` alone, the map onto `Z/2` always survives; this is why both lengths are used.)

**What is known.** For free groups `G`, Theorem 1 is contained in the work of Liu and Wood (https://arxiv.org/abs/1708.08509, the formula for a fixed number of generators), who compute the probability of every finite quotient of this kind; that maps to a fixed finite group disappear when the number of relators tends to infinity is in their last section. Dunfield and Thurston (https://arxiv.org/abs/math/0502567) prove that the limit exists for one fixed quotient. The models differ: Liu and Wood use words of length at most `l`, Dunfield and Thurston unreduced words with pauses. The limit distribution of a random reduced word in a
finite group, with the period 1 or 2, is Theorem 5 of Wilkes, *Virtually abelian quotients of random groups* (https://arxiv.org/abs/1902.02152). For other `G` the proof is the same. No novelty is claimed. The page is here because it is the first case of the general question.
