---
rg: 2
id: sofic-entropy-is-at-most-naive-entropy-by-shearer
kind: route
title: Count good models by their label words and apply Shearer's inequality to the translates of a finite set
target: sofic-entropy-is-at-most-naive-entropy
requires: []
---
`G` is a countable sofic group, `Σ = (ξ_n)` a sofic approximation with maps `ξ_n : G → Sym(V_n)`, and `G` acts on a standard probability space `(X, μ)` and preserves `μ`. The action need not be free or ergodic. We show `h_Σ(μ) <= h_naive(μ)`.

## 1. Definitions

We use the definition of sofic entropy in T. Meyerovitch, arXiv:1504.08137, Section 2.2, which follows T. Austin. Meyerovitch says there that it is equivalent to the definitions of Bowen and of Kerr and Li. We do not prove this again.

Let `χ = {0,1}^N` with the metric `d(a, b) = 2^{-m}`, where `m` is the first place at which `a` and `b` differ, and `d(a, a) = 0`. After passing to an isomorphic action, `X = χ^G` with the shift `(gx)_h = x_{g^{-1}h}`, and `μ` is an invariant Borel probability measure on the compact space `χ^G`.

For `x ∈ χ^V`, `ξ : G → Sym(V)` and `v ∈ V` the *pullback name* `Π_v(x) ∈ χ^G` is given by `Π_v(x)_{g^{-1}} = x_{ξ_g(v)}`. The *empirical distribution* `P_x` is the mean of the point masses at `Π_v(x)`, `v ∈ V`. For a weak-* neighbourhood `O` of `μ` let `Map(O, ξ) = {x ∈ χ^V : P_x ∈ O}`, with the metric `d^V(x, x') = (1/|V|) Σ_v d(x_v, x'_v)`. Then

`h_Σ(μ) = sup_{δ>0} inf_O limsup_n (1/|V_n|) log sep_δ(Map(O, ξ_n))`,

where `sep_δ` is the largest number of points with pairwise distances at least `δ`, and `log 0 = -∞`.

For a finite partition `α` of `X` and a finite nonempty `F ⊂ G` let `α^F` be the common refinement of the partitions `f^{-1}α`, `f ∈ F`. The naive entropy `h_naive(μ)` is the supremum of `inf_F H_μ(α^F)/|F|` over all countable partitions `α` of finite entropy. Finite partitions `α` are among them.

**Shearer's inequality.** Let `ω = (ω_u)_{u ∈ V}` be a random word with finitely many values, and let `S_1, ..., S_m ⊂ V` be such that every `u ∈ V` lies in at least `k` of them. Then `k H(ω) <= Σ_j H(ω|_{S_j})`.

## 2. The estimate

Fix `δ > 0`, a finite nonempty `F ⊂ G` and `η > 0`. Let `Q` be a finite partition of `χ` into clopen sets of diameter less than `δ`, and `q = |Q|`. Let `α` be the partition of `X` by the member of `Q` that contains `x_1` (the coordinate at the identity). Since `(fx)_1 = x_{f^{-1}}`, the member of `α^F` that contains `x` is given by the *pattern* `(Q(x_{f^{-1}}))_{f ∈ F} ∈ Q^F`. For `x = Π_v(z)` this pattern is `(Q(z_{ξ_f(v)}))_{f ∈ F}`.

The members of `α^F` are clopen. Let `O` be the set of all probability measures `ν` with `|ν(A) - μ(A)| < κ` for each of the at most `q^{|F|}` members `A` of `α^F`. This is a weak-* neighbourhood of `μ`. Choose `κ > 0` so small that every probability vector on `Q^F` whose entries differ by at most `κ` from those of `μ` on `α^F` has entropy at most `H_μ(α^F) + η`. This is possible because entropy is continuous on probability vectors of a fixed finite length.

Let `V = V_n`, `ξ = ξ_n`, and let `E ⊂ Map(O, ξ)` be a set with pairwise distances at least `δ`. We may assume that `E` is not empty. For `z ∈ E` let `w(z) = (Q(z_u))_{u ∈ V}` be its *label word*. If `w(z) = w(z')`, then `d(z_u, z'_u) < δ` for all `u`, so `d^V(z, z') < δ` and `z = z'`. So `w` is injective on `E`.

Choose `z ∈ E` at random with equal probabilities and let `ω = w(z)`. Then `H(ω) = log |E|`.

**The sets.** For `v ∈ V` let `S_v = {ξ_f(v) : f ∈ F}`. Call `v` *bad* if `ξ_f(v) = ξ_{f'}(v)` for two different `f, f' ∈ F`, and let `B` be the set of bad `v`. Then `|B| <= b_n |V_n|` with `b_n → 0`, where the sequence `b_n` depends only on `F` and `Σ`. Indeed, let `f ≠ f'` and `g = f^{-1}f'`. For all but a part of `V_n` that tends to 0 we have `ξ_{f^{-1}}(ξ_f(v)) = ξ_1(v) = v`, `ξ_{f^{-1}}(ξ_{f'}(v)) = ξ_g(v)` and `ξ_g(v) ≠ v`, and then `ξ_f(v) ≠ ξ_{f'}(v)`. (That `ξ_1(v) = v` for most `v` follows from `ξ_1(ξ_1(v)) = ξ_1(v)`, since `ξ_1` is injective.)

Let `u ∈ V`. The points `ξ_f^{-1}(u)`, `f ∈ F`, are exactly the `v` with `u ∈ S_v`. If they are all different, `u` lies in `|F|` of the sets `S_v`. If two of them are equal to the same `v`, this `v` is bad and `u ∈ S_v`. So all but at most `|F| |B|` points `u` lie in at least `|F|` of the sets. For each of the other points add the set `{u}` to the family `|F|` times. Each of these sets contributes at most `log q`. By Shearer's inequality

`|F| log |E| <= Σ_{v ∈ V} H(ω|_{S_v}) + |F|^2 |B| log q`.  (1)

**The mean of the patterns.** `H(ω|_{S_v})` is the entropy of the random pattern `(ω_{ξ_f(v)})_{f ∈ F}`. Let `p_v` be its distribution, a probability vector on `Q^F`, and let `p` be the mean of the `p_v` over `v ∈ V`. Entropy is concave, so `Σ_v H(p_v) <= |V| H(p)`. For a pattern `i ∈ Q^F` with corresponding member `A_i` of `α^F`, exchanging the two means gives

`p(i) = (1/|V|) Σ_v (1/|E|) |{z ∈ E : Q(z_{ξ_f(v)}) = i_f for all f}| = (1/|E|) Σ_{z ∈ E} P_z(A_i)`.

Every `P_z` lies in `O`, so `|p(i) - μ(A_i)| < κ`, and `H(p) <= H_μ(α^F) + η`. With (1),

`(1/|V_n|) log |E| <= (H_μ(α^F) + η)/|F| + |F| b_n log q`.

## 3. The end

This holds for every such `E`. Let `n → ∞`:

`inf_O limsup_n (1/|V_n|) log sep_δ(Map(O, ξ_n)) <= (H_μ(α^F) + η)/|F|`.

The left side does not depend on `F` and `η`, and `α` depends only on `δ`. So it is at most `inf_F H_μ(α^F)/|F| <= h_naive(μ)`. The supremum over `δ` gives `h_Σ(μ) <= h_naive(μ)`. ∎
