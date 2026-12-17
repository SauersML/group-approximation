---
rg: 2
id: aldous-cluster-chain-relaxes-like-its-cluster-count-proof
kind: route
title: "Split the functions of an exchangeable set of cuts into Johnson layers; rotation symmetry removes layer 1, and the derivative of the slowest function of the cluster count bounds all higher layers"
target: aldous-cluster-chain-relaxes-like-its-cluster-count
requires: []
---

**Priority.** Sections 1 to 4 prove theorems of Yitzchak Shmalo, *Sharp relaxation, cutoff, and graph diffusion for a linear-polymer chain* (public since 12 October 2026, https://doi.org/10.5281/zenodo.24150186). They were written later, on 16 December 2026, without knowledge of that paper. The proof there has the same structure (layers, rotation, comparison with the derivative of the slowest function of the count), and its error terms are better than those in section 4 here.

Notation is that of the claim page. All matrices are finite. We use two standard facts about a matrix `X` whose entries off the diagonal are `≤ 0`.

* **(P)** If `Xp > 0` in every place for some `p > 0`, then `Xv ≥ 0` implies `v ≥ 0`. (Look at the place where `v/p` is smallest.)
* **(CW)** If `X` is also irreducible and symmetric for some positive weights, its lowest eigenvalue lies between `min (Xp)/p` and `max (Xp)/p`, for every `p > 0`.

A birth and death operator with killing is written `(Au)(i) = β_i(u_i-u_(i+1)) + d_i(u_i-u_(i-1)) + κ_iu_i`; we say it has birth rates `β_i`, death rates `d_i`, killing `κ_i`.

## 1. Cuts on a cycle (Aldous)

A state of the chain `B` is a set `b` of `s ≥ 1` cuts among the `n` edges of a cycle. Each absent cut appears at rate `β`; each present cut disappears at rate `(s-1)/n`. The chain is reversible, and its stationary law depends only on `s`. The cluster sizes are the lengths of the arcs between cuts, a function `P(b)`.

Given `P(b)`, under the stationary law the arcs are in uniformly random cyclic order. So the mean rate at which two given clusters merge is `s · ((s-1)/n) · 2/(s(s-1)) = 2/n`, and each of the `j-1` inner edges of an arc of length `j` is cut at rate `β`. (For `s = 2` the two arcs meet at both cuts; the rate is `2 · 1/n`.) Hence for every function `g` of partitions, `g` and `g∘P` have the same variance and the same Dirichlet form, in the chain on partitions and in `B`. The number of cuts is `N`. So

(1) `gap(B on the functions g∘P) = gap(partitions) ≤ gap(N)`.

## 2. Layers

For `k ≥ 1` let `H_k` be the space of polynomials `p(b) = Σ_(|S|=k) c_S 1(S ⊂ b)` with `Σ_(x∉S') c_(S'∪x) = 0` for every set `S'` of `k-1` edges; `H_0` is the constants. On the sets `b` of size `s`, the functions are the orthogonal sum of the restrictions of `H_k`, `0 ≤ k ≤ min(s,n-s)` (Johnson scheme). For `p ∈ H_k` and `|b| = s`,

`Σ_(x∈b) p(b∖x) = (s-k)p(b)`, `Σ_(x∉b) p(b∪x) = (n-s-k)p(b)`.

The first holds because each `S ⊂ b` survives `s-k` removals. For the second, the sum is `(n-s)p(b) + Σ_(S'⊂b) Σ_(x∉b) c_(S'∪x)`, the inner sum equals `-Σ_(x∈b∖S') c_(S'∪x)`, and each `S ⊂ b` is counted `k` times.

So the generator of `B` maps `p(b)F(|b|)` to `-p(b)(L_kF)(|b|)`, where `L_k` acts on functions on `k ≤ s ≤ n-k` (`1 ≤ s ≤ n` for `k = 0`) and has

birth rates `β(n-s-k)`, death rates `(s-1)(s-k)/n`, killing `k(β+(s-1)/n)`.

`L_0` is the operator of the chain `N`; let `λ` be its smallest positive eigenvalue. Let `λ_k` be the lowest eigenvalue of `L_k`. Different layers are orthogonal and are not mixed by `B`.

**Layer 1 does not occur.** A function `g∘P` is invariant under rotations of the cycle. On each level `s` its component in layer 1 has the form `Σ_x c_x1(x ∈ b)` with `Σ_xc_x = 0`, and is invariant too, since rotations respect the layers. The `c_x` are determined by the function if `1 ≤ s ≤ n-1`. So `c_x` is constant, hence 0.

The functions `g∘P` are not themselves preserved by `B`. But they lie in the space of rotation-invariant functions, which `B` preserves and which has only the layers 0 and `k ≥ 2`.

By (1), item 1 follows once we show

(2) `λ_k ≥ λ` for all `k ≥ 2` with `k ≤ n-k`.

## 3. The derivative of the slowest function of `N`

Let `F` be an eigenfunction of `L_0` for `λ`, and `G(i) = F(i+1)-F(i)`, `1 ≤ i ≤ n-1`. Subtracting the equations at `i+1` and `i` gives `AG = λG`, where `A` acts on functions on `1, ..., n-1` and has

birth rates `β(n-i-1)`, death rates `i(i-1)/n`, killing `β+2i/n`.

The map `F → G` kills only constants. So the eigenvalues of `A` are the `n-1` positive eigenvalues of `L_0`, `λ` is the lowest one, and we may take `G > 0`.

**(3.1)** `G(i) > G(i+1)` for `1 ≤ i ≤ n-2`.

*Proof.* Let `v_i = G(i)-G(i+1)`. The difference of the equations `AG = λG` at `i` and `i+1` reads `(A''-λ)v = (2/n)G(i+1) > 0`, where `A''` has birth rates `β(n-i-2)`, death rates `i(i-1)/n`, killing `2β+4i/n`, on `1, ..., n-2`. Moreover, for `1 ≤ i ≤ n-2`,

`(A''G-λG)(i) = (β+2i/n)G(i) - β(G(i)-G(i+1)) = (2i/n)G(i)+βG(i+1) > 0`.

(At `i = n-2` the birth rate of `A''` is 0, so only values on `1, ..., n-2` enter.) By (P), `v ≥ 0`. If `v_i = 0` somewhere, `((A''-λ)v)(i) ≤ 0`, a contradiction. ∎

**(3.2)** `2G(i+1) ≥ G(i)` for `1 ≤ i ≤ n-2`.

*Proof.* Let `w_i = G(i+1)`, `v_i = G(i)-G(i+1)`, `V_i = 2G(i+1)-G(i)`. Twice the equation `AG = λG` at `i+1` minus the equation at `i` can be written as

`(A'-λ)V = (β+4(i-1)/n) v_i ≥ 0`,

where `A'` has birth rates `β(n-i-2)`, death rates `i(i-1)/n`, killing `β+2(i+2)/n`, on `1, ..., n-2`. (Use `(i+1)i = i(i-1)+2i`, `β(n-i-1) = β(n-i-2)+β` and `G(i+1) = V_i+v_i`.) The equation at `i+1` says that `w` satisfies `λw_i = β(n-i-2)(w_i-w_(i+1)) + ((i+1)i/n)(w_i-w_(i-1)) + (β+2(i+1)/n)w_i` with `w_0 = G(1)`. So

`(A'w-λw)(i) = (2i/n)(w_(i-1)-w_i) + (2/n)w_i > 0`

by (3.1). By (P), `V ≥ 0`. ∎

**Proof of (2).** Let `k ≥ 2` and take the positive function `H(s) = G(s-1)` on `k ≤ s ≤ n-k`. With `i = s-1`, and subtracting `λG(i) = (AG)(i)`,

`(L_kH-λH)(s) = -kβ(G(i)-G(i+1)) + (i(k-2)/n)(G(i-1)-G(i)) + ((k-1)β+(k-2)i/n)G(i)`.

Here `i(i-1)-i(i+1-k) = i(k-2)` was used; for `i = 1` only `k = 2` is possible and the middle term is absent. By (3.1) the middle term is `≥ 0`. So the right side is at least

`β[(k-1)G(i) - kG(i) + kG(i+1)] = β[kG(i+1)-G(i)] ≥ β[2G(i+1)-G(i)] ≥ 0`

by (3.2). By (CW), `λ_k ≥ λ`. (At `s = n-k` the birth rate is 0, at `s = k` the death rate is 0, so only values of `H` on its domain enter.) This proves (2) and item 1. ∎

## 4. The value of the gap

Let `μ` be the positive root of `μ^2 = β(1-μ)`. Then `β+2μ = (β^2+4β)^(1/2)`. We apply (CW) to `A` and

`H(i) = y_i^(-2)`, `y_i = i/n+μ+β`.

Write `x = i/n`, `y = y_i`, `t = 1/(ny)`. Then

`H(i+1)/H(i) = (1+t)^(-2) = 1-2t+r`, `0 ≤ r ≤ 3t^2`;
`H(i-1)/H(i) = (1-t)^(-2) = 1+2t+r'`, `0 ≤ r' ≤ 8t^2`, for `i ≥ 2`, where `t ≤ 1/2`.

At `i = 1` the death rate is 0. So

`(AH)(i)/H(i) = 2t[β(n-i-1)-i(i-1)/n] - β(n-i-1)r - (i(i-1)/n)r' + β+2x`.

The bracket is `n(β(1-x)-x^2)-β+x`, and `β(1-x)-x^2 = (μ-x)(x+μ+β) = (μ-x)y`. So the first term is `2(μ-x) + 2t(x-β)`, and

`(AH)(i)/H(i) = β+2μ + 2t(x-β) - β(n-i-1)r - (i(i-1)/n)r'`.

Since `y ≥ x` and `y ≥ β`, `|2t(x-β)| ≤ 2/n`. The last two terms together are at most `(3βn+8nx^2)t^2 ≤ (8/n)(β+x^2)/y^2 ≤ 8/n`, because `(μ+β)^2 = β+βμ+β^2 ≥ β` and so `y^2 ≥ β+x^2`. Hence `|λ-(β+2μ)| ≤ 10/n`. ∎

The two consequences on the claim page follow: `β+2μ` is fixed in the first case, and `(β^2+4β)^(1/2) ~ 2(b/n)^(1/2)`, much larger than `1/n`, in the second.

## 5. The additive kernel

Take a cycle of `n` parking places and `n-1` drivers. Each driver is away or has a preferred place `x`. A driver who is away arrives with preference `x` at rate `a`, for each of the `n` values of `x`; a driver who is present leaves at rate `φ`. With `c ≤ n-1` drivers present, park them one after the other: each takes the first free place from the preferred one onwards. The set of occupied places does not depend on the order. The `r = n-c` free places cut the cycle into `r` blocks, each a run of occupied places together with the free place that ends it. The sizes of the blocks form a partition of `n` into `r` clusters.

The drivers are independent, so the stationary law `ν` is a product; given `c` the preferences are uniform. Given the block sizes, the blocks are in uniformly random cyclic order, and each has a uniform parking configuration inside. The number of ways to fill a block of size `k` gives the weights `k^(k-2)/(k-1)! = k^(k-1)/k!`.

*Merging.* An arriving driver with preference in a block of size `i` takes its free place and joins the block to the next one. For two given blocks of sizes `i, j`, the second follows the first with probability `1/(r-1)`, and `n-1-c = r-1` drivers are away. So they merge at mean rate `(r-1)a(i+j)/(r-1) = a(i+j)`. *Breaking.* A departure frees one place in its block and changes no other block; the total rate for a block of size `k` is `φ(k-1)`, and by reversibility the sizes of the parts have the stated weights. So, as in section 1, the chain on partitions has the same variances and Dirichlet forms as the product chain on functions of the block sizes. The number of clusters is `1` plus the number of drivers away, an Ehrenfest chain with gap `φ+an`. This is the upper bound.

One driver has the eigenvalues `0`; `φ+an`, for a function of "away or present"; and `φ`, for `f(x)` with `Σ_xf(x) = 0` and `f(away) = 0`. For the last, take `f(x) = e^(2πimx/n)`, `m ≠ 0`. Products of such functions diagonalise the product chain. A product that contains exactly one factor of the last type is multiplied by `e^(2πim/n) ≠ 1` under a rotation, so it is orthogonal to all functions of the block sizes. The remaining products other than 1 contain a factor of the second type, or two of the last type. Their eigenvalues are at least `min(φ+an, 2φ)`. ∎
