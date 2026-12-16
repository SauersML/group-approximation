---
rg: 2
id: reflections-keep-l2-homology-above-the-middle-proof
kind: route
title: "The closed manifold is the reflected collar of the boundary with the copies of N glued in; relative to these copies the L2-homology vanishes in high degrees, because this only depends on finite parts of flag spheres; the exact sequence and duality give the rest"
target: reflections-keep-l2-homology-above-the-middle
requires: [flag-manifolds-over-arbitrary-groups, l2-betti-numbers-when-the-nerve-is-a-manifold]
---

Notation as in the claim. The proof page of `flag-manifolds-over-arbitrary-groups` is called [A], the proof page of `l2-betti-numbers-when-the-nerve-is-a-manifold` is called [M]. "Dimension" is Lück's dimension over the von Neumann algebra of a countable group, as there.

## 1. The reflected collar

Let `L` be a flag PL triangulation of a closed PL manifold of dimension `d - 1` with `n` vertices, with a map to the classifying space of a countable group `π`, and let `L̃` be the induced cover. The construction in Section 2 of [A] works for every `d ≥ 2`. It gives

- a compact PL manifold `Y` of dimension `d`, whose boundary consists of `2^n` copies of `L`;
- the group `Γ_0`, the kernel of the map from the semidirect product of `W_{L̃}` and `π` to `(Z/2)^n`, which contains `π`;
- a free `Γ_0`-cover of `Y` that over each boundary component is induced from `L̃` by an injective map `π → Γ_0`.

Let `h_j` be the dimension of homology with coefficients in the local system `N(Γ_0)`, maybe twisted by a local system on `Y` with values `±1`.

**(1)** *`h_j(Y, ∂Y) = 0` for `j ≥ m + 1` if `d = 2m`, and for `j ≥ m + 2` if `d = 2m + 1`.*

*Proof.* By the proof of (5) in [A], `h_j(Y, ∂Y)` is at most a sum of multiples of numbers `β_{j-1}(B)`, where `B` is a full subcomplex of the link of a vertex of `L`. This link is a flag PL sphere of dimension `d - 2`. If `d = 2m`, then `β_{j-1}(B) = 0` for `j - 1 ≥ m` by (3)(a) of [A]. If `d = 2m + 1`, the dimension is `2(m + 1) - 3`, and (3)(b) of [A] with `m + 1` in the place of `m` says `β_{j-1}(B) = 0` for `j - 1 ≥ m + 1`. ∎

## 2. The closed manifold

Now let `L` triangulate `∂N`, and let `π = π_1(N)`. Then `L̃` is the preimage of the boundary in the universal cover `Ñ`. (It need not be connected.) `N` contains a collar of its boundary. In `M` the copies of this collar are glued to each other by the reflections, and together they form `Y`: both are made from `(Z/2)^n × L × [0, 1)` by the same identifications along the blocks of `L`. So

**(2)** `M = Y ∪ (2^n copies of N)`, glued along `∂Y`, which is `2^n` copies of `∂N`.

The universal cover of `M` is made from copies of `Ñ` by the reflection group `W_{L̃}` (Davis), and `π_1(M) = Γ_0`. Over `Y` it is the cover of Section 1, and over each copy of `N` it is induced from `Ñ` by an injective map `π → Γ_0`. So the L2-homology of the copies of `N` over `Γ_0` has the dimension `2^n b_i^{(2)}(N)` in degree `i`. By excision the L2-homology of the pair (`M`, copies of `N`) has the dimension `h_j(Y, ∂Y)`. The exact sequence of this pair,

`H_{i+1}(M, copies) → H_i(copies) → H_i(M) → H_i(M, copies)`,

and (1) give:

- If `H_{i+1}` and `H_i` of the pair have dimension 0, then `b_i^{(2)}(M) = 2^n b_i^{(2)}(N)`. This is the case for `i ≥ m + 1` if `d = 2m`, and for `i ≥ m + 2` if `d = 2m + 1`.
- If `H_{i+1}` of the pair has dimension 0, then `b_i^{(2)}(M) ≥ 2^n b_i^{(2)}(N)`. This is the case for `i = m + 1` if `d = 2m + 1`.

`M` is closed, and its orientation character is a homomorphism of `π_1(M)`, so twisting by it does not change dimensions. Hence duality gives `b_i^{(2)}(M) = b_{d-i}^{(2)}(M)`. The alternating sum of the `b_i^{(2)}(M)` is `χ(M)`, and the formula for `χ(M)` is (4) in Section 4 of the proof page of `l2-betti-numbers-when-the-nerve-is-a-manifold`, whose proof does not use that `N` is aspherical. This proves Theorem 1.

**Corollary 1.** Every compact PL manifold has a flag PL triangulation of its boundary, for example a barycentric subdivision. If `N` is aspherical, so is `M`. By Theorem 1 the numbers `b_i^{(2)}(M)` with `i > m` are 0 if and only if the numbers `b_i^{(2)}(N)` with `i > m` are 0, and by duality the same then holds for `i < m`. ∎

**Corollary 2.** By Theorem 1, `b_i^{(2)}(M) ≥ 2^n b_i^{(2)}(N) > 0`, and `M` is a closed aspherical manifold of odd dimension. ∎

## 3. The Euler characteristic

**Theorem 2.** This is Theorem 2 of `flag-manifolds-over-arbitrary-groups` with `f` in the place of the identity of `π_1(N)`. Its proof uses the group in two places only: in Theorem 1 there, which holds for every map from `L` to the classifying space of a countable group, and in the duality for `N` and `∂N` without a twist, which holds because the orientation character factors through `f`. If `b_i(N; f) = 0` for all `i > m`, the right side is `2b_m(N; f) - ρ ≥ b_m(N; f) ≥ 0`. ∎

**Corollary 3.** Here `m = 3`. The number `b_6(N; f)` is 0, because `N` is connected with nonempty boundary, and `ρ ≤ b_3(N; f)`. If `b_4(N; f) = 0` for some `f`, then the right side in Theorem 2 is `2b_3(N; f) - ρ + 2b_5(N; f) ≥ 0`, so `-χ(M) ≥ 0`. For the trivial homomorphism `b_4(N; f)` is the dimension of `H_4(N; Q)`, and for the identity it is `b_4^{(2)}(N)`. The last statement is Theorem 1. ∎

*Joining along discs.* Let `N` be `N_1` and `Y × D²`, joined along a disc in the boundary, with `H_4(N_1; Q) = 0`, and let `f` be the homomorphism to `π_1(Y)` that kills `π_1(N_1)`. Then `N` is homotopy equivalent to the one-point union, and `b_4(N; f) = dim H_4(N_1; Q) + b_4^{(2)}(Y) = 0`, because `b_4^{(2)}(Y) = b_0^{(2)}(Y) = 0` for a closed manifold with infinite group. ∎

**Corollary 4.** Here `m = 4`. Let `F` be the product of five free groups of rank 2. Since the universal cover of `N` is rationally acyclic, `N` and each of its covers have the rational homology of the corresponding subgroup of `F`. The product of five graphs is a classifying space of `F`, so the rational Betti numbers of `F` are `b_i = C(5, i) 2^i`, that is, `b_4 = 80`, `b_5 = 32`, and 0 above degree 5.
*Orientable:* we use (5) in Section 4 of [M] with rational coefficients. It is written there for the field with two elements. Its proof uses Theorem 2 of that page, which also holds over `Q`, and duality for `N` and `∂N`, which holds over `Q` because `N` is orientable. The triangulation need not be PL. With `ρ ≤ b_4` we get `χ(M)/2^n ≥ b_4 - 2b_5 = 80 - 64 = 16`.
*Not orientable:* let `N'` be the orientation cover of `N`, and `L'` the lifted triangulation of its boundary. `L'` is flag, `κ(L') - 1 = 2(κ(L) - 1)` and `χ(N') = 2χ(N)`. So `χ(M)/2^n = χ(N) + κ(L) - 1` is half of the same number for `N'`, and that number is at least `b_4(N'; Q) - 2b_5(N'; Q)` by the first case. Let `f: F → {±1}` be the orientation character. It is not trivial on `r ≥ 1` of the five factors. We have `b_i(N'; Q) = b_i + b_i^-`, where `b_i^-` are the Betti numbers of `F` with coefficients `Q` twisted by `f`. A free group of rank 2 has the Betti numbers 1, 2 without a twist and 0, 1 with a nontrivial twist. So `b_4^- = (5 - r) 2^{4-r}`, `b_5^- = 2^{5-r}`, and `b_4^- - 2b_5^- = (1 - r) 2^{4-r} ≥ -4`. Hence `χ(M)/2^n ≥ ½(16 - 4) = 6`. ∎

## 4. Checks

- *`N` a ball of dimension `2m`:* Theorem 1 is Singer's conjecture for flag spheres.
- *`N = F × D²` with a closed surface `F` of genus at least 2:* `m = 2`, and `b_1^{(2)}(N)` is the only number that is not 0. It lies below the middle and does not appear in `M`: here `b_1^{(2)}(M) = b_3^{(2)}(M) = 2^n b_3^{(2)}(N) = 0`.
- *`N = S³ × [0, 1]`* with the smallest flag triangulation of both boundary components, `n = 16`: `b_3^{(2)}(N) = 1` and `κ(L) = -1`, so `χ(M) = -2 · 2^n` and `b_3^{(2)}(M) = b_1^{(2)}(M) = 2^n`, so `b_2^{(2)}(M) = 0`. (`M` is not aspherical.)
