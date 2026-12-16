---
rg: 2
id: op-deligne-tower-rokhlin-zero-or-infinite-proof
kind: route
title: Divide by finite kernels, and put commuting finite blocks that avoid the centre next to a fixed genus
target: op-deligne-tower-rokhlin-zero-or-infinite
requires:
  - op-section-action-direct-product-entropy
  - seward-weak-containment-relative-entropy-equality
  - abert-weiss-free-actions-weakly-contain-bernoulli
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
  - bernoulli-rokhlin-maximality-passes-to-subgroups
  - bernoulli-rokhlin-deficit-has-a-finitary-witness
  - positive-rokhlin-entropy-action-gives-positive-supremum
  - rokhlin-supremum-of-torsion-products-is-zero-or-infinite
  - deligne-cover-hyperlinearity-is-monotone-in-genus
  - deligne-covers-of-sp2g-z-have-finite-residual-2z
  - finite-normal-p-subgroups-preserve-modular-stable-finiteness
---

Seward's formula is `h_G(L^G) = min{H(L), h_sup(G)}` for `H(L) < ∞` (`seward-per-group-rokhlin-entropy-of-bernoulli-shifts`).

**Step 0: subgroups.** Let `H` be an infinite subgroup of a countable group `G`. Then `h_sup(G) <= h_sup(H)`. For a uniform base `L` with `q`
points, `h_G(L^G) <= h_H(L^H)` by `bernoulli-rokhlin-maximality-passes-to-subgroups`. So
`min{log q, h_sup(G)} <= min{log q, h_sup(H)}` for every `q`.

## Item 1

Let `n = |N|`, `Q = W/N`, and let `K` have finite entropy. A generating partition of `(K^N)^Q` generates `Ω/N × (K^N)^Q` relative to `B(Ω/N)`.
With item 3 of `op-section-action-direct-product-entropy`,

    n min{H(K), h_sup(W)} = h_Q(Ω/N × (K^N)^Q | B(Ω/N)) <= h_Q((K^N)^Q) = min{n H(K), h_sup(Q)} <= h_sup(Q).

Let `H(K) -> ∞`.

**Equality for `W = Q × N`.** A section is `s(q) = (q, t(q))`, with independent uniform `t(q) ∈ N`. `Q` shifts `t`, and `N` multiplies it on the
left. So `Ω/N` is a factor of the Bernoulli shift `N^Q`, and it is weakly contained in every free `Q`-action
(`abert-weiss-free-actions-weakly-contain-bernoulli`). If `K` is not a point, `(K^N)^Q` is free, and
`seward-weak-containment-relative-entropy-equality` turns the inequality in the display into an equality:
`n min{H(K), h_sup(W)} = min{n H(K), h_sup(Q)}` for all `K` with `H(K) < ∞`. Let `H(K) -> ∞`.

## Item 2

`P` is amenable, and it contains finite subgroups `C_2^i` for every `i`. A product of two sofic groups is sofic, so `Q × P` is sofic.
`(W × P)/(N × 1) = Q × P`. By `rokhlin-supremum-of-torsion-products-is-zero-or-infinite`, `h_sup(W × P)` is `0` or `∞`, and it is `∞` exactly when
`h_sup(W) = ∞`.

## Item 3

**Commuting blocks.** Let `g, k >= 1`. The two block inclusions of `Sp(2g,R)` and `Sp(2k,R)` into `Sp(2(g+k),R)` commute, and their images meet
in `1`. Each lifts to an injective homomorphism of universal covers that sends covering generator to covering generator
(`deligne-cover-hyperlinearity-is-monotone-in-genus`; for the second block, reorder the symplectic planes, which is conjugation by an element
of the connected group `Sp(2(g+k),R)`). The commutator of the two lifts is a continuous map from a connected space to the discrete kernel, and
it is trivial at the identity. So the lifts commute. Modulo the `m`-th powers of the generators we get commuting copies of `E_g(m)` and
`E_k(m)` in `E_(g+k)(m)`. An element of both maps to `1` in `Sp(2(g+k),Z)`, so they meet exactly in `<z>`.

**Finite blocks.** Let `F` be a finite subgroup of `E_k(m)` with `F ∩ <z> = 1`. Then `F` maps injectively to `Sp(2k,Z)`. Put copies of `F` in `j`
successive blocks of genus `k`. They commute, so they give a homomorphism `F^j -> E_(jk)(m)`. Its composition with the map to `Sp(2jk,Z)` is
block diagonal and injective. So `F^j` embeds in `E_(jk)(m)` and meets `<z>` trivially. Next to a block of genus `g_0` this gives a homomorphism
`E_(g_0)(m) × F^j -> E_(g_0+jk)(m)`. It is injective: if `xf = 1`, then `x = f^(-1)` lies in both blocks, so in `<z>`; hence `f = 1` and
`x = 1`. By step 0 and item 1,

    h_sup(E_(g_0+jk)(m)) <= h_sup(E_(g_0)(m) × F^j) <= |F|^(-j) h_sup(E_(g_0)(m)).          (1)

**There is such an `F` with `|F| >= 2`.**
- *`m` odd, `k = 1`, `F ≅ C_4`.* Let `S` be the rotation by `π/2` in `SL(2,Z)`, and `s ∈ E_1(m)` the image of the path of rotations from `0`
  to `π/2`. Then `s^4 = z^(±1)`. So `s` has order `4m`, and `t = s^m` has order `4`. If `t^i ∈ <z>`, then `S^(mi) = 1`, so `4` divides `i`.
- *Any `m`.* Let `l` be an odd prime that does not divide `m`, and `k = (l-1)/2`. `Sp(2k,Z)` contains an element `A` of order `l`: the automorphism
  `x -> e^(2πi/l) x` of the curve `y^2 = x^l - 1`, which has genus `k`, acts on its first homology. It preserves the intersection form, and it
  acts nontrivially, because it multiplies the holomorphic form `dx/y` by `e^(2πi/l)`. Let `a` be a
  lift of `A` to `E_k(m)`. Then `a^l = z^i` for some `i`. Choose `r` with `lr ≡ -i` modulo `m`. Then `(a z^r)^l = 1`, and `a z^r`
  generates a subgroup of order `l` that maps injectively to `Sp(2k,Z)`.

**(a) ⇒ (b).** Rokhlin-maximality passes to directed unions (`bernoulli-rokhlin-deficit-has-a-finitary-witness`).

**(b) ⇒ (c).** The Bernoulli shift with base `{0,1}` is free and ergodic, and by Seward's formula its entropy is `log 2`.

**(c) ⇒ (a), and the last sentences.** Suppose `h_sup(E_(g_0)(m)) < ∞` for some `g_0`. By (1) and step 0, `h_sup(E_g(m))` is nonincreasing in `g` and tends to
`0` exponentially; for odd `m` take `F = C_4`, `k = 1`. By step 0, `h_sup(E_∞(m)) <= h_sup(E_g(m))` for all `g`, so it is `0`. By
`positive-rokhlin-entropy-action-gives-positive-supremum`, no free ergodic action of `E_∞(m)` has positive Rokhlin entropy.

## Item 4

Let `H <= W` have no nontrivial finite normal subgroup. `H ∩ N` is finite and normal in `H`, so it is trivial. So `H` embeds in `Q`, and it is
sofic.

Let `N` be a `p`-group and `k` a field of characteristic `p`. `k[Q]` is stably finite, since `Q` is sofic (Elek and Szabó, J. Algebra 280, 2004). By
`finite-normal-p-subgroups-preserve-modular-stable-finiteness`, `k[W]` is stably finite. For `W = E_g(m)` with `m = p^a` or `m = 2p^a`, take for `N` the
subgroup of `<z>` of order `p^a`, or all of `<z>` if `p = 2`. The quotient is `Sp(2g,Z)` or `E_g(2)`, and both are residually finite. For
`g >= 2`, `E_g(2)` is the quotient of `E_g(4)` by its finite residual `<z^2>` (`deligne-covers-of-sp2g-z-have-finite-residual-2z`). `E_1(2)` is an
extension of the virtually free group `SL(2,Z)` by a finite group, so it is virtually free. A strict linear automaton over a finite field `k` would
give a one-sided inverse in a matrix ring over `k[W]` (see the consequences listed in
`finite-normal-p-subgroups-preserve-modular-stable-finiteness`). ∎
