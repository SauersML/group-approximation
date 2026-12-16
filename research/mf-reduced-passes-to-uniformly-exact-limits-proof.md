---
rg: 2
id: mf-reduced-passes-to-uniformly-exact-limits-proof
kind: route
title: Ozawa's strong convergence of marked groups, followed by a diagonal choice of matrix models
target: mf-reduced-passes-to-uniformly-exact-limits
requires: []
---

**Input.** Ozawa, https://arxiv.org/abs/2604.22412v4, Proposition D, the statement on convergent sequences: every convergent sequence
`phi_n : F_d -> G_n` in the space of marked groups of rank `d` with `G_n` in `UE(k)` converges strongly to its limit `phi : F_d -> G`, that is,
`lim_n ||lambda(phi_n(f))|| = ||lambda(phi(f))||` for all `f` in `C[F_d]`.

**Part 1.** Let `A` be the group ring of `F_d` over the Gaussian rationals. It is countable; let `A_1, A_2, ...` be finite subsets that increase to `A`.
Pass to a subsequence such that all `C*_r(G_n)` are MF.

*Matrix models of one group.* Let `alpha : C*_r(G_n) -> prod_i M_(D_i) / sum_i M_(D_i)` be an injective *-homomorphism. The projection `alpha(1)` is nonzero and lifts to projections
`e_i`; drop the indices with `e_i = 0` and cut down by `e_i`. So `alpha` may be taken unital. Lift the images of the `d` marked generators to
tuples `u_i` of unitaries. For `f` in `A` we get `limsup_i ||f(u_i)|| = ||lambda(phi_n(f))||`. For a finite set `B` in `A` and
`eps > 0`, all large `i` satisfy `||f(u_i)|| <= ||lambda(phi_n(f))|| + eps` for `f` in `B`, and for each `f` in `B` some such `i` satisfies
`||f(u_i)|| >= ||lambda(phi_n(f))|| - eps`. The direct sum of finitely many of the `u_i` is a tuple `u` of unitary matrices with
`| ||f(u)|| - ||lambda(phi_n(f))|| | <= eps` for all `f` in `B`.

*Diagonal choice.* For each `m` choose `n(m)` with `| ||lambda(phi_(n(m))(f))|| - ||lambda(phi(f))|| | <= 1/m` for `f` in `A_m`, by the input. Then choose a tuple `v_m` of unitary
matrices for `G_(n(m))`, `B = A_m` and `eps = 1/m`. So `||f(v_m)|| -> ||lambda(phi(f))||` for every `f` in `A`. Both sides are
bounded by the `l^1` norm of `f`, so this holds for every `f` in `C[F_d]`.

Let `Q` be the matrix corona for the sizes of the `v_m`, and let `pi : C[F_d] -> Q` be given by the sequence `(v_m)`. Then `||pi(f)|| = ||lambda(phi(f))||`. So `pi`
vanishes on the kernel of `C[F_d] -> C*_r(G)` and induces an isometric *-homomorphism from the dense image of `C[F_d]` to `Q`. It extends
to an injective *-homomorphism `C*_r(G) -> Q`, and `C*_r(G)` is MF.

**Part 2.** Suppose that `G_n` is sofic for infinitely many `n`. Let `S` be a finite subset of `G` and `eps > 0`. Choose finitely many words in `F_d` that represent the elements of `S`
and of `S S`, with `1` represented by the empty word. For large `n`, two of these words, or the product of two of the words for `S` and one of the words for `S S`, are equal in `G_n` if and only if they are equal in `G`. So there is
a map from `S u SS u {1}` to `G_n` that is injective and multiplicative on `S`. Composing it with an almost homomorphism of a sofic `G_n` for the image set
and `eps` gives one for `G`, `S` and `eps`. So `G` is sofic. QED
