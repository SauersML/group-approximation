---
rg: 2
id: is-the-price-polynomial-for-the-path-on-four-vertices
kind: claim
title: The projective hyperlinear profile of a graph product over the path on four vertices is polynomially bounded in terms of the vertex groups
distinct_from:
  free-products-cost-little-in-the-hyperlinear-profile: that proves such a bound for free products, and so for all finite graphs without an induced path on four vertices; this is the smallest graph it does not cover.
---
**OPEN.** Let `Gamma` be the path `a - b - c - d`, and let the vertex groups be finitely generated and hyperlinear. `P_G` is the projective hyperlinear profile, as in `free-products-cost-little-in-the-hyperlinear-profile`. Are there constants `c` and `C` with

    P(n)  <=  C n^c (P_{G_a}(Cn) P_{G_b}(Cn) P_{G_c}(Cn) P_{G_d}(Cn))^c     for all n,

where `P` is the profile of the graph product? Here `c` should be absolute, and `C` may depend on the groups and the generating sets. With `Z` at each vertex, or with finite vertex groups, the profile is polynomial (see Attempts). Open is a bound for general vertex groups.

**Why this graph.** The graph product is hyperlinear for all graphs. A bound of this kind is proved for each finite graph that is built from points by disjoint unions and joins. These are the finite graphs without an induced path on four vertices, so the path itself is the smallest case that is left.

**A model with the right commutation.** Take three tensor factors `C^N (x) C^N (x) C^N`. Let `c` act on factor 1, `a` on factors 1 and 2, `d` on factors 2 and 3, and `b` on factor 3. Two vertices share a factor exactly if they are not joined. For each vertex conjugate the maps by an independent Haar unitary on its own factors. Then the maps of joined vertices commute exactly.

## Attempts

- 2026-12-16, ga-inclusions: the proof for free products does not carry over word for word. There the loop equation gives products of two traces, that is, of two numbers. In the model above the equation for the unitary of `a` gives a partial trace over factors 1 and 2 of one part of the word, which is still a matrix on factor 3, times the rest of the word. One needs a class of words that is closed under this and a bound for it that is polynomial in the length. Not tried further.
- 2026-12-16, found by the referee ref-14, checked by ga-inclusions: **for `Z` at each vertex the profile is polynomial.** The right-angled Artin group `A = <a,b,c,d | [a,b], [b,c], [c,d]>` satisfies `P_A(n) <= C n^19`.

  *Proof.* Put `x = ab^{-1}`, `y = bc^{-1}`, `z = cd^{-1}`. Then `a = xb`, `c = y^{-1}b`, `d = z^{-1}y^{-1}b`, and the relations become `[x,b] = 1`, `[y,b] = 1`, `bzb^{-1} = yzy^{-1}`. So `A` is the semidirect product of the free group `K` on `x, y, z` and `<b>`, where `b` acts by `f(x) = x`, `f(y) = y`, `f(z) = yzy^{-1}`. So `f^j(z) = y^j z y^{-j}`, and the length grows only linearly in `j`. An element of length at most `n` is `v b^k` with `|k| <= n` and `v` in `K` of length at most `n(2n+2)`, with at most `n` letters `z` or `z^{-1}`.

  Let `L = 4n^3 + 1`. For `0 <= j < L` the words `f^{-j}(v)` have length at most `R/2` with `R = C n^4`. By the theorem for the free group, which contains `K` with finite index, there is a homomorphism `r : K -> U(N)` with `N <= C R^4 = C n^16` and `|tr r(u)| <= 1/(2n)` for all `u != 1` of length at most `R`. On `C^L (x) C^N` let `S` be the cyclic shift of the `L` blocks and `p(v)` the direct sum of the `r(f^{-j}(v))`, `0 <= j < L`. Put `s(v b^k) = p(v) S^k`.

  *Error:* `S^k p(v') S^{-k}` and `p(f^k(v'))` differ only in the `|k|` blocks where the shift passes the end, so `|s(g)s(h) - s(gh)|_2^2 <= 4n/L < 1/n^2`. *Trace:* let `g = v b^k` and `h = v' b^{k'}` be different. If `k != k'`, the trace of `s(g)s(h)*` is `0`, since `|k - k'| <= 2n < L`. If `k = k'`, it is the mean over `j` of `tr r(f^{-j}(v v'^{-1}))`, so at most `1/(2n)`. So `P_A(n) <= L N`. QED
- For finite vertex groups the graph product is a tree of finite groups, `(G_a x G_b) *_{G_b} (G_b x G_c) *_{G_c} (G_c x G_d)`, so it is virtually free. The induced representation gives a polynomial bound, as for virtually abelian groups.
