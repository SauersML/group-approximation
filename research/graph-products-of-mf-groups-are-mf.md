---
rg: 2
id: graph-products-of-mf-groups-are-mf
kind: claim
title: Graph products of MF groups are MF; the model of one word has dimension polynomial in its length if clique size and vertex models are bounded
distinct_from:
  graph-product-normal-forms-and-rf-permanence: that is Green's theorem for residually finite vertex groups; this is about approximate representations in the operator norm.
  hyperlinear-groups-closed-under-free-products: that is the normalized Hilbert-Schmidt norm and free products; this is the operator norm and all graph products.
  gkmp-amalgam-product-mf-permanence: that is the stronger, trace-regular MF property and needs exactness and residual finiteness; this is the weak property for groups and needs neither.
---
**The word MF.** A countable group `G` is MF here if it embeds in the unitary group of `prod M_n / sum M_n` (Carrion, Dadarlat, Eckhardt). In finite terms: for each `x != 1` in `G` there is `delta > 0` such that for each finite `K` in `G` and each `eps > 0` there is a map `a : G -> U(n)` with `|a(gh) - a(g)a(h)| <= eps` for `g, h` in `K` and `|a(x) - 1| >= delta`. All norms are operator norms. The two forms are equivalent (proof page, Section 7). The property is implied by the property with the same name in arXiv:2603.24502, where the norms of all polynomials must converge.

**Theorem.** Let `Gamma` be a graph with countably many vertices, without loops and double edges, and let `G_v` be a countable MF group for each vertex `v`. Then the graph product `G_Gamma` is MF.

**Price of one word.** Let `x = g_1 ... g_k` be a reduced word, `k >= 1`, with `g_i` in `G_{v_i}`. Let `w` be the largest size of a clique among the vertices `v_1, ..., v_k`. For each `i` let `b_i : G_{v_i} -> U(n_i)` be a map with `b_i(1) = 1`, and let `xi_i` be a unit vector with `<b_i(g_i) xi_i, xi_i> = 0`. Let `n` be the largest `n_i`. (Such `b_i` and `xi_i` exist by Lemma 1 of the proof page: if the definition of MF gives a map to `U(n_0)` with distance `delta` at `g_i`, then `n_i = (n_0 + 1)^p` with `p = ceil(pi/delta)`.) Then there are a space `V` with

    dim V  <=  (1 + k(n-1)/w)^w,

maps `r_v : G_v -> U(V)` and a unit vector `Omega` in `V` such that

1. `r_v` is a direct sum of maps `b_i` with `v_i = v` and of trivial maps;
2. `r_u(g)` and `r_v(h)` commute exactly if `u` and `v` are joined;
3. `r_{v_1}(g_1) ... r_{v_k}(g_k) Omega` is orthogonal to `Omega`.

By 1, an error `eps` of the maps `b_i` stays `eps` for the maps `r_v`. By 3, the image of `x` has distance at least `sqrt 2` from `1`.

For a free product `w = 1`, and `dim V = 1 + sum (n_i - 1)`. For a complete graph `V` is a tensor product. For the word `a b c d a b` on the 4-cycle with all `n_i = 3` the bound `49` is attained.

**What was known.** For free products and direct sums the statement is in Korchagin, arXiv:1704.06906v3, Propositions 11 and 14. For residually finite vertex groups it is weaker than Green's theorem. For exact residually finite vertex groups with the stronger MF property see arXiv:2603.24502, Corollary 1.3. The statement without the price also follows from Shulman's preprint arXiv:2603.13564v2, Theorem 10, together with Korchagin, Propositions 11 and 13; the introduction of its version 2 says, without details, that every double `G *_H G` of an MF group is MF, and version 3 says instead that `C*(G *_H G)` is MF if `C*(G)` is MF. The proof for doubles of all MF groups is in the proof page, and also in `mf-symmetric-double-invariance-proof`; the short deduction for graph products is in the proof page. The preprint also has the case `H x G` with `G` a right-angled Artin group, for full C\*-algebras (Corollary 26). We found no earlier place where the statement for graph products, or a price, is written. The main proof here is elementary and does not use these papers; it uses Green's normal form theorem.

## Attempts

Established; see `graph-products-of-mf-groups-are-mf-proof`.
