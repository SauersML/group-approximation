---
rg: 2
id: imitation-order-radical-proof
kind: route
title: Compose labelled models, induce over Folner sets, and push a model to labels modulo the sofic radical
target: imitation-order-carries-the-sofic-radical
requires: []
---

An element `u = (s; h_1, ..., h_n)` of `H wr Sym(n)` acts on `H x {1, ..., n}` by `(x, i) -> (h_i x, s(i))`. These are exactly the bijections that commute with right multiplication by `H`. For `u = (s; h)` and `v = (t; k)` the product `uv` has permutation `st` and label `h_(t(i)) k_i` at `i`. The elements `u` and `v` differ at `i` if they differ on the
orbit `H x {i}`. The share of such `i` does not change when `u, v` are multiplied from the left, and multiplication from the right by `w` permutes the points. So `d` is bi-invariant, and it is the metric of the claim. By an **`(F, eps, c)`-model** we mean a map `phi` as in the definition.

The supremum `c(G|H)` is attained in the sense of the definition, since `c - eps` occurs there.

## Theorem 1

**1.** Let `0 < a <= c(G|H)` and `0 < b <= c(H|K)` with `a, b` admissible, `F` finite in `G`, and `eps > 0`. Let `phi : G -> H wr Sym(n)` be an `(F, eps, a)`-model. Let `E` be the finite set of all labels of `phi(g)`, for `g` in `F u FF`, together with their products in pairs. Let `psi : H -> K wr Sym(m)` be an `(E, eps, b)`-model. For `u = (s; h)` in `H wr Sym(n)` let `Psi(u)` in `K wr Sym(nm)` map the block `{i} x {1..m}` to the block `s(i)` by `psi(h_i)`. Then:

- `Psi(uv)` and `Psi(u) Psi(v)` agree in the permutation of blocks, and on block `i` they are `psi(h_(t(i)) k_i)` and `psi(h_(t(i))) psi(k_i)`, which are at distance at most `eps` if the labels are in `E`. If `u, v` differ in a share `r` of points, then `Psi(u), Psi(v)` differ in at most a share `r`. So `g -> Psi(phi(g))` has defect at most
  `2 eps` on `F`.
- Let `1 != g` in `F`. At a share at least `a - eps` of the points `i` the element `phi(g)` is not trivial. If it moves `i`, then `Psi(phi(g))` moves the whole block. If it fixes `i` with label `h_i != 1`, then it is not trivial on a share at least `b - eps` of the block. So `d(Psi(phi(g)), 1) >= (a - eps)(b - eps)`.

This proves `c(G|K) >= ab`.

**2.** Take `n = 1`. If the elements of `F u FF u {1}` can be mapped injectively to `H` with all products from `F` respected, extend by any values.

**3.** Let `H` be sofic. Then `c(H|1) = 1`, by the standard amplification for permutations. So `c(G|H) > 0` gives `c(G|1) > 0` by part 1, so `G` is sofic. Then `c(G|1) = 1`, and `c(G|H) >= c(G|1) c(1|H) = 1`.

**4.** `c(M|G) = 1` by part 2. For the other direction let `s : G/M -> G` choose an element in each left coset, and put `m(g, q) = s(gq)^(-1) g s(q)`, an element of `M`; then `m(gh, q) = m(g, hq) m(h, q)`. Let `F` and `eps` be given. As `M` is co-amenable, there is a finite nonempty set `B` in `G/M` with at most `eps |B|` points `q` of `B` for which
`gq` is not in `B`, for each `g` in `F u FF`. Let `phi(g)` in `M wr Sym(B)` have a permutation that extends `q -> gq` where this stays in `B`, with label `m(g, q)` there, and label `1` elsewhere. For `g, h` in `F` the elements `phi(g) phi(h)` and `phi(gh)` agree at every `q` with `hq` and `ghq` in `B`, so the defect is at most `2 eps`. Let `1 != g` in `F` and `q` in `B` with `gq` in `B`.
If `gq != q`, then `phi(g)` moves `q`. If `gq = q`, then its label at `q` is `s(q)^(-1) g s(q) != 1`. So `phi(g)` is trivial at a share at most `eps` of the points, and `c(G|M) = 1`.

**5.** `G` and `H` are subgroups of `G x H`. Suppose `c(G|K) = a > 0` and `c(H|K) = b > 0`. If `phi : G -> K wr Sym(n)` and `psi : H -> K wr Sym(m)` are models, repeat each of them so that `n = m`, and put them on two disjoint sets of `n` points. This gives `G x H -> K wr Sym(2n)`, where `(g, h)` acts as `phi(g)` on the first set and as `psi(h)` on the second.
The defect is at most `eps`, and an element `(g, h) != 1` is at distance at least `min(a, b)/2 - eps` from `1`. So `G x H <= K`.

## Theorem 2

**Lemma.** Let `S` be a sofic group, and let `(phi_k)` be maps from a countable group `G` to `S wr Sym(n_k)` such that `d(phi_k(g) phi_k(h), phi_k(gh)) -> 0` for all `g, h`. Then `d(phi_k(g), 1) -> 0` for every `g` in `Rad(G)`.

*Proof.* If not, there are `g_0` in `Rad(G)`, a number `a > 0` and a subsequence along which `d(phi_k(g_0), 1) >= a`. Take a nonprincipal ultrafilter on this subsequence, and let `P` be the metric ultraproduct of the groups `S wr Sym(n_k)`. We get a homomorphism `Phi : G -> P` with `Phi(g_0) != 1`. Every countable subgroup `L` of `P` is sofic: for a finite set
`E` in `L`, the distances from `1` of the elements `!= 1` of `E` are at least some `b > 0`, so `E` has models in `S wr Sym(n_k)` with arbitrarily small defect and distances at least `b/2`. As `c(S|1) = 1`, composing as in part 1 gives permutation models of `E` with arbitrarily small defect and distances at least `b/3`. The number `b` depends on `E`,
but for permutations the standard amplification gives distances close to `1` for each `E`. So `Phi(G)` is sofic, and `Rad(G)` is in the kernel of `Phi`, a contradiction. QED

*Proof of Theorem 2.* The group `Rad(G)` exists: the intersection of all normal subgroups of `G` with sofic quotient has a quotient that embeds in a product of sofic groups, and countable subgroups of products of sofic groups are sofic.

Let `F` be a finite subset of `Rad(G)`. We may assume that `1` is in `F`. Choose finite sets `F_k` that exhaust `G`, and `(F_k, 1/k, c)`-models `phi_k : G -> H wr Sym(n_k)`. Replacing all labels by their classes modulo `Rad(H)` is a homomorphism `H wr Sym(n) -> (H/Rad(H)) wr Sym(n)` that does not increase distances. The Lemma with `S = H/Rad(H)` shows that for
`g` in `Rad(G)`, at all but a share `o(1)` of the points `i`, the permutation of `phi_k(g)` fixes `i` and its label `h_i(g)` lies in `Rad(H)`. Let `I_k` be the set of points `i` where this holds for all `g` in `F u FF` and where `phi_k(g) phi_k(h)` and `phi_k(gh)` agree for all `g, h` in `F`. Its share tends to `1`. For `i` in `I_k` the map
`f_i(g) = h_i(g)` satisfies `f_i(g) f_i(h) = f_i(gh)` for `g, h` in `F`. Choose `i` in `I_k` at random, uniformly. For `1 != g` in `F` the share of points with `h_i(g) != 1` is at least `c - 1/k - o(1)`. So for large `k` the random map `f_i` is as required.

**1.** Let `c = 1`, let `F` be finite in `Rad(G)`, and put `E = F u FF u {1}` and `F' = E u E^(-1)E`. Apply the Theorem to `F'` with `eps < 1/|F'|`. With positive probability `f(g) != 1` for all `g != 1` in `F'` at once. Then `f(x) != f(y)` for `x != y` in `E`, since `f(x) f(x^(-1) y) = f(y)`. So the table of `F` occurs in `Rad(H)`.
The embedding in an ultrapower follows in the usual way.

**2.** Fix `g_0 != 1` in `Rad(G)`. For every finite `F` that contains `g_0`, some value of the random map is multiplicative on `F` and does not kill `g_0`. An ultralimit of these maps over an increasing sequence of sets `F` is a homomorphism from `Rad(G)` to an ultrapower of `Rad(H)` that does not kill `g_0`. A quasi-identity of `Rad(H)` holds in its ultrapowers and in
products of subgroups of them, and `Rad(G)` embeds in such a product.

**3.** If `G` is simple and not sofic, then `Rad(G) = G`. If `G <= H`, part 2 gives a homomorphism from `G` to an ultrapower of `H` that is not trivial, so it is injective. If `G` embeds in an ultrapower of `H`, then every finite piece of its table occurs in `H`, and `G <=_1 H` by Theorem 1. If `G` is generated by a finite set `X` with finitely many relators,
fix `g_0 != 1` in `G`. An injective map from a finite piece of the table that contains `X`, `X^(-1)`, `g_0` and all prefixes of the relators and of a word for `g_0` gives elements of `H` that satisfy the relators. So it extends to a homomorphism `G -> H` that does not kill `g_0`. As `G` is simple, it is injective. QED
