---
rg: 2
id: radical-below-lamp-groups-has-no-finite-classes-proof
kind: route
title: The lit lamps of a central label form finite sets that the whole group permutes, and with equal weights they are a model
target: below-lamp-groups-the-radical-has-no-finite-classes
requires:
  - imitation-order-carries-the-sofic-radical
  - lamp-groups-are-not-below-groups-with-central-radical
---

We use the conventions and the Lemma of `imitation-order-radical-proof`: for `u = (s; h)` and `v = (t; k)` in `H wr Sym(n)` the product `uv` has the label `h_(t(i)) k_i` at `i`; and if `S` is sofic and maps `phi_k : G -> S wr Sym(n_k)` have defect tending to `0` on all pairs, then `d(phi_k(r), 1) -> 0` for all `r` in `Rad(G)`. "For almost all `i`" means: for all `i` but a share that tends to `0` as `k -> infinity`.

Let `H = A wr_X Q`, and write its elements as `(a, p)`, with `a : X -> A` finitely supported and `p` in `Q`. So `(a, p)(a', p') = (a . pa', pp')`, where `(pa')(y) = a'(p^(-1) y)`.

**Action on lamps.** For `(a, p)` in `H` let `L(a, p)` be the labelled bijection of `X` that sends `x` to `px` with label `a(px)`. Then `L(a, p) L(a', p')` sends `x` to `pp'x` with label `a(pp'x) a'(p'x)`, and this is the value of `a . pa'` at `pp'x`. So `L` is a homomorphism.

**1. Reduction to a central element.** Suppose that `r != 1` in `Rad(G)` has finitely many conjugates. Let `G_0` be the centralizer of `r`, a subgroup of finite index. Then `r` is in `Rad(G_0)`. Otherwise there is a homomorphism `f` from `G_0` to a sofic group `S` with `f(r) != 1`. The induced homomorphism `G -> S wr Sym(G/G_0)` sends `r` to an element that fixes the point `G_0` with label `f(r)`, so it does not kill `r`. As `S wr Sym(G/G_0)` contains a finite power of `S` with finite index, it is sofic. This contradicts `r` in `Rad(G)`.

As `G_0 <= G <= H`, we have `G_0 <= H` with some share `c > 0`. Choose maps `phi_k : G_0 -> H wr Sym(Y_k)` with defect tending to `0` on all pairs, and with `d(phi_k(g), 1) >= c - o(1)` for every `g != 1`. Let `s_k(g)` be the permutation and `h_i(g)` the label at `i` of `phi_k(g)`.

**2. The lit lamps.** If we replace all labels by their images in `Q`, the Lemma with `S = Q` applies. So for almost all `i` the permutation `s_k(r)` fixes `i`, and `h_i(r) = (v_i, 1)` with a finitely supported `v_i : X -> A`. Let `V_i` be the support of `v_i`, and let `U_k` be the set of these `i` with `V_i` not empty. As `phi_k(r)` is not trivial at a share at least `c - o(1)` of the points, `|U_k| >= (c - o(1)) |Y_k|`.

Let `g` be in `G_0`. As `gr = rg`, for almost all `i` the elements `phi_k(g) phi_k(r)` and `phi_k(r) phi_k(g)` agree at `i`, and `s_k(r)` fixes `i` and `s_k(g) i`. For these `i`, with `j = s_k(g) i`,

`h_j(r) = h_i(g) h_i(r) h_i(g)^(-1)`.

Write `h_i(g) = (a, p)`. Conjugation by `(a, p)` sends `(v_i, 1)` to `(a . p v_i . a^(-1), 1)`. So `V_j = p V_i`. In particular `|V_j| = |V_i|`, and `j` is in `U_k` if `i` is. Call `i` in `U_k` *good for `g`* if all this holds at `i`. All but `o(|Y_k|)`, so all but `o(|U_k|)`, points of `U_k` are good for `g`.

**3. A model on the lit lamps.** Let `M_k` be a common multiple of the numbers `|V_i|`, `i` in `U_k`, and let

`Z_k = { (i, x, t) : i in U_k, x in V_i, 1 <= t <= M_k / |V_i| }`.

Over each `i` in `U_k` there are exactly `M_k` points of `Z_k`. Let `g` be in `G_0`. If `i` is good for `g` and `h_i(g) = (a, p)`, let `psi_k(g)` send `(i, x, t)` to `(s_k(g) i, px, t)` with label `a(px)`. This is a bijection from the points over `i` to the points over `s_k(g) i`. Different good `i` have different images. So we can extend `psi_k(g)` to a permutation of `Z_k`, with label `1` over the `i` that are not good. This gives maps `psi_k : G_0 -> A wr Sym(Z_k)`.

*Defect.* Let `g, g'` be in `G_0`. For all but `o(|U_k|)` points `i` of `U_k`: `phi_k(g) phi_k(g')` and `phi_k(gg')` agree at `i`, `i` is good for `g'` and for `gg'`, and `s_k(g') i` is good for `g`. For such `i` the elements `psi_k(g) psi_k(g')` and `psi_k(gg')` agree at all points over `i`, since `L` is a homomorphism. As all `i` in `U_k` have the same number of points over them, the defect tends to `0`.

*The element `r`.* If `i` in `U_k` is good for `r`, then `h_i(r) = (v_i, 1)`, so `psi_k(r)` fixes `(i, x, t)` with label `v_i(x)`, which is not `1` as `x` is in `V_i`. So `d(psi_k(r), 1) -> 1`.

**4. End.** `A` is sofic and `r` is in `Rad(G_0)`. By the Lemma with `S = A`, `d(psi_k(r), 1) -> 0`. This is a contradiction, and the Theorem is proved.

**Theorem 2.** *Part 1.* Sofic groups are in `C` by the Lemma. Let `A` and `Q` be in `C`, let `H = A wr_X Q`, and suppose that there are maps `phi_k : G -> H wr Sym(Y_k)` with defect tending to `0` and an element `r` of `Rad(G)` with finitely many conjugates such that `d(phi_k(r), 1)` does not tend to `0`. Pass to a subsequence along which it is at least some `c > 0`, and restrict the maps to the centralizer `G_0` of `r`. By Section 1, `r` is in `Rad(G_0)`, and it is central in `G_0`. Now repeat Sections 2 to 4 with these maps. They use the share `c` only for the element `r`, namely for `|U_k| >= (c - o(1)) |Y_k|`, and they use the Lemma only for `r`. Where they use the Lemma, for labels in `Q` and for labels in `A`, use instead that `Q` and `A` are in `C`, for the group `G_0` and its central element `r`.

*Part 2.* Let `K <= H` with share `b > 0`, and let `phi_k : G -> K wr Sym(n_k)` have defect tending to `0`, with `r` as above and `d(phi_k(r), 1) >= c > 0` along a subsequence. Compose `phi_k` with models `K -> H wr Sym(m_k)` for the finitely many labels that `phi_k` has on the first `k` elements of `G`, with defect at most `1/k` and share at least `b - 1/k`. As in the proof of Theorem 1, part 1, in `imitation-order-radical-proof`, the defect of the composed maps tends to `0`, and `r` is at distance at least `cb - o(1)` from `1`. So `H` is not in `C`.

*Part 3.* If `G <= H` with share `c > 0`, there are maps `phi_k` with defect tending to `0` and `d(phi_k(r), 1) >= c - o(1)` for all `r != 1`. As `H` is in `C`, no such `r` in `Rad(G)` has finitely many conjugates.

**Corollary.** Let `E/Z` be sofic with `Z` central in `E`, and `E` not sofic. Then `Rad(E) != 1` is contained in `Z`, so its elements have one conjugate. The group `W_A` is a lamp group with the sofic parts `A` and `Q`; the group `Q` of Kun and Thom is residually finite. So `E` is not below `W_A` by the Theorem. By `lamp-groups-are-not-below-groups-with-central-radical` `W_A` is not below `E`. QED
