---
rg: 2
id: visible-quotient-permanence-table-proof
kind: route
title: The largest visible quotient is a reflection, and the class is closed under ultraproducts
target: visible-quotient-permanence-table
requires:
  - graph-products-preserve-sofic-and-hyperlinear
  - amenable-quotient-preserves-metric-approximability
  - kun-thom-nonsofic-wreath
  - wreath-products-of-hyperlinear-are-hyperlinear
  - elek-szabo-amalgams-over-amenable-subgroups-are-sofic
  - sofic-quotients-by-finite-normal-subgroups-are-sofic
  - brin-2v-trivial-maps-to-matrix-ideal-quotients
---

`C` is the class of countable sofic or countable hyperlinear groups. We use these facts.

* (C1) `C` contains the finite groups and is closed under subgroups and finite direct products.
* (C2) A countable subgroup of an algebraic ultraproduct of groups in `C` is in `C`. A countable group is in `C` if for every `g != 1` it has a homomorphism to a group in `C` that does not kill `g`.
* (C3) `C` is closed under free products and graph products (`graph-products-preserve-sofic-and-hyperlinear`), under extensions with amenable quotient (`amenable-quotient-preserves-metric-approximability`), and so under overgroups of finite index: the normal core is in `C` and has finite quotient.

By (C2), `S(G)` is in `C`. The universal property and functoriality are clear. If `H <= G` then `R(H) <= R(G)`.

**Row 1.** Homomorphisms from `G/M` to groups in `C` are the same as homomorphisms from `G`, since all of these kill `M`.

**Row 2.** The projections give `R(G x G') <= R(G) x R(G')`, the inclusions give the other direction. The same works for restricted sums.

**Row 3.** Let `H` be normal in `G` with amenable quotient. `R(H)` is characteristic in `H`, so it is normal in `G`. `G/R(H)` is an extension of `H/R(H)`, which is in `C`, by an amenable quotient, so it is in `C`. So `R(G) <= R(H)`, and the other inclusion is clear. If `H` has finite index, let `K` be its normal core. Then `R(G) = R(K) <= R(H) <= R(G)`.

**Row 4.** Let `I` be the directed index set. `phi_i(R(G_i)) <= R(G)` by functoriality. Conversely let `g` in `G` be outside all `phi_i(R(G_i))`. Choose `i_0` and `g_0` in `G_(i_0)` with `phi_(i_0)(g_0) = g`, and let `g_i` be the image of `g_0` in `G_i` for
`i >= i_0`. Then `g_i` is not in `R(G_i)`. Let `U` be an ultrafilter on `I` that contains all sets `{i : i >= j}`. Send an element of `G`, represented by `h` in some `G_j`, to the class of the images of `h` in `S(G_i)`, `i >= j`, in the ultraproduct of the `S(G_i)`. This is a well-defined homomorphism, its image is in `C` by (C2), and `g` is not killed. So `g` is not in `R(G)`.
For the version in words: if the image of `w` is `phi_i(r)` with `r` in `R(G_i)`, then `w` and `r` agree in some later `G_m`, so `w` is in `R(G_m)`. The statement on `S(G)` follows, since the colimit of the `G_i/R(G_i)` is `G` modulo the union of the `phi_i(R(G_i))`.

**Row 5.** Suppose that `w` is not in `R(G_n)` for infinitely many `n`. Take a nonprincipal ultrafilter that contains the set of these `n`, and send the generators of `G` to their classes in the ultraproduct of the `S(G_n)`. Every relation of `G` holds in `G_n` for large `n`, so this is a homomorphism from `G`. Its image is in `C`, and `w` is not killed. So `w` is not in `R(G)`.

**Row 6.** The graph product `P` of the `S(G_v)` is in `C` by (C3); for an infinite graph it is a directed union of graph products over finite graphs. A homomorphism from the graph product of the `G_v` to a group in `C` kills each `R(G_v)`, so it factors through `P`. So `P` is the largest quotient in `C`. Free products are the case of a graph without edges.

**Row 7.** A homomorphism from `colim G_i` to a group `T` in `C` is a compatible family of homomorphisms `G_i -> T`. These are the same as compatible families `S(G_i) -> T`. This gives the first formula. For doubles let `T = S(G *_H G)` and let `i_1, i_2 : G -> T` be the two maps. They are injective, because folding the two copies gives a map from `G *_H G` to `G`, which is in `C`.
They agree on `H`, so they agree on `D`, by the definition of the dominion. So `T` is a quotient of `G *_D G`, and it follows that `T = S(G *_D G)`. If `i_1(g) = i_2(g')`, folding gives `g = g'`. Two homomorphisms `f_1, f_2` from `G` to a group in `C` that agree on `H` factor through `T`, so `f_1(g) = f_2(g)`. So `g` is in `D`.

**Row 8.** Let `(n, l)` be in `R(N x| L)`. The projection to `L` shows that `l` is in `R(L)`. For a characteristic subgroup `M` of finite index in `N` consider the homomorphism to the finite group `(N/M) x| Aut(N/M)`. It kills `(n, l)`, so `n` is in `M` and `l` acts trivially on `N/M`. The intersection of these `M` is trivial, because `N` is finitely generated and residually finite. So
`n = 1`, and `l` acts trivially on `N`. The inclusion `R(L) <= R(N x| L)` is clear.

**Row 9.** That `~` is an equivalence relation is clear, and `L` preserves it because `l b_x l^(-1) = b_(lx)`. Let `x ~ y` with `x != y`. In `S(W)` the image of `b_x` is that of `b_y`, which commutes with the image of `b'_x`. So the image of the copy of `B` at `x` is abelian, and by transitivity this holds at every place. So the map from `W` to `S(W)` factors through
`B^ab wr_X L`, and by the definition of `~` through `W' = B^ab wr_(X/~) L`. So `S(W)` is a quotient of `W'` in `C`, and since `W'` is a quotient of `W`, `S(W) = S(W')`.

**Row 10.** `C` is closed under wreath products with the regular action. For sofic groups this is due to Hayes and Sale (https://arxiv.org/abs/1608.02610, Theorem 1.1; also `gkp-wreath-permanence-theorem`), for hyperlinear groups it is `wreath-products-of-hyperlinear-are-hyperlinear`. If `L` is in `C`, `S(B) wr L` is in `C`, and every homomorphism from `B wr L` to a group in `C` factors through it. Let `L` be outside `C`, and let `r != 1` be in `R(L)`. For every `x` in `L` the elements `b_x` and `r b_x r^(-1) = b_(rx)` have the same image in `S(B wr L)`. So
row 9 applies, and `~` contains the relation "same coset of `R(L)`". So the map to `S(B wr L)` factors through `B^ab wr S(L)`, because `R(L)` acts trivially on the places of `L/R(L)` and is killed. This group is in `C`, because `B^ab` is abelian and `S(L)` is in `C`. So it is `S(B wr L)`.

**Row 11.** For an edge `e` let `a_e` and `b_e` be the embeddings of `G_e` in the groups of its two ends `o(e)` and `t(e)`. Fix a maximal tree. By Bass--Serre theory `G` is generated by the `G_v` and letters `t_e` with the relations `t_e a_e(c) t_e^-1 = b_e(c)` for `c in G_e`, and `t_e = 1` for `e` in the tree. The vertex groups embed in `G`.

*(F) If all `G_v` are in `C`, then `G` is in `C`.*
- Amalgams over a finite group: `elek-szabo-amalgams-over-amenable-subgroups-are-sofic` for sofic groups. For hyperlinear groups: N. Brown, K. Dykema and K. Jung, *Free entropy dimension in amalgamated free products*, https://arxiv.org/abs/math/0609080, Corollary 4.5.
- HNN extensions `<A, t | t c t^-1 = f(c), c in F>`: let `A_i = t^i A t^-i`. The kernel of the map to `Z` with `A -> 0`, `t -> 1` is the amalgam of the `A_i` along a line, where `t^(i+1) F t^-(i+1)` in `A_(i+1)` is identified with `t^i f(F) t^-i` in `A_i`. It is the increasing union of finite amalgams over finite groups, so it is in `C` by row 4. An extension of a group in `C` by `Z` is in `C`.
- Finite graphs are built by finitely many amalgams and HNN extensions. Infinite graphs are increasing unions of finite connected subgraphs, whose fundamental groups embed in `G`; use row 4 again.

*Every visible family gives a visible quotient.* Let `(K_v)` be a visible family. The embeddings `a_e`, `b_e` induce embeddings of `G_e/K_e` in the quotients at the two ends. Let `G_K` be the fundamental group of this graph of groups. It is in `C` by (F). By the presentation above it is the quotient of `G` by the normal closure `M` of all `K_v`. As `G_v/K_v` embeds in `G_K`, we have `M ∩ G_v = K_v`. So `R(G) <= M` and `R(G) ∩ G_v <= K_v`.

*The hidden part gives a visible family.* Let `R_v = R(G) ∩ G_v`. Then `G_v/R_v` embeds in `S(G)`, so it is in `C`. For `c in G_e` the elements `a_e(c)` and `b_e(c)` are conjugate in `G`, so one is in `R(G)` if and only if the other is. So `(R_v)` is a visible family.

*The formula.* By the second step `R_v <= K_v` for every visible family `(K_v)`, so `(R_v)` is the smallest one. The second step for `(R_v)` gives that `R(G)` is contained in the normal closure `M` of the `R_v`. As `M <= R(G)`, they are equal, and `S(G) = G/M` is the group described.

*How to find the family.*
- If the `R(G_v)` meet the edge groups only in 1, they form a visible family with all `K_e = 1`. Every visible family contains it, because `R(G_v) <= K_v` if `G_v/K_v` is in `C`.
- Let `F` have prime order and `F <= R(A)`. In a visible family `K_A` contains `R(A)`, so it contains `F`, so `K_B` contains `F`, too. The families with this property are the pairs of normal subgroups that contain `F` and have quotients in `C`. The smallest one is the pair of preimages of `R(A/<<F>>)` and `R(B/<<F>>)`. The edge group of the quotient is trivial.
- For an HNN extension this is the definition of a visible family for one loop.
- *Rounds.* Let `K_v^0 = R(G_v)`. For given `(K_v^i)` let `M_v` be the normal closure in `G_v` of `K_v^i` and, for every edge at `v`, of the image in `G_v` of the subgroup of `G_e` that the other end pulls back. Let `K_v^(i+1)` be the preimage of `R(G_v/M_v)`. If `K_v^i <= R_v` for all `v`, then `M_v <= R_v`, and since `G_v/R_v` is in `C`, `R(G_v/M_v) <= R_v/M_v`. So by induction all `K_v^i` are contained in `R_v`. All `G_v/K_v^i` are in `C`. So if for `i` the two pulled back subgroups agree on every edge, then `(K_v^i)` is a visible family, and it is the smallest. If they do not agree on `e`, then in round `i+1` both contain the subgroup that they generate, so at least one of the two gets larger, and none gets smaller in any round. A chain of subgroups of `G_e` has at most `log_2 |G_e|` proper steps.

  For `F` of prime order one round is enough. An example with two rounds: let `a in 2V` have order 2, `A = 2V x <b>` with `b` of order 2, `B` the alternating group on 5 letters, and `F = <a, b>`, identified with a Klein four-group in `B`. The pairs of pulled back subgroups are `(<a>, 1)`, then `(<a>, F)`, then `(F, F)`.

*The two hidden parts are not enough.* Brin's group `2V` is infinite, simple and finitely generated, and it is not hyperlinear, so not in `C` (Lean theorem `brinTwoV_not_isHyperlinear` in `GroupApproximation/TwoTapes/Main.lean`, see `brin-2v-trivial-maps-to-matrix-ideal-quotients`). Let `x_1, ..., x_n` be generators and `r_1, r_2, ...` a list of all relations, and let `P_j` be the group with these generators and the first `j` relations. `P_0` is free, so it is in `C`. If all `P_j` were in `C`, then `2V` would be in `C` by row 4. So there is `j` such that `P = P_j` is in `C` and `P/<<r>>` is not, where `r` is the image of `r_(j+1)`.
- If `r` has infinite order in `P`, let `D` be the infinite dihedral group, generated by `s` and `s'` of order 2. Let `B` be the amalgam of `P` and `D` with `r = (s s')^2`. As `(s s')^2 = s (s' s s')` is in the normal closure of `s`, we get `B/<<s>> = P/<<r>> * <s'>`.
- If `r` has finite order `k`, let `D` be a finite alternating group on at least 5 letters with an element `d` of order `k`, and `s in D` of order 2. Let `B` be the amalgam of `P` and `D` with `r = d`. As `D` is simple, `B/<<s>> = P/<<r>>`.

In both cases `B` is in `C`, as an amalgam over a cyclic group (same sources as in (F)), `s` has order 2 in `B`, and `B/<<s>>` is not in `C`. Let `a in 2V` have order 2, and `G = 2V *_F B` with `F = <a>`, `a = s`. Then `R(2V) = 2V`, because `2V` is simple and not in `C`, and `R(B) = 1`. The quotient of `G` by the normal closure of `2V` is `B/<<s>>`. It is not in `C`, so `R(G)` is larger than this normal closure.

**Rows 12 and 13, reduction.** Let `N` be normal in `G`. `R(G)N/N <= R(G/N)` always holds. Suppose that the quotient of `S(G)` by the image of `N` is in `C`. This quotient is `G/(R(G)N)`, so `R(G/N) <= R(G)N/N`. So it is enough to show that the quotient of a group *in `C`* by the image of `N` is again in `C`. The image of a finite normal, central or hypercentral subgroup is of the same kind.

**Row 13.** *Central `N` (Thom).* Let `G` be countable and hyperlinear and `Z` a central subgroup. There is a homomorphism `p` from `G` to the unitary group of a tracial ultraproduct `U` of matrix algebras with `tau(p(g)) = 0` for all `g != 1`. Let `E` be the von Neumann algebra generated by `p(Z)`. It is abelian and commutes with `p(G)`. If `g` is not in `Z`, then `tau(p(g) b) = 0` for all `b in E`, because this holds for `b = p(z)`.

Let `F` be a finite subset of `Q = G/Z`, and `s : Q -> G` a section with `s(1) = 1`. Let `Z_0` be the finite set of all `z in Z` with `s(q)s(q') = z s(qq')` for some `q, q' in F`. Let `eps > 0`. By the spectral theorem there are a projection `e != 0` in `E` and numbers `l_z` of absolute value 1 such that `||(p(z) - l_z)e|| <= eps` for all `z in Z_0`. For `g in G` let `u_g = p(g)e`. This is a homomorphism from `G` to the unitary group of `eUe`, and in the normalized trace of `eUe` the trace of `u_g` is 0 for all `g` outside `Z`.

Let `v_g` be the tensor product of `u_g` with its complex conjugate. Then `v` is a homomorphism, `||v_z - 1|| <= 2 eps` for `z in Z_0`, and `v_g` has trace 0 for `g` outside `Z`. Put `w(q) = v_(s(q))`. Then `w(1) = 1`, `||w(q)w(q') - w(qq')|| <= 2 eps` for `q, q' in F`, and the trace of `w(q)` is 0 for `q != 1`. The algebra `eUe` is an ultraproduct of matrix algebras, so its tensor product with its conjugate embeds in one, too, with its trace. As `F` and `eps` are arbitrary, `Q` is hyperlinear.

*Hypercentral `N`.* Let `Z_i(G)` be the upper central series, continued through all ordinals, and `N_i = N ∩ Z_i(G)`. Let `G` be hyperlinear. As `[N_(i+1), G] <= N_i`, the group `N_(i+1)/N_i` is central in `G/N_i`, so if `G/N_i` is hyperlinear, `G/N_(i+1)` is, too. If `i` is a limit ordinal, `G/N_i` is the direct limit of the earlier quotients, and row 4 applies.

**Row 12.** Let `N` be finite. For sofic groups use the reduction and `sofic-quotients-by-finite-normal-subgroups-are-sofic`. For hyperlinear `G` let `G_0` be the centralizer of `N`. It has finite index in `G`, and `G_0 ∩ N` is central in `G_0`. So `G_0/(G_0 ∩ N)` is hyperlinear by row 13. It is isomorphic to `G_0 N/N`, a subgroup of finite index in `G/N`. So `G/N` is hyperlinear by row 3.
Let `N` be a union of finite normal subgroups of `G`. As `N` is countable and the product of two finite normal subgroups is one, `N` is the union of an increasing sequence `N_i` of them. `G/N` is the direct limit of the `G/N_i`. By row 4 `R(G/N)` is the union of the images of the `R(G/N_i) = R(G)N_i/N_i`, so it is `R(G)N/N`.

**Row 14.** Let `R = Z[1/2]`, and let `K_0(R)`, `z(t)` and `K = K_0(R)/z(Z)` be as in `dyadic-de-cornulier-thom-group-is-nonsofic`. That `K` is not sofic is the hypothesis. The matrices `z(t) = I + t E_18` commute with all of `K_0(R)`, because the first and the last diagonal block are 1. `K_0(R)` is a countable linear group over a field, so its finitely generated subgroups are residually finite (Malcev), and it is sofic. `N = z(Z)` is infinite cyclic and central, and `K_0(R)/N = K`.

For the second example let `G` be the amalgam of `K_0(R)` and `N x Z/2` over `N`. It is sofic, as an amalgam of sofic groups over an amenable group (`elek-szabo-amalgams-over-amenable-subgroups-are-sofic`). `N` is central in both factors, so it is central in `G`, and `G/N = K * Z/2`. This free product has trivial center, because both factors are nontrivial. So the center of `G` is `N`. As `K` embeds in `G/N`, `G/N` is not sofic.

**Row 15.** First let `C` be the class of sofic groups. Let `Gamma < A` and `W` be as on the claim page; `SL_3(Z)` acts on the exponents of monomials. `A` maps to the finite groups `SL_3(F_2[(Z/m)^3]) x| SL_3(Z/m)`, and every element other than 1 survives for some `m`. So `A` is residually finite and in `C`, and `W` is not sofic (`kun-thom-nonsofic-wreath`, and in Lean as said there).

*`Q` visible, `G` not.* The sum of the groups of order 2 is an abelian normal subgroup of `W` with quotient `A`. As `W` is not in `C`, `R(W) != 1`.

*`G` visible, `Q` not.* Let `B` be the group of finitely supported functions `A -> Z/2`, and let `G = B x| A = (Z/2) wr A`, with `A` acting by left translation. For `f in B` let `s(f)` be the function on `A/Gamma` whose value at a coset is the sum of `f` over this coset. The map `s` is a homomorphism onto the group of finitely supported functions on `A/Gamma`, and it commutes with left translation. So `(f, a) -> (s(f), a)` is a homomorphism from `G` onto `W`. Its kernel `N` is the kernel of `s`, an elementary abelian 2-group.
`G` is residually finite. Let `(f, a) != 1`. If `a != 1`, a finite quotient of `A` separates it from 1. If `a = 1`, then `f != 0`, and there is a homomorphism `u` from `A` onto a finite group `U` that is injective on the support of `f`. Adding up over the fibres of `u` gives a homomorphism from `G` to the finite group `(Z/2) wr U`, and the image of `f` is not 0. So `R(G) = 1`, and `R(G/N) = R(W) != 1`.

*Hyperlinear groups.* Given the preprints behind `hyperlinear-rf-gluing-permanence-fails`, `W` is not hyperlinear, and both arguments hold word for word.

**Rows 14 and 15: which groups cannot occur.** (a) Let `N` be central in `G`, and suppose that `R(G/N) != R(G)N/N` for the class of sofic groups. The group on the right is always contained in the one on the left. Let `N'` be the image of `N` in `S(G)`. Then `S(G)/N' = G/(R(G)N)` is not sofic, since otherwise `R(G/N) <= R(G)N/N`. But `S(G)` is sofic, so it is hyperlinear, and `N'` is central, so `S(G)/N'` is hyperlinear by row 13. So it is a hyperlinear group that is not sofic. It does not contain `2V`, which is not hyperlinear (`brin-2v-trivial-maps-to-matrix-ideal-quotients`).

(b) Let `N` be an amenable normal subgroup of `G` with `G/N` in `C`, and let `H <= G` be a subgroup whose only amenable normal subgroup is 1. Then `H ∩ N` is amenable and normal in `H`, so it is trivial, and `H` embeds in `G/N`. So `H` is in `C`. The group `2V` is simple and contains a free group of rank 2, so its only amenable normal subgroup is 1. It is not in `C`, because it is not hyperlinear and sofic groups are hyperlinear. So `G` does not contain `2V`. QED
