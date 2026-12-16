---
rg: 2
id: sofic-mod-abelian-iff-free-mod-n-prime-is-sofic-proof
kind: route
title: Record the flow of a word in the Cayley graph of the quotient, with the orbits of the amenable kernel as names of the vertices
target: sofic-mod-abelian-iff-free-mod-n-prime-is-sofic
requires:
  - visible-quotient-permanence-table
  - amenable-quotient-preserves-metric-approximability
---

`F` is free on the countable set `X`, `N` is normal in `F`, and `Q = F/N`. We write `u ~ v` if `uN = vN`.

**Flows.** Let `Gamma` be the Cayley graph with vertices `Q` and an edge `(q, x)` from `q` to `xq` for `q in Q`, `x in X`. A word `w = s_k ... s_1` in the letters and their inverses is read from right to left. It gives the path from 1 through the images of its suffixes `s_j ... s_1`. Let `c(w)` be the flow of this path: a finitely supported integer function on the edges, the number of forward passages minus the number of backward passages. It depends only on the element `w` of `F`. The group `N` is the fundamental group of `Gamma`, and `c` is its abelianization `N -> H_1(Gamma)`. If `c(w) = 0`, the path is closed, so `w in N`. Hence

(M1) `c(w) = 0` if and only if `w in N'`.

(M2) For a prime `p`, `c(w) = 0` modulo `p` if and only if `w in N'N^p`. Indeed, if `c(w) = 0` modulo `p`, its boundary, the endpoint minus the starting point, is 0 modulo `p`, so the path is closed. And `H_1(Gamma)` is the kernel of a homomorphism from the free abelian group of all flows to a torsion-free group, so a cycle that is `p` times a flow is `p` times a cycle.

**Tiles.** Let `L <= N` be normal in `F` with `F/L` sofic and `N/L` amenable. As `F` is free and `F/L` is sofic, there are homomorphisms `f_i : F -> Sym(D_i)`, `D_i` finite, such that for every `w` the fraction of the points fixed by `w` tends to 1 if `w in L` and to 0 if `w` is not in `L`. We write `wa` for `f_i(w)(a)`.

*Lemma.* Let `E` be a finite subset of `N` and `delta > 0`. There is a finite `K <= N` (a subset) such that for all large `i` there is a map `T` from `D_i` to a finite set with
- (t1) `T(ea) = T(a)` for all `e in E`, for all but `delta |D_i|` points `a`;
- (t2) if `T(a) = T(b)`, then `b = ka` for some `k in K`.

*Proof.* This is the theorem of Ornstein and Weiss for sofic approximations of the amenable group `N/L` (G. Elek and E. Szabo, *Sofic representations of amenable groups*; D. Kerr and H. Li, *Soficity, amenability, and dynamical entropy*, Lemmas 4.5 and 4.6). It gives finite sets `K_1, ..., K_r` in `N`, almost invariant under `E` modulo `L` and independent of `i`, and for all large `i` disjoint subsets of `D_i` that cover almost all of `D_i`, each of which is almost all of a set `K_j b`, on which `k -> kb` is injective. Let `T` be constant on each of these subsets, with different values, and let it take a new value at every other point. Two points of one subset are `kb` and `k'b`, and `k'b = (k' k^-1) kb`. So (t2) holds for the union `K` of all `K_j K_j^-1`. For (t1), let `e in E`. For most `k in K_j` there is `k' in K_j` with `ek in k'L`, and then `ekb = k'b` for almost all points `b`. So `e` maps most points of each subset into the same subset. QED

**Proposition.** Let `L <= N` be normal in `F` with `F/L` sofic and `N/L` amenable. Then `F/(L ∩ N')` is sofic, and so is `F/(L ∩ N'N^p)` for every prime `p`.

*Proof.* Let `w_1, ..., w_n` be words of length at most `r`, let `X_0` be the finite set of their letters, and let `U` be the finite set of all their suffixes, with 1. Let `E` be the set of all `u v^-1` with `u, v in U` and `u ~ v`. Take `K` and `T` from the lemma for a small `delta`, and let `B` be the set of values of `T`. Let `m > r`, or `m = p` for the second statement. Let `F` act on the finite set `D_i x (Z/m)^(B x X_0)` by

    x (a, v) = (xa, v + [T(a), x])   for x in X_0,     x (a, v) = (xa, v)   for the other x,

where `[b, x]` is the basis vector. These are permutations. Consider a point `a` with these two properties.
- (p1) If `u, v in U` and `u ~ v`, then `T(ua) = T(va)`.
- (p2) If `u, v in U` and not `u ~ v`, then `T(ua) != T(va)`.

By (t1), applied to `e = u v^-1` and the point `va`, (p1) fails for at most `|U|^2 delta |D_i|` points. If (p2) fails for `u, v`, then `va = kua` for some `k in K`, by (t2), so `a` is fixed by `v^-1 k u`. This element is not in `N`, because `k in N` and not `u ~ v`. So it is not in `L`, and the fraction of such points `a` tends to 0 for `i -> infinity`; the number of the elements `v^-1 k u` does not depend on `i`.

For such a point `a` let `t(q) = T(ua)` if `q` is the image of `u in U`. The map `t` is well defined and injective. Let `w` be one of the words. By induction on its length, `w (a, v) = (wa, v + t_*(c(w)))`, where `t_*` replaces the edge `(q, x)` by `[t(q), x]`. (A letter `x^-1` that leads from `q` to `x^-1 q` subtracts `[T(x^-1 u a), x]`, and `x^-1 u` is again a suffix.)
- Let `w in L ∩ N'`. Then `wa = a` for almost all `a`, and `c(w) = 0`. So `w` fixes almost all points.
- Let `w` be outside `L`. Then `wa != a` for almost all `a`, so `w` moves almost all points.
- Let `w in L` be outside `N'`. Then `c(w) != 0` by (M1), and its values have absolute value at most `r < m`. As `t` is injective, `t_*(c(w))` is not 0 modulo `m`. So `w` moves almost all points.

As the words and the errors are arbitrary, `F/(L ∩ N')` is sofic. For `m = p` use (M2) in place of (M1). QED

**Theorem 1.** *1 implies 2:* take `G = F/N^(d)` and `M = N/N^(d)`. *2 implies 3* is clear. *3 implies 1:* replace `G` by the preimage of `Q` and `M` stays the same; so `Q = G/M`. As `F` is free, the map `F -> Q` lifts to a homomorphism `F -> G`. Let `L` be its kernel. Then `L <= N`, `F/L` is a subgroup of `G`, so it is sofic, and `N/L` is isomorphic to a subgroup of `M`. So `N^(d) <= L`. For `j >= 0` let `L_j = L ∩ N^(j)`. We show that `F/L_j` is sofic for all `j`. For `j = 0` this is known. The group `N^(j)/L_j` is isomorphic to a subgroup of `N/L`, so it is amenable. The proposition for the pair `L_j <= N^(j)` shows that `F/(L_j ∩ N^(j+1)) = F/L_(j+1)` is sofic. For `j = d` this is `F/N^(d)`.

For the statement with `p`: if `M` is an elementary abelian `p`-group, then `N'N^p <= L`, and the second part of the proposition applies. Conversely `N/N'N^p` is elementary abelian.

*Example.* `W` is a quotient of a residually finite group by an elementary abelian 2-group, by the proof of row 15 of `visible-quotient-permanence-table`.

**Theorem 2.** A sofic group is in `A_d`, with `M = 1`; `W` is in `A_1` by the example. Subgroups: condition 3. Products: `(G_1 x G_2)/(M_1 x M_2)`.

*Limits.* Let the normal subgroups `N_i` of `F` converge to `N`: every `w in F` is in `N_i` for all large `i` if it is in `N`, and outside `N_i` for all large `i` if it is not. Then `N_i'` converges to `N'`. For if `w in N'`, then `w` is a product of commutators of finitely many elements of `N`, which are in `N_i` for large `i`. If `w` is not in `N'`, then its flow is not 0. The flow depends only on which suffixes of `w` are congruent modulo `N`, and for large `i` the same are congruent modulo `N_i`. So `w` is not in `N_i'`. By induction `N_i^(d)` converges to `N^(d)`. Limits of sofic groups are sofic, so `F/N^(d)` is sofic if all `F/N_i^(d)` are.

*Unions.* Let `Q` be the union of an increasing sequence of subgroups `Q_i` in `A_d`. Let `F` be free on generators `x_1, x_2, ...` that are mapped onto generators of `Q`, let `F_i` be generated by `x_1, ..., x_i`, and `N_i = N ∩ F_i`. The group `F_i/N_i` lies in some `Q_j`, so it is in `A_d`. We have `F_i ∩ N' = N_i'`, because the flow of a word in `F_i` is the same in the Cayley graph of `F_i/N_i`, which is a subgraph of `Gamma`. By induction `F_i ∩ N^(d) = N_i^(d)`. So `F/N^(d)` is the union of the sofic groups `F_i/N_i^(d)`.

*Amenable quotients.* Let `P` be normal in `Q`, `P in A_d` and `Q/P` amenable. Let `F_0` be the preimage of `P` in `F`. It is free, and `P = F_0/N`. So `F_0/N^(d)` is sofic. It is normal in `F/N^(d)` with quotient `Q/P`, so `F/N^(d)` is sofic (`amenable-quotient-preserves-metric-approximability`).

**Theorem 3.** Let `A = N/N'`, a free abelian group, since it is a subgroup of the group of flows. For `u in F` and `w in N` the flow of `u w u^-1` is the flow of `w`, moved by right multiplication of the vertices by the image of `u^-1`. So `Q` acts on `A` by a free permutation of the edges.

(a) Let `g in A`, `g != 0`. An element of `Q` that fixes `g` permutes the finite support of `g`. As `Q` acts freely on the edges, the stabilizer `Q_g` is finite. The centralizer of `g` contains `A`, and its quotient by `A` is `Q_g`. So it is virtually abelian.

(b) *If `C <= F/N'` is a subgroup with `C ∩ A = 1`, then `C` is free.* Let `E` be the preimage of `C A/A <= Q` in `F`. It is free, and `C` gives a homomorphism `s : E/N -> E/N'` that is a section of `E/N' -> E/N`. Let `1 -> B -> P -> E/N -> 1` be an extension with `B` abelian. As `E` is free, there is a homomorphism `E -> P` over `E/N`. It maps `N` to `B`, so it kills `N'`. Its composition with `s` is a section of `P -> E/N`. So `H^2(E/N; B) = 0` for all modules `B`. So `E/N` has cohomological dimension at most 1, and it is free by the theorem of Stallings and Swan. And `C` is isomorphic to `E/N`.

(c) *No torsion.* Let `g != 1` have finite order. `A` has no torsion, so `<g>` meets `A` only in 1, and `<g>` is free by (b), a contradiction.

(d) Let `g` be outside `A`, with centralizer `C`. If the image of `g` in `Q` has finite order `n`, then `g^n in A`, and `g^n != 1` by (c). `C` lies in the centralizer of `g^n`, so it is virtually abelian by (a). If the image has infinite order, then no element of `A` other than 0 is fixed by `g`, by (a). So `C ∩ A = 1`, and `C` is free by (b). It has the element `g != 1` in its center, so it is infinite cyclic.

**Corollary.** Suppose that some countable group `Q` is not a quotient of a sofic group by an abelian normal subgroup. Embed `Q` in a group `F/N` with `F` free of rank 2 (Higman, Neumann and Neumann). By condition 3 of Theorem 1, `F/N` is not in `A_1`. So `F/N'` is not sofic, and Theorem 3 gives the other properties. Conversely, if `F/N'` is not sofic, then `F/N` is not in `A_1`, by Theorem 1. The same argument shows that rank 2 is enough for the open question.

*Finite quotients, for the section on attempts.* Let `Q` have no finite quotient other than 1, and let `h` be a homomorphism from `F/N'` onto a finite group `H`. Then `H/h(A)` is a finite quotient of `Q`, so it is trivial, and `H = h(A)` is abelian. QED
