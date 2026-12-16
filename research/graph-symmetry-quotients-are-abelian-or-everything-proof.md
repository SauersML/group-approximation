---
rg: 2
id: graph-symmetry-quotients-are-abelian-or-everything-proof
kind: route
title: "Cut a symmetry without flow into two rows of finite pieces, write each row as two commutators by infinite repetition, and note that the shift in this repetition is a permutation of loops, which dies in every small quotient"
target: graph-symmetry-quotients-are-abelian-or-everything
requires:
  - left-orderable-group-that-is-not-hyperlinear
---

The prerequisite is used only for the words "sofic" and "hyperlinear" in Corollary 3.

## 1. Conventions

`X` is a tree `T` with loops attached at vertices; every locally finite graph is proper homotopy equivalent to such a graph. `B` is the set of loops, each with an orientation, and `b in B` is attached at the vertex `v_b`. `[p,q]` is the shortest path in `T`. For an infinite rank graph `B` is infinite. A subgraph is *full* if it contains all loops at its vertices. `E_l` is the set of ends that are accumulated by loops. A component of the complement of a finite full connected subgraph `K` is joined to `K` by exactly one edge of `T`. For such a component `W` let `r_W` be the vertex of `K` at this edge, and `W' = W + r_W`, the graph `W` with this edge and the vertex `r_W`.

For a finite full connected subgraph `K` let `V_K` be the set of all classes `[f]` in `PMap(X)` such that `f` and a representative `g` of the inverse are the identity on `K` and map every component of `X - K` to itself, and `fg`, `gf` are properly homotopic to the identity by homotopies that fix `K` and keep every component in itself. These are open subgroups and a basis of neighbourhoods of the identity (Algom-Kfir and Bestvina, Section "Clopen subgroups"). We also allow `K` empty; then `V_K = PMap(X)`, and `W' = W = X`.

For a finite connected subgraph `S` let the *frontier* of `S` be the set of its vertices at which edges outside `S` begin. `G_S` is the group of all classes of maps that are the identity outside `S` and on `S` are a homotopy equivalence `S -> S` relative to the frontier.

**(1.1)** *`G_K` commutes with `V_K`.* Let `x` be the identity outside `K`, with `x(K)` in `K`, and let `v` be the identity on `K` and preserve the components of `X - K`. Then `xv = vx`, pointwise.

**(1.2)** *`PMap_c(X)` is normal in `PMap(X)`, and it is the union of the groups `G_K`, `K` finite, full, connected.* Let `x` have compact support `C`, and let `g'` be an inverse of `g` up to proper homotopy. Outside the compact set `g'^(-1)(C)` the map `g x g'` agrees with `g g'`, which is properly homotopic to the identity. By the homotopy extension property `g x g'` is properly homotopic to a map with compact support. Now let `K` be so large that it contains `C` and `x(K)` is in `K`. Then `x` fixes the frontier of `K`. Let `*` be a point of the frontier. The homomorphism `pi_1(X,*) -> pi_1(K,*)` that kills all loops outside `K` maps `x_*(pi_1(X,*)) = pi_1(X,*)` onto `x_*(pi_1(K,*))`, because a loop outside `K` is mapped by `x` to a conjugate of itself. So `x: K -> K` induces an automorphism of `pi_1(K,*)`. So it is a homotopy equivalence, and since it fixes the finite set of frontier vertices, it is one relative to this set.

**(1.3)** *Splitting.* Let `K` be finite, full, connected or empty, and let `y` be in `V_K` and in `PMap_c(X)`. Then `y` is the product of commuting elements `y_W`, one for each component `W` of `X - K`, with `y_W in G_S` for every sufficiently large finite connected subgraph `S` of `W'` that contains `r_W` and all loops at its other vertices. If `W` has rank 0, then `y_W = 1`.
If `K` is empty, this is (1.2). Otherwise let `f` represent `y` as in the definition of `V_K`, let `y_W` be `f` on `W` and the identity elsewhere, and let `H` be a proper homotopy from `f` to a map with compact support. The preimage of `K` under `H` is compact. So for all points `p` of `W` outside a finite subgraph the track of `p` under `H` stays in `W`. We use `H` on these points, and extend this homotopy over the rest of `W'`, a finite graph, with `r_W` fixed and values in `W'`. So `y_W` is properly homotopic to a map with compact support that maps `W'` to itself and fixes `r_W`. The rest is the argument of (1.2) with `* = r_W`. If `W` has rank 0, then `S` is a tree, and every map `S -> S` that fixes the frontier is homotopic to the identity relative to the frontier.

**(1.4)** *Infinite products.* Let `(S_j)` be a family of finite connected subgraphs such that every compact set meets only finitely many of them, and two of them have at most frontier vertices in common. Then the product of the groups `G_(S_j)` acts: we get a homomorphism from the full direct product to `PMap(X)`. Its image is in `Q(X)`: given `K`, an infinite product differs from a finite partial product only by factors with `S_j` disjoint from `K`, and `S_j` is connected; so the quotient of the two is in `V_K`.

**(1.5)** *Coordinates on `G_S`.* Let `S` be finite and connected, `r` a frontier vertex of `S`, and `F_S = pi_1(S,r)`, a free group on the loops of `S`. An element `u` of `G_S` is given by the automorphism `a = u_*` of `F_S`, and for each frontier vertex `q` other than `r` by the element `w_q in F_S` with `u([r,q]) = w_q [r,q]`. All pairs `(a,w)` occur, and they determine `u`. We have `(a,w)(a',w') = (aa', a(w')w)`. Write `P(w) = (1,w)` and `a` for `(a,1)`. Then

    (a,w) = P(w) a,     P(w) P(w') = P(w'w),     a P(w) a^(-1) = P(a(w)).

**(1.6)** *Maps that fix the tree.* An automorphism `a` of `pi_1(X,*)`, the free group on `B`, gives a map `f_a` that is the identity on `T` and maps `b` to the reduced form of the path `[v_b,*] a(b) [*,v_b]`. Let `A_T` be the set of all `a` such that `f_a` and `f_(a^(-1))` are proper. Two paths with the same ends that are homotopic have the same reduced form, and it runs inside the image of each of them. So `f_a f_b` and `f_(ab)` are properly homotopic for `a, b in A_T`. So `A_T` is a group, and it acts on `X` up to proper homotopy. It fixes all ends. Two kinds of elements are used.

- Let `B_i` be disjoint finite subsets of `B` such that every compact set meets only finitely many of the convex hulls of the sets `{v_b : b in B_i}` in `T`. For `a_i in Aut(F(B_i))` the product of the `a_i` is in `A_T`. By the argument of (1.4) its class is in `Q(X)`. If `B_i` is the set of loops of `S`, then `a_i` is the element `(a_i,1)` of (1.5), whatever base point is used.
- A permutation `s` of `B` is in `A_T` if every compact set meets only finitely many of the paths `[v_b, v_(s(b))]`.

## 2. Two rows of pieces

Let `g in Q(X)`. We construct finite full connected subgraphs, `K_0` empty, `K_1`, `K_2`, ..., each contained in the next one, with union `X`, and elements `v_i in V_(K_i)`, with `v_0 = g^(-1)` and `g v_i in PMap_c(X)` for all `i`. If `K_i` is given, `i >= 1`, then `v_i` exists, because `g` is in the closure of `PMap_c(X)`. Put

    d_k = v_(2k-1) v_(2k-2)^(-1),     c_k = v_(2k-1)^(-1) v_(2k)     (k >= 1).

Both are in `PMap_c(X)`: `c_k = (g v_(2k-1))^(-1) (g v_(2k))`, and `d_k = g^(-1) (g v_(2k-1)) (g v_(2k-2))^(-1) g`, and we use (1.2). Moreover `d_k` is in `V_(K_(2k-2))` and `c_k` is in `V_(K_(2k-1))`. We choose `K_(2k)` after `d_k`, so large that `d_k in G_(K_(2k))`, and `K_(2k+1)` after `c_k`, so large that `c_k in G_(K_(2k+1))`.

*Claim.* `c_1 ... c_m d_1 ... d_m = g v_(2m)`. For `m = 0` this is `1 = g v_0`. In the step from `m - 1` to `m`, the element `c_m in V_(K_(2m-1))` commutes with `d_1, ..., d_(m-1)`, which lie in `G_(K_(2m-2))`. So the left side is

    g v_(2m-2) c_m d_m = g v_(2m-2) v_(2m-1)^(-1) v_(2m) d_m = g d_m^(-1) v_(2m) d_m = g v_(2m),

since `v_(2m) in V_(K_(2m))` commutes with `d_m in G_(K_(2m))`.

Let `c` be the product of all `c_k` and `d` the product of all `d_k`. By (1.3) and the choice of the `K_i` these are infinite products as in (1.4). For `m` to infinity we get `g = c d`.

*The pieces.* We describe a *row*: `y = c` with `L_k = K_(2k-1)` and `y_k = c_k`, or `y = d` with `L_k = K_(2k-2)` and `y_k = d_k`. So `L_1`, `L_2`, ... are increasing, `y_k in V_(L_k)`, and `y_k in G_(L_(k+1))`. So the order of the choices is `K_1, v_1, d_1, K_2, v_2, c_1, K_3, v_3, d_2, K_4, ...`, where (R1) and (R2) below for the pieces of `d_k` are conditions on `K_(2k)`, and for the pieces of `c_k` conditions on `K_(2k+1)`. We choose all `K_i` such that `K_1` contains a loop, and such that every component of `X - K_i` has rank 0 or infinite rank: a component of finite rank becomes one of rank 0 if we add its loops. Let `J` be the set of all pairs `j = (k,W)`, where `W` is a component of `X - L_k` of infinite rank. By (1.3) `y_k` is the product of elements `y_j in G_(S_j)`, `j = (k,W)`, where `S_j` is a finite connected subgraph of `W'` that contains `r_W` if `L_k` is not empty. We are free to choose `L_(k+1)` after the `S_j`. So we may assume:

- (R1) There is a finite connected subgraph `S_j^+` of `W'` that contains `S_j` and all loops at its vertices other than `r_W` (at all its vertices if `L_k` is empty), and that has more loops outside `S_j` than `S_j` has frontier vertices. It is contained in `L_(k+1)`.
- (R2) Every component of infinite rank of the complement of the union of `L_k` and all `S_j^+`, `j = (k,W)`, has a loop in `L_(k+1)`. These loops are called *free*. They belong to no `S_j^+`, also not to later ones.

By (R2) every neighbourhood of an end in `E_l` contains infinitely many free loops. Every compact set meets only finitely many `S_j^+`, and two of them have at most frontier vertices in common.

*Base points.* If `L_k` is not empty, let `r_j^+ = r_j = r_W`; this is a frontier vertex of `S_j` and of `S_j^+`. If `L_k` is empty, let `r_j^+` be a frontier vertex of `S_j^+` and `r_j` the vertex of `S_j` that is closest to it; then `r_j` is a frontier vertex of `S_j`. For a vertex `v` of `S_j^+` let `q(v)` be the last vertex of the path `[r_j,v]` that lies in `S_j`. So `q(r_j^+) = r_j`.

## 3. Each row is a product of two commutators

Fix a row `y`, the product of the `y_j`, `j in J`.

**The words.** Let `y_j = (a,w)` in the coordinates (1.5) of `S_j`, with base point `r_j`; put `w_(r_j) = 1`. The free groups `F_(S_j)` and `F_(S_j^+)` are the free groups on the loops of `S_j` and of `S_j^+`, whatever base point is used, since base points are joined by paths in `T`. In the coordinates of `S_j^+`, with base point `r_j^+`, the same element is `(a_j, w^+)`: here `a_j` is `a` on the loops of `S_j`, it maps a loop `b` of `S_j^+` outside `S_j` to `w_q b w_q^(-1)` with `q = q(v_b)`, and `w^+_(q') = w_q` with `q = q(q')` for every frontier vertex `q'` of `S_j^+` other than `r_j^+`. For each frontier vertex `q` of `S_j` choose a loop `z_q` of `S_j^+` outside `S_j`, different ones for different `q`. Let `h_j` be the automorphism of `F_(S_j^+)` that maps `z_q` to `z_q w_q` for all `q` and fixes all other loops; it exists because `w_q` is a word in the loops of `S_j`. Let `C_j = P(z)`, with the word `z_(q(q'))` at each frontier vertex `q'` of `S_j^+` other than `r_j^+`. By (1.5)

    h_j C_j h_j^(-1) C_j^(-1) = P(h_j(z)) P(z^(-1)) = P(z^(-1) z w^+) = P(w^+).

Let `h`, `C` and `a` be the products of all `h_j`, all `C_j` and all `a_j`. They are in `Q(X)` by (1.4), and

    y = [h,C] a.

**The automorphisms.** Let `B_j` be the set of loops of `S_j^+`. For each `j = (k,W)` choose an end `e_j in E_l` of `W`. Choose disjoint infinite sets `D_j` in `B` such that `D_j` consists of `B_j` and of free loops in `W`, and such that every neighbourhood of `e_j` contains all but finitely many elements of `D_j`. This is possible, one loop after the other, since there are infinitely many free loops near every end in `E_l`. Let `t_j` be a permutation of `D_j` that has infinitely many cycles, all of them infinite, such that different elements of `B_j` are in different cycles.

*Properness.* Let `K` be compact and connected. Only finitely many `W` with `j = (k,W) in J` meet `K`. The hull of `D_j` lies in `W`, or in `X` if `L_k` is empty. For each of the finitely many remaining `j`, all but finitely many elements of `D_j` lie in one component of `X - K`, the one of `e_j`. So for every element `s` of the direct product `M` of the groups `Sym(D_j)` only finitely many paths `[v_b,v_(s(b))]` meet `K`, and `M` is a subgroup of `A_T`. In the same way, the sets `t_j^i(B_j)`, `i` an integer, `j in J`, are finite and disjoint, and only finitely many of their hulls meet `K`.

*`M` is in `Q(X)`.* Let `s = (s_j) in M` and let `K` be finite, full and connected. For the finitely many `j` for which the hull of `D_j` meets `K` let `U_j` be the component of `X - K` that belongs to `e_j`, and let `Z_j` be the finite set of all `b in D_j` such that `b` or `s_j(b)` is not in `U_j`. Let `p_j` be a permutation of the finite set `Z_j + s_j(Z_j)` that agrees with `s_j` on `Z_j`, and let `p` be the product of the `p_j`. Then `p^(-1) s` fixes the elements of `Z_j`, and maps `D_j - Z_j` to itself; and `D_j - Z_j` lies in `U_j`. So `p^(-1) s` is in `V_K`, and `p` has compact support.

*Infinite repetition.* Let `t` be the product of the `t_j`, and let `a^` be the product of all `t_j^i a_j t_j^(-i)` with `i >= 0`, `j in J`. This is an element of the first kind in (1.6): the factor with the numbers `i, j` is an automorphism of the free group on `t_j^i(B_j)`. So `a^ in Q(X)`, and

    a = a^ (t a^ t^(-1))^(-1) = [a^, t].

So `y = [h,C] [a^,t]` with `h, C, a^, t in Q(X)`, and `g = cd` is a product of four commutators. This is part 1 of the theorem.

## 4. Small quotients

Let `N` be a normal subgroup of `Q(X)` such that `Q(X)/N` does not contain a copy of some countable group `G`. We show `N = Q(X)`.

Let `g in Q(X)`, and use the notation above for one of its two rows. Choose bijections from the natural numbers to all `D_j`. They give an injective homomorphism `Delta: Sym(N) -> M`, which acts on all `D_j` at the same time. The group `G` acts freely on the countable set `G x N`, by left multiplication on the first factor. So `G` is a subgroup of `Sym(N)`, and each of its elements other than 1 moves infinitely many points. The composition `G -> Sym(N) -> M -> Q(X)/N` is not injective. So `N` contains `Delta(s)` for some `s` that moves infinitely many points. The normal subgroups of `Sym(N)` are 1, the group of even finitary permutations, the group of finitary permutations, and `Sym(N)` (Schreier and Ulam 1933; Baer 1934). So `N` contains `Delta(Sym(N))`. Let `s_0` be a permutation of the natural numbers with infinitely many cycles, all of them infinite. In each `Sym(D_j)` the image of `s_0` is conjugate to `t_j`. So `Delta(s_0)` is conjugate to `t` in `M`. As `M` is in `Q(X)`, we get `t in N`.

So `[a^,t]` is in `N`. This argument works for every family `(a_j)`: *for all families of finite connected subgraphs `S_j^+` as in Section 2 and all `a_j in Aut(F_(S_j^+))` the product of the `a_j` is in `N`*, because `t` depends only on the sets `B_j`. In particular the product `h` of the `h_j` is in `N`. So `[h,C]` is in `N`, and `y` is in `N`. The same holds for the other row, and `g in N`. This is part 2. []

## 5. The corollaries

*Corollary 1.* Let `f` have the kernel `N`. If `N` contains `Q(X)`, then `f` factors through `PMap(X)/Q(X) = Z^A`. If not, then `N n Q(X)` is a normal subgroup of `Q(X)` other than `Q(X)`, and `Q(X)/(N n Q(X))` is a subgroup of the image of `f`.

*Corollary 2.* `Z^A` is abelian, so the commutator subgroup is in `Q(X)`; by part 1 it contains `Q(X)`.

*Corollary 3.* If `f(Q(X))` is not trivial, it contains every countable group, also one without the property `P`. For the examples: no countable group contains all countable groups, because there are uncountably many finitely generated groups up to isomorphism, and a countable group has only countably many finitely generated subgroups. Countable subgroups of residually finite groups are residually finite. A finitely generated subgroup of a compact group, or of a group of matrices of finite size over a field, is residually finite (Peter and Weyl; Malcev), and there are finitely generated groups that are not. Left-orderable groups have no torsion. A group that is not hyperlinear is not sofic. Finally, every countable abelian group is sofic, so `Z^A` itself has the property in the last sentence. []
