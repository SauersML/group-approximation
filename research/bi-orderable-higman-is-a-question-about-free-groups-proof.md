---
rg: 2
id: bi-orderable-higman-is-a-question-about-free-groups-proof
kind: route
title: "Order a group on a tree by a free normal subgroup and its lower central series; then check the edges of the rope trick"
target: bi-orderable-higman-is-a-question-about-free-groups
requires: []
---

`[g,h] = g h g^-1 h^-1`; all actions are from the left. A *bi-order* is a total order that is invariant under multiplication from both sides. It is given by its positive elements: they are closed under products and conjugation, and for `w != 1` exactly one of `w, w^-1` is positive. "`L/U` is ordered" means: there is a total order on the set of cosets `lU` that is invariant under `L`.

## 0. Ordered cosets

- (O1) If `U` is normal in `L` and `L/U` has a left-invariant order, then `L/U` is ordered.
- (O2) If `U <= V <= L`, and `V/U` and `L/V` are ordered, then `L/U` is ordered. (Compare first in `L/V`, then inside one coset `lV` after multiplication by `l^-1`.)
- (O3) If `L = K x| U`, and `K` has a left-invariant order that is preserved by conjugation with `U`, then `L/U` is ordered. (`L/U` is `K` as a set; `K` acts by multiplication and `U` by conjugation.)
- (O4) If `L` acts on a totally ordered set and preserves the order, and `U` is the stabilizer of a point, then `L/U` is ordered. In particular, if `L/U` is ordered and `L_1 <= L`, then `L_1/(L_1 n l U l^-1)` is ordered for every `l in L`.
- (O5) (Antolin, Dicks and Sunic, [arXiv:1503.01736](https://arxiv.org/abs/1503.01736), theorem on fundamental groups of graphs of groups.) Let `L` be the fundamental group of a graph of groups, finite or infinite. If `L_v/L_e` is ordered for every vertex `v` and every edge `e` at `v`, then `L/L_v` is ordered for every vertex `v`.

**Lemma 0.** Let `L` be bi-orderable, `U <= L`, and let `L/U` be ordered. Let `Q = <L, x | x u = u x, u in U>`. Then `Q` is bi-orderable, `Q/L` is ordered, and `Q = Fr(L/U) x| L`, where `Fr(L/U)` is the free group with basis `x_(lU) = l x l^-1`, on which `L` acts by permuting the basis.

*Proof.* The last statement is clear: the two groups have homomorphisms to each other that are inverse to each other. Embed `Fr(L/U)` by `x_y -> 1 + X_y` into the ring of power series with integer coefficients in noncommuting variables `X_y`, `y in L/U` (Magnus). Order the monomials of each degree lexicographically. Call `w != 1` positive if in the part of `w - 1` of lowest degree the smallest monomial has a positive coefficient. This is a bi-order that is preserved by `L`. So `Q` is bi-orderable (first compare in `L`), and `Q/L` is ordered by (O3). QED

## 1. Proof of Theorem 2

Let `T` be the tree. `Phi` acts freely on `T`, so it is a free group. Let `A = Phi/[Phi,Phi]`. It is the first homology group of the graph `T/Phi`, that is, the kernel of the boundary map from `Z[E/Phi]` to the free abelian group on the vertices of `T/Phi`: an element `phi` goes to the image of the path from a vertex `v` to `phi v`, for any `v`. For `k in K` the path from `v` to `k phi k^-1 v` is `k` applied to the path from `k^-1 v` to `phi k^-1 v`. So the inclusion `A <= Z[X]`, `X = E/Phi`, respects the actions of `K`; it acts on `A` by conjugation, and on `X` by permutations that preserve the order.

Let `gamma_n` be the lower central series of `Phi`. For a free group `gamma_n/gamma_(n+1)` is the part of degree `n` of the free Lie ring on `A`. This is a subgroup of the `n`-th tensor power of `A`, and everything is natural in `A`. As `A` and `Z[X]` are free abelian, the `n`-th tensor power of `A` is a subgroup of that of `Z[X]`, which is `Z[X^n]`. So `gamma_n/gamma_(n+1)` is embedded in `Z[X^n]`, compatibly with `K`. Order `X^n` lexicographically. Call an element of `Z[X^n]` positive if the coefficient at the smallest element of `X^n` that occurs is positive. This is an order of the abelian group `Z[X^n]` that is preserved by `K`.

The intersection of all `gamma_n` is trivial. Call `1 != w in Phi` positive if its image in `gamma_n/gamma_(n+1)` is positive, where `w in gamma_n` and `w` is not in `gamma_(n+1)`. Products of positive elements are positive: if `w in gamma_n` and `w' in gamma_n'` with `n <= n'`, the image of `ww'` in `gamma_n/gamma_(n+1)` is that of `w`, or the sum of two positive elements; the case `n > n'` is the same. Conjugation with elements of `K` preserves positive elements. So this is a bi-order of `Phi` that is preserved by `K`. Now call an element of `K` positive if its image in `K/Phi` is positive, or if it is in `Phi` and positive there. QED

## 2. If C embeds, then R is well placed

Let `C = F/R` be a subgroup of a finitely presented bi-orderable group `D`, and `phi : F -> C <= D` the projection. Let `H = F x D`, with `F = F x 1`, and `L = {(f, phi(f)) : f in F}`. Then `H` is finitely presented and bi-orderable, `L` is finitely generated, and `L n F = R`. As `H = (1 x D) x| L`, and conjugation with elements of `L` preserves a bi-order of `D`, `H/L` is ordered by (O3).

## 3. If R is well placed, then C embeds

Let `F <= H` and `L` be as in the definition, let `C = F/R` be bi-orderable, and `phi : F -> C` the projection.

**Step 0. We may assume that `H/F` is ordered too.** Replace `H` by `H x F`, `F` by the diagonal `{(f,f)}`, and `L` by `L x F`. The intersection is `{(f,f) : f in R}`; `(H x F)/(L x F) = H/L` is ordered; and `H x F = (H x 1) x| {(f,f)}`, so (O3) applies.

**Step 1. The group H'.** Let `H' = <H, t | t l = l t, l in L>`. It is finitely presented, since `L` is finitely generated, and it is bi-orderable by Lemma 0. Let `L'` be generated by `F` and `t F t^-1`. By the normal form in HNN extensions `L'` is the amalgamated product of `F` and `t F t^-1` over `R = t R t^-1`, since `F n L = R`.

*`H'/L'` is ordered.* Let `Y = H/L`. By Lemma 0, `H' = Fr(Y) x| H`. Let `H_F = Fr(Y) x| F`. Then `H'/H_F = H/F` is ordered by Step 0. By (O2) it remains to order `H_F/L'`.

Let `y_0 = L, y_1, y_2, ...` represent the orbits of `F` on `Y`, let `S_i` be the stabilizer of `y_i` in `F`, and `t_i = x_(y_i)`. So `t_0 = t` and `S_0 = F n L = R`. Then `H_F = <F, t_0, t_1, ... | t_i s = s t_i, s in S_i>`. We can write this in another way:

    H_F = < L', t, t_1, t_2, ... | t f t^-1 = f~ (f in F),  t_i s = s t_i (s in S_i, i >= 1) >,

where `f~` is the element `t f t^-1` of the second factor of `L'`. So `H_F` is the fundamental group of a graph of groups with one vertex, with group `L'`, and one loop for each `i`. The edge groups at the vertex are `F` and `t F t^-1` for the letter `t`, and `S_i` (at both ends) for `i >= 1`. By (O4) all `F/S_i` are ordered, in particular `F/R`. By (O5), applied to the amalgamated product `L'`, `L'/F` and `L'/t F t^-1` are ordered. By (O2) `L'/S_i` is ordered. So by (O5) `H_F/L'` is ordered.

**Step 2. The rope.** There is a homomorphism `psi : L' -> C` with `psi(f) = phi(f)` and `psi(t f t^-1) = 1` for `f in F`, since both maps are trivial on `R`. Let

    K = < H' x C, s | s (l,1) s^-1 = (l, psi(l)),  l in L' >.

This is an HNN extension: `(l,1) -> (l,psi(l))` is an isomorphism between two subgroups of `H' x C`. So `C` embeds in `K`.

*`K` is finitely presented* (Higman). Take as generators those of `H'`, finitely many of `C` (the images of a basis of `F`), and `s`; and as relations those of `H'`, that the generators of `H'` commute with those of `C`, and `s (l,1) s^-1 = (l,psi(l))` for finitely many generators `l` of `L'`, where `psi(l)` is written in the generators of `C` as given by `phi`. These are finitely many. The relations of `C` follow: let `r in R` be a word in the basis of `F`, and let `r'` be the same word in the generators of `C`. By the last relations for `F`, `s r s^-1 = r r'`. By those for `t F t^-1`, `s (t r t^-1) s^-1 = t r t^-1`. As `t r t^-1 = r` in `H'`, `r' = 1`.

**Step 3. `K` is bi-orderable.** Let `T` be the Bass-Serre tree of `K`. The vertices are the cosets of `H' x C`, the edges are the cosets of `L' x 1`. Let `N` be the normal closure of `C` in `K`, and

    Q = K/N = <H', s | s l = l s, l in L'>.

By Lemma 0 and Step 1, `Q` is bi-orderable and `Q/H'` is ordered. The map `H' -> Q` is injective. So `N n (H' x C) = C`, and `N` meets `L' x 1` trivially. So `N` acts on `T` with trivial edge stabilizers, and the vertex stabilizers are the conjugates of `C`. The quotient graph `T/N` has the vertex set `Q/H'` and the edge set `Q/L'`: it is the Bass-Serre tree of `Q`. As it is a tree, `N` is a free product of groups `C^_v`, one for each `v in Y' = Q/H'`, where `C^_v` is the stabilizer in `N` of the vertex over `v` in a fixed subtree of `T` that is mapped isomorphically onto `T/N`.

*The normal subgroup.* Let `Phi` be the normal subgroup of `K` that is generated by all commutators of an element of the stabilizer in `N` of a vertex `p` and an element of the stabilizer in `N` of a vertex `p'`, where `p, p'` lie over different points of `Y'`. Then `D = N/Phi` is the direct sum of groups `C_v`, `v in Y'`, where `C_v` is the isomorphic image of the stabilizer of any vertex over `v`: in the direct sum of the `C^_v` all these commutators are trivial, since the stabilizers of the vertices over `v` are conjugate in `N` to `C^_v`; and the commutators of the `C^_v` with each other already generate the kernel as a normal subgroup of `N`. So `Phi` meets all vertex stabilizers in `N` trivially. As `Phi <= N`, it acts freely on the vertices of `T`.

*`K/Phi` is bi-orderable.* Conjugation with `k in K` carries `C_v` to `C_(kv)`. Fix a bi-order of `C`. The stabilizer in `N` of a vertex over `v` is `k C k^-1` for some `k in K`; this gives an isomorphism `C -> C_v`, and we carry the order over. It does not depend on the choice of `k`: two choices differ by elements of `N`, which act on `C_v <= D` as inner automorphisms, and by elements of `H' x C`, which act on `C` as inner automorphisms. So conjugation with elements of `K` preserves these orders of the groups `C_v`. Let `d in D`, `d != 1`, be positive if its component at the smallest `v in Y'` with nontrivial component is positive. This is a bi-order of `D` that is preserved by `K`, since `K` preserves the order of `Y' = Q/H'`. As `K/N = Q` is bi-orderable, so is `K/Phi`.

*`E/Phi` is ordered.* As a set with an action of `K`, `E/Phi` is `K~/L~`, where `K~ = K/Phi` and `L~` is the image of `L' x 1`. The group `H' x C` embeds in `K~`, since `Phi` meets it trivially. We use (O2) for the chain

    L' x 1  <=  H' x 1  <=  H' x C  <=  (H' x C) D  <=  K~ .

- `H'/L'` is ordered by Step 1.
- `(H' x C)/(H' x 1) = C` is ordered by (O1).
- Let `v_0 in Y'` be the point below the vertex with stabilizer `H' x C`. So `C_(v_0) = C`. Let `D'` be the direct sum of all other `C_v`. It is normalized by `H' x C`, which fixes `v_0`, and by `D`. And `(H' x C) n D = C`. So `(H' x C) D = D' x| (H' x C)`, and conjugation preserves the bi-order of `D'`. Use (O3).
- `K~/((H' x C) D) = Q/H'` is ordered.

By Theorem 2 `K` is bi-orderable. So `C` embeds in the finitely presented bi-orderable group `K`. This proves Theorem 1. QED

## 4. The small statements

*Intersections.* If `R_i = L_i n F` in `H_i`, `i = 1, 2`, take `H_1 x H_2`, the diagonal copy of `F`, and `L_1 x L_2`. The cosets are `(H_1/L_1) x (H_2/L_2)`, ordered lexicographically.

*Enumerable.* `R = L n F` is recursively enumerable, since in a finitely presented group one can enumerate all pairs of words that are equal, one in the generators of `L`, one in those of `F`. `F/R` is ordered by (O4).

*The first test.* Let `F_0` be the kernel of the map from `F = <a,b>` to `<b>` with `a -> 1`. It is free with basis `a_n = b^-n a b^n`, `n in Z`, and `R_S` is generated by a part of this basis. So `F_0` is the free product of `R_S` and another group; by (O5) `F_0/R_S` is ordered, and `F/F_0` is infinite cyclic.
