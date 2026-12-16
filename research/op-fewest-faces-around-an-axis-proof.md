---
rg: 2
id: op-fewest-faces-around-an-axis-proof
kind: route
title: Count the cones with a small middle block once and all others three times; the twisted prism over a product of polygons has no other faces
target: op-fewest-faces-around-an-axis
requires: [op-kalai-common-line]
---
We use the notation and the lemmas of [[op-kalai-common-line-proof]], quoted as [K]; formula numbers with a K, as (K12), are those of [K]. In particular `c_N` is the number of faces whose centroid lies in the open cone of `N`, and

`number of faces of P = Σ_N c_N |W|/|W_{S\N}|`. (1)

## 1. The lower bound (a)

**Which components are replaced.** In [K], section 0, every component that contains `-1` is replaced by a product of groups `A_1`. Here we do this only for the type `B_n` (all `n`) and for the type `D_n` with even `n`. Such a component has `A_i = B_i = 3^n`, and `n` components `A_1` have `A = B = 3` each, so the number in (a) does not change. The components without `-1` stay the same, so the exceptions stay the same, too. The components `I_2(p)` (`p` even), `H_3`, `F_4`, `H_4` stay as they are. This does no harm in [K]. We take only free `N_i` (at most one node) in them, and for free `N_i` the sections 1 to 3 of [K] use nothing about the type; section 4 of [K] changes a pair only in the components with a large cross pair, and in the others it uses nothing but `x_a, n_a > 0` for `a in N`. In section 5 of [K] the type `A_1` of the components that meet `N'` is used only through `-1_{V_i} in W_i` (the choice `g_i = -1` in Lemma 8). So the Proposition of [K] holds with "components which contain `-1`" in the place of "components of type `A_1`" in (iii), and its assumption is satisfied for all `N` in question if `W` is not an exception in [[op-kalai-common-line]] (b).

**Odd polygons.** For a component `I_2(p)`, `p` odd, with nodes `1, 2`, we call `N_i = {1,2}` a cross pair, too, and count it as small. We take simple roots of equal length. Here `σ` exchanges `1` and `2`, because `-w_0` maps the chamber to itself and is not the identity, as `-1` is not in `W_i`. As `-w_0` is an isometry, `|ω_1| = |ω_2|`, and the number (K5) is `g = <ω_2,ω_2> - <ω_2,ω_1> > 0`. The proof of Lemma 3 of [K] uses only `g > 0`. So Lemma 3 holds with these cross pairs included:

`c_N >= 1` if each `N_i` is free or a cross pair, and `N != ∅`. (2)

For `p = 3` this is the cross pair `{1,2}` of type `A_2`.

**Weights.** For each component let `e_i` be the sum of the orbit lengths `|W_i|/|W_{S_i \ N_i}|` over the free `N_i`; let `s_i` be the same sum over the *small* cross pairs, and `g_i` the sum over all members of the large classes.

* *Type `A_{m-1}`, `m >= 3`.* The small cross pairs are the `{k,m-l}` for which the blocks `k, r, l` are all `< m/2`. By [K], section 6, `e_i + (s_i + g_i)/3 = 3^{m-1}`. By definition `w(m) = e_i + Σ` (orbit lengths of all cross pairs) (see [[op-kalai-mirror-polytopes-proof]], Lemma 5), and the cross pairs are the small ones and one third of the large classes. So `w(m) = e_i + s_i + g_i/3 = B_i`. Hence `2(e_i + g_i/3) + B_i = 3^m`, that is, `e_i + g_i/3 = A_i`.
* *`I_2(p)`, `p` odd.* `e_i = 1 + 2p`; the pair `{1,2}` is small, `s_i = 2p`; `g_i = 0`.
* *`D_n`, `n` odd.* The three sets `{n-1,n}`, `{1,n}`, `{1,n-1}` are the only class, and it is large. So `s_i = 0` and `e_i + g_i/3 = 3^n`, by [K], section 6.
* *`A_1`:* `e_i = 3`. *`I_2(p)`, `p` even; `H_3`; `F_4`; `H_4`:* `e_i = 1 + r_i`, where `r_i` is the number of rays of the arrangement; this is `2p+1`, 63, 241, 2641 by [[op-fewest-faces-with-given-mirrors]] (b). In all these cases `s_i = g_i = 0`.

So in all cases

`A_i = e_i + g_i/3`, `B_i = e_i + s_i + g_i/3`. (3)

**The count.** For each `i` choose a free `N_i`, or a small cross pair, or a large class. Let `V` be the set of the `i` with a small cross pair and `U` the set of the `i` with a large class. Let `𝒞` be the family of the sets `N` that arise if in each `i in U` a member of the class is chosen. They all have the same orbit length `o`.

* *`V = ∅`.* By (K12) the members of `𝒞`, together with their extended sets if `U != ∅`, contribute at least `3^{1-|U|} |𝒞| o` faces. This includes `N = ∅`, with `c_∅ >= 3`.
* *`V != ∅`.* A share `3^{-|U|}` of the members of `𝒞` has cross pairs in all `i in U`. For these `c_N >= 1` by (2). So `𝒞` contributes at least `3^{-|U|} |𝒞| o` faces.

Different choices give different sets `N`, and an extended set, which has three nodes in some component and no small cross pair, determines the choice from which it comes and does not occur in any `𝒞`. The sum over all choices with `V = ∅` is `3 Π_i (e_i + g_i/3) = 3 Π A_i`. The sum over all choices with `V != ∅` is `Π_i (e_i + s_i + g_i/3) - Π_i (e_i + g_i/3) = Π B_i - Π A_i`. By (1), `P` has at least `2 Π A_i + Π B_i` faces. ∎

## 2. The polytopes in (b)

*Products.* The nonempty faces of a product of polytopes are the products of nonempty faces. So the numbers of faces multiply.

*Twisted prisms.* Let `K ⊂ R^k` be a polytope with interior points, and `Q ⊂ R^{k+1}` the convex hull of `K × {1}` and `(-K) × {-1}`. So `Q = -Q`. The faces of `Q` in the hyperplanes `t = 1` and `t = -1` are the faces of `K` and of `-K`. Every other face `F` has vertices at both heights, so its relative interior meets the hyperplane `t = 0`. The map `F -> F ∩ {t = 0}` is a bijection from these faces to the nonempty faces of `Q ∩ {t = 0}`: a face `G` of the section comes from the face `F` of `Q` whose relative interior contains a point of the relative interior of `G`, and from no other. This section is `(K + (-K))/2`. If `f` denotes the number of nonempty faces,

`f(Q) = 2f(K) + f(K + (-K))`. (4)

*Odd polygons.* Let `K = Π_j K_j` with regular `p_j`-gons `K_j`, `p_j` odd. Then `f(K) = Π (2p_j + 1)`. And `K + (-K) = Π (K_j + (-K_j))`. The outer normals of the edges of `K_j` and of `-K_j` are `2p_j` different directions, so `K_j + (-K_j)` is a `2p_j`-gon, and `f(K + (-K)) = Π (4p_j + 1)`. If there is no factor, `K` is a point and `Q` a segment, with `3 = 2 + 1` faces.

*(b), first case: no component `A_n` with `n >= 4`.* Let `K` be the product of the regular `p`-gons for the components `I_2(p)` with `p` odd, `A_2 = I_2(3)` included, and `Q` as above; the axis of `Q` is the fixed line of `W`. Let `R` be the product of the following polytopes for the other components, in their spaces: a segment for `A_1`; a cube for `B_n`, `D_n` and `A_3 = D_3`; a regular `p`-gon for `I_2(p)`, `p` even; an icosahedron, a 24-cell, a 600-cell for `H_3`, `F_4`, `H_4`. All these polytopes, and the polygons in `K`, have their centre in `0` and are placed so that `W_i` is generated by reflections which preserve them. Each of the factors of `R` is invariant under its component and under `-1`, and has `A_i = B_i` faces. So `Q × R` is `W`-invariant and centrally symmetric, has interior points, and the number of its faces is

`(2 Π_{odd} A_i + Π_{odd} B_i) Π_{others} A_i = 2 Π A_i + Π B_i`.

*(b), second case: exactly one component `W_1 = A_n` with `n >= 4`, and no `A_2`, no `I_2(p)` with `p` odd.* Let `Q` be the cube `[-1,1]^{n+1}`, on which `W_1` acts by permutation of the coordinates; its axis is the diagonal. It has `3^{n+1} = 2A_1 + B_1` faces. With `R` as before `Q × R` has `(2A_1 + B_1) Π_{i > 1} A_i` faces, and `A_i = B_i` for `i > 1`. ∎

If `W` is one of the exceptions in (a), the second case still gives the polytope, but then we do not know that it is the best one.

## 3. Proof of (c)

Let `n_i = dim V_i`, so `3^d = 3 Π 3^{n_i}`. We write `A_2` for `I_2(3)` and `B_2` for `I_2(4)`.

*If.* Let the components be as in (c). If none is of type `A_n` with `n = 2` or `n >= 4`, all `A_i = B_i = 3^{n_i}`, and the polytope in (b) has `3 Π 3^{n_i} = 3^d` faces. If one is, then the product of the cube `[-1,1]^{n+1}` with segments and cubes has `3^d` faces.

*Only if.* Let `x_i = (B_i - A_i)/(A_i + (B_i - A_i)/3)/3`. Write `h_i = A_i + (B_i - A_i)/3`; then `A_i = h_i(1 - x_i)` and `B_i = h_i(1 + 2x_i)`, with `0 <= x_i < 1`, because `B_i - A_i = s_i >= 0` by (3) and `A_i > 0`. By (a), every `P` has at least the following number of faces:

`2 Π A_i + Π B_i = Π h_i · (2 Π(1 - x_i) + Π(1 + 2x_i)) = Π h_i · Σ_{J} (2(-1)^{|J|} + 2^{|J|}) Π_{i in J} x_i`,

where `J` runs through the subsets of `{1,…,q}`. The coefficient is `3` for `J = ∅`, `0` for `|J| = 1`, and positive for `|J| >= 2`. So the number is at least `3 Π h_i`, with equality iff at most one `x_i` is different from `0`. By (3), `h_i = (2A_i + B_i)/3` is `3^{n_i}` for the types `A_n`, `B_n`, `D_n`. For the other types `h_i > 3^{n_i}`: `(8p+3)/3 > 9` for odd `p >= 5`, `2p + 1 > 9` for even `p >= 6` (for `p = 4` the group is `B_2`), and `63 > 27`, `241 > 81`, `2641 > 81`. And `x_i != 0` iff `A_i != B_i`; for the type `A_n` this means `3^{n+1} != 3w(n+1)`, that is, `n != 1` and `n != 3`, by [[op-kalai-mirror-polytopes]] (c). So if some polytope has exactly `3^d` faces, all components are of the types `A_n`, `B_n`, `D_n`, and at most one is of a type `A_n` with `n = 2` or `n >= 4`. ∎
