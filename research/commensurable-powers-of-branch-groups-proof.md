---
rg: 2
id: commensurable-powers-of-branch-groups-proof
kind: route
title: "Count infinite commuting normal subgroups of a subgroup that is normal in a normal subgroup on one side and normal on the other side"
target: commensurable-powers-of-branch-groups
requires: []
---

"GW" is Garrido and Wilson, [arXiv:1301.6419](https://arxiv.org/abs/1301.6419).

**The number b.** For an infinite group `M` let `b(M)` be the largest number `r` such that `M` has `r` infinite normal subgroups that generate their direct product. It depends only on the group `M`. We use two facts.

- *(F1)* GW, Corollary 3.1, Remark 2.1 and Lemma 2.2. If `M` is a subgroup of finite index in a branch group `G` on a tree, then `b(M)` is finite, and it is the number of orbits of `M` on every layer that is deep enough. Also, `M` has no nontrivial abelian normal subgroup.
- *(F2)* GW, Lemma 3.3. Let `M` have finite index in a product `H_1 x ... x H_a` of groups without nontrivial abelian normal subgroups and with finite `b(H_i)`, and let the projections `M -> H_i` be onto. Then `b(M) = b(H_1) + ... + b(H_a)`.

*A short proof of (F1).* Here `[g,h] = g h g^-1 h^-1`. In the proof of GW, Lemma 2.5, elements `x, y` of a rigid stabilizer in `G` are used where one needs `x, y in M`. The following argument, found by our reader, avoids this. Let `rist_M(u)` be the intersection of `M` with the rigid stabilizer of the vertex `u` in `G`. The rigid stabilizer of `u` is not virtually soluble (GW, Lemma 2.2 (a), after Grigorchuk and Wilson), so its subgroup `rist_M(u)` of finite index is not virtually soluble either. So the derived group `rist_M(u)'` is infinite and not abelian: a group with a finite derived group is virtually nilpotent. Let `T != 1` be a normal subgroup of `M`. Some `k in T` moves a vertex `u`, and then all descendants of `u`. For `x, y in rist_M(u)` the element `k y k^-1` lives below another vertex, so it commutes with `x` and `y`; so `[x, [k,y]] = [x, y^-1]`, and this is in `T`, because `x` and `y` normalize `T`. So `T` contains `rist_M(u)'`, and the same for all descendants of `u` and for all vertices in their orbits under `M`. So `T` is not abelian. If `T_1, ..., T_r` generate their direct product, they belong in this way to different orbits of `M` on a deep layer, so `r` is at most the number of orbits. For the other direction, take for every orbit `O` on a deep layer the product of the groups `rist_M(u)'`, `u in O`. These are infinite normal subgroups of `M`, and they generate their direct product. The number of orbits does not decrease with the layer and is at most the index of `M` in `G`, so it is constant from some layer on.

**Orbits of normal subgroups.** Let a group act transitively on a finite set with `N` elements. The orbits of a normal subgroup all have the same size, so their number divides `N`.

**Proof of the theorem.** Let `P = G_1 x ... x G_a` and `P' = G'_1 x ... x G'_b`, and let `theta: K -> K'` be an isomorphism between subgroups of finite index in `P` and `P'`.

Choose a normal subgroup `L` of finite index in `P` with `L` contained in `K`. Then `theta(L)` has finite index in `P'`. Choose a normal subgroup `L'` of finite index in `P'` with `L'` contained in `theta(L)`. Put `M = theta^-1(L')`. So `M` is isomorphic to `L'`, and `M` is a normal subgroup of finite index in `L`.

All sizes of layers are products of branching numbers. So every divisor of the size of a layer is `1 mod g`.

*The side of `P'`.* Let `L'_j` be the projection of `L'` to `G'_j`. It is normal in `G'_j` and has finite index. `G'_j` is transitive on every layer. So the number of orbits of `L'_j` on a layer divides the size of the layer, and it is `1 mod g`. By (F1) `b(L'_j) = 1 mod g`. `L'` has finite index in the product of the `L'_j`. So by (F2) `b(L') = b mod g`.

*The side of `P`.* Let `L_i` and `M_i` be the projections of `L` and `M` to `G_i`. `L_i` is normal in `G_i`, and `M_i` is normal in `L_i`, both of finite index. Take a deep layer with `N` vertices. `L_i` has `k` orbits on it, all of the size `N/k`. Both `k` and `N/k` divide `N`. `L_i` is transitive on each of its orbits. So the number of orbits of `M_i` in it divides `N/k`, and it is `1 mod g`. This number may be different for different orbits of `L_i`. The sum over the `k` orbits is `k mod g`, and this is `1 mod g`. So `b(M_i) = 1 mod g`. `M` has finite index in the product of the `M_i`. So by (F2) `b(M) = a mod g`.

Since `M` and `L'` are isomorphic, `a = b mod g`. QED

**Proof of the corollary.** The Hanoi towers group `H` on three pegs is a branch group on the tree in which every vertex has three children, so the theorem holds with `g = 2`. This is the "only if". For the "if": `H` is a regular branch group over its commutator subgroup `H'`. This means that `H'` has finite index in `H`, and that `H'` contains a subgroup of finite index that is isomorphic to `H' x H' x H'`. So `H` is commensurable with `H^3`, and `H^a` with `H^(a+2)` for all `a >= 1`. QED

**Remark: this is a volume again.** Give every vertex of layer `n` of the `p`-regular tree the volume `p^-n`. The boundary of the tree has volume 1, and that of `a` trees has volume `a`. In the proof the orbits of `L'` in one of the `b` trees have equal volumes `p^-l`, where `l` depends on the tree, and the orbits of `M` have volumes `p^-m`, where `m` depends on the orbit. So the isomorphism changes the volume of every piece by a power of `p`, and the total volume modulo `p - 1` stays the same. In `fp-groups-with-prescribed-coincidences-of-powers` the same happens with the volume of `Z_p^2`.

**What the method does not give.** If a branching number has prime divisors `q` with a small common divisor of the numbers `q - 1`, the theorem says little. For the tree with 6 children `g = 1`, and it says nothing.
