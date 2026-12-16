---
rg: 2
id: s-arithmetic-doubles-and-actions-are-nonsofic-proof
kind: route
title: Compare the inclusion with a conjugate of it, by the stable letter, by a lamp, or by the permutation that swaps two copies of the space over an invariant set
target: s-arithmetic-doubles-and-actions-are-nonsofic
requires:
  - s-arithmetic-inclusions-are-sofic-epimorphisms
---

Let `H` be the subgroup of finite index in `Gamma` that item 2 of `s-arithmetic-inclusions-are-sofic-epimorphisms` gives for `Gamma'_0`. Two facts are used.

**(0.1)** `Gamma'_0` has infinite index in `Gamma`, so `H` is not contained in `Gamma'_0`. `H` is dense in `G(K_S)`, see (0.2), which is not compact, and the closure of `Gamma'_0` is compact.

**(0.2)** `H` is dense in `G(K_S)`. This is (2.2) in the proof of the claim just quoted.

**Item 1.** *Amalgam.* The two inclusions of `Gamma` agree on `Gamma'_0`. If the amalgam were sofic, they would agree on `H`. But the intersection of the two copies of `Gamma` in the amalgam is `Gamma'_0`. *HNN extension.* Compare the inclusion `f_1` of `Gamma` with `f_2(g) = t g t^(-1)`. They agree on `Gamma'_0`. If the group were sofic, then `t` would commute with `H`. By Britton's lemma an element of `Gamma` that commutes with `t` lies in `Gamma'_0`. *Wreath product.* Let `a in A`, `a != 1`, and let `c` be the element with the value `a` at the coset `Gamma'_0` and 1 elsewhere. An element of `Gamma` commutes with `c` if and only if it fixes this coset, that is, if it lies in `Gamma'_0`. Now argue in the same way, with `f_2(g) = c g c^(-1)`. *The group `P_12(O)`.* If one of the three groups over `P_12(O)` were sofic, then by item 4 of the claim quoted the two homomorphisms would agree on `1 + tE_12` for all `t in mO_S`. The same arguments show that these elements would lie in `P_12(O)`, which is false for `t` not in `O`.

**Item 2.** Let `c in Delta` commute with `Gamma_0`. The homomorphisms `g -> g` and `g -> c g c^(-1)` agree on `Gamma_0`, so they are equal by item 1 of the claim quoted.

**Item 3, and a version for `Gamma'_0`.** Let `X_n`, `rho_n`, `B -> B_n` be as in the definition. We show that a `Gamma'_0`-invariant set `B` is `H`-invariant up to null sets; for `Gamma'_0 = Gamma_0` we have `H = Gamma`. Let `Delta` be the metric ultraproduct of the groups `Sym(X_n x {0,1})` with the normalized Hamming distance, for a nonprincipal ultrafilter. Every subgroup of `Delta` is sofic (Elek and Szabo). The maps `rho_n x id` give a homomorphism `f_1 : Gamma -> Delta`. Let `theta in Delta` be the class of the permutations

`theta_n(x,i) = (x, 1-i)` for `x in B_n`, and `theta_n(x,i) = (x,i)` otherwise.

For `g in Gamma` the element `f_1(g) theta f_1(g)^(-1)` is the class of the permutations defined in the same way by `rho_n(g)B_n`, and so by `(gB)_n`. So its distance from `theta` is the measure of the symmetric difference of `gB` and `B`. In particular `theta` commutes with `f_1(g)` if and only if `gB = B` up to a null set. So `f_1` and `f_2 = theta f_1 theta^(-1)` agree on `Gamma'_0`. By the claim quoted they agree on `H`, so `hB = B` up to null sets for all `h in H`.

**Item 4.** Suppose that the action of `G(K_S)` on `(X,mu)` is not trivial almost everywhere. Then some measurable set is moved by some element. The compact open subgroups `U` of `G(K_S)` form a basis of neighbourhoods of 1, and the representation on `L^2(X)` is continuous. So the `U`-invariant functions, for all `U` together, are dense in `L^2(X)`, and for some `U` there is a `U`-invariant function that is not invariant under `G(K_S)`. One of its level sets `B = {f > c}` is a `U`-invariant set that is not `G(K_S)`-invariant up to null sets. Let `Gamma'_0` be the intersection of `Gamma_0` and `U`. It has finite index in `Gamma_0`, because `Gamma_0` is contained in a compact open subgroup of `G(K_S)`, and `B` is `Gamma'_0`-invariant. If the action of `Gamma` were sofic, then `B` would be `H`-invariant, by the previous paragraph. The stabilizer of `B` in `G(K_S)`, up to null sets, is closed, and `H` is dense by (0.2). So `B` would be `G(K_S)`-invariant, a contradiction.

*The example.* `SL(n,Q_p)` acts transitively on `Y = SL(n,Q_p)/Gamma'`, which is not a point. `Gamma = SL(n,Z[1/p])` is dense in `SL(n,Q_p)`, so its action is ergodic. The set of `g` with `h g Gamma' = g Gamma'` is the union over `c in Gamma'` of the sets `{g : g^(-1) h g = c}`. Each of them is empty or a coset of the centralizer of `h`, which is a null set if `h` is not central. So `h` fixes almost no point.
