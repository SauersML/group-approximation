---
rg: 2
id: qi-classes-with-no-group-that-can-be-imitated-proof
kind: route
title: "Put a group without finite models into a group that can be recognized from far away"
target: qi-classes-with-no-group-that-can-be-imitated
requires:
  - finite-asdim-groups-embed-in-qi-rigid-groups
  - blurred-finite-models-of-rigid-groups-are-exact
  - ollivier-wise-kazhdan-rips-construction
  - torsion-free-nonsofic-hyperbolic-group
  - sofic-quotients-by-finite-normal-subgroups-are-sofic
  - fp-torsion-free-nonhyperlinear-bcc-group-exists
  - wreath-sofic-not-mf
  - central-quotients-preserve-hyperlinearity
  - mf-is-commensurability-invariant
---

**The rule.** Let `K < G` be as in `finite-asdim-groups-embed-in-qi-rigid-groups`, and let `H` be a finitely generated group quasi-isometric to `G`. Then `H` has a finite normal subgroup `N` such that `H/N` is isomorphic to a subgroup `H'` of finite index in `L = QI(G)`, and `K < G < L`. The group `K' = K n H'` has finite index in `K`. If `H` has `Prop`, then so do `H/N`, `K'` and `K`. So if `K` does not have `Prop`, then neither does `H`.

*Residual finiteness is such a property.* Let `N` be finite and normal in the residually finite group `H` and `h` not in `N`. A subgroup of finite index that is normal and contains none of the finitely many elements `hn`, `n` in `N`, gives a finite quotient in which `h` is not in the image of `N`. The other two conditions are clear.

*Soficity:* quotients by finite normal subgroups by `sofic-quotients-by-finite-normal-subgroups-are-sofic`; groups with a sofic subgroup of finite index are sofic by Elek and Szabo (extensions by amenable groups).

*Hyperlinearity:* let `N` be finite and normal in `H`, and let `H_1` be the centralizer of `N`, of finite index in `H`. Then `N n H_1` is central in `H_1`, so `H_1/(N n H_1)` is hyperlinear by `central-quotients-preserve-hyperlinearity`. It is a subgroup of finite index in `H/N`. Groups with a hyperlinear subgroup of finite index are hyperlinear (induce the approximations).

**Part 1.** Let `K` be the group of Sandhu and Thom: torsion-free, hyperbolic, with a finite classifying space, not sofic. Hyperbolic groups have finite asymptotic dimension (Gromov; J. Roe, *Hyperbolic groups have finite asymptotic dimension*, Proc. Amer. Math. Soc. 133 (2005)). Then `G` can be chosen torsion-free and hyperbolic with a finite classifying space, and the rule applies.

**Part 2.** *A group `K_1` that is not hyperlinear.* `fp-torsion-free-nonhyperlinear-bcc-group-exists`, second witness: `K_1 = B *_A B` with `B` finitely presented with a finite graphical `Gr'(1/6)` presentation, so `B` is hyperbolic (`ollivier-wise-kazhdan-rips-construction`) and `asdim B` is finite. Amalgamated products of finitely generated groups of finite asymptotic dimension have finite asymptotic dimension (G. Bell and A. Dranishnikov, https://arxiv.org/abs/math/0012006).

*A group `K_2` that is not MF.* `wreath-sofic-not-mf`: `K_2` is a semidirect product of the locally finite group `(Z/2)^(X)` (direct sum) with `V = Z[1/2]^3 x| (SL_3(Z) x Z)`, finitely generated. Countable locally finite groups have asymptotic dimension 0, `Z[1/2]^3` has 3, discrete subgroups of connected Lie groups have finite asymptotic dimension, and it is at most additive in extensions of countable groups (A. Dranishnikov and J. Smith, *Asymptotic dimension of discrete groups*, Fund. Math. 189 (2006)). So `asdim K_2` is finite.

Let `K = K_1 * K_2`, again of finite asymptotic dimension, and let `G'` be the group containing `K`. By the rule no group `H` quasi-isometric to `G'` is hyperlinear. So none is sofic. It remains to show that no `H` is MF. (MF: `H` embeds in the unitary group of `prod M_(d_j)(C) / sum M_(d_j)(C)`, bounded sequences modulo sequences whose norm tends to `0`.)

Let `H` be MF. Pass to the centralizer `H_1` of `N` in `H`. It is MF, `N_1 = N n H_1` is finite and central in it, and `H_1/N_1` is isomorphic to a subgroup `H_1'` of finite index in `L`. The centre of `H_1'` is trivial: if `v` in `L` commutes with `H_1'`, then `d(v h t, h t) = |t^(-1) v t|` for `h` in `H_1'` and `t` in a finite set of coset representatives of `H_1'` in `L`, so `v` moves all points of `L` by a bounded amount, and `v = 1` by (2.1) of the proof of `blurred-finite-models-of-rigid-groups-are-exact` (that part uses only the definition of rigid groups). So `N_1` is the whole centre of `H_1`.

*An MF group `R` with finite centre `Z` has an MF quotient `R/Z`.* (For a centre of order two this is `mf-group-with-order-two-center-has-mf-central-quotient`.) Let `V_j : R -> U(d_j)` be asymptotically multiplicative in the operator norm, with `V_j(g) -> 1` only for `g = 1`. Since the finite group `Z` is stable for the operator norm, we may assume that `V_j` is a homomorphism on `Z`. Let `e_x`, for characters `x` of `Z`, be its spectral projections (some may be `0`). They commute asymptotically with all `V_j(g)`. So the unitary parts `W_j^x(g)` of `e_x V_j(g) e_x` are asymptotically multiplicative and `V_j(g)` is close to their sum over `x`. Put `U_j(g) = sum_x W_j^x(g) (x) conj W_j^x(g)`, a direct sum over the `x` with `e_x != 0`. This is asymptotically multiplicative, and `U_j(z) -> 1` for `z` in `Z`. If `U_j(g) -> 1`, then `W_j^x(g)` is close to a scalar for each `x`, uniformly in `x`, so `V_j(g)` commutes asymptotically with all `V_j(h)`, so `[g,h] = 1` for all `h`, and `g` is in `Z`. So the `U_j` define an embedding of `R/Z` in the unitary group of a quotient of the same kind.

So `H_1' = H_1/N_1` is MF. The group `K_2 n H_1'` has finite index in `K_2` and is MF, so `K_2` is MF by `mf-is-commensurability-invariant`. This is a contradiction. QED
