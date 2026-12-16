---
rg: 2
id: s-arithmetic-doubles-and-actions-are-nonsofic
kind: claim
title: For K-groups that contain SL_6, the doubles, HNN extensions and coset wreath products of G(O_S) over G(O) are not sofic, and no nontrivial probability measure preserving action of G(K_S) is sofic on G(O_S) (given Section 2 of Thom's preprint)
distinct_from:
  arithmetic-coset-wreath-is-not-sofic: that asks for SL_3(Z[1/3]) over SL_3(Z), which stays open; this settles the same question for SL_n, n >= 6, and for all K-groups that contain SL_6.
  berlai-doubles-over-free-groups-are-nonsofic: those are doubles of SL_n(Z[1/p]) over free subgroups and use flexible stability; these are doubles over the arithmetic subgroup and use only uniform lifts.
  gap-subgroup-of-stable-group-gives-nonsofic-double: that needs a flexibly stable group; this does not.
---

**Setting.** `K`, `O`, `S`, `G` are as in `s-arithmetic-inclusions-are-sofic-epimorphisms`: `G` is simply connected and absolutely almost simple over the number field `K`, and there is a nontrivial homomorphism `SL_6 -> G` over `K`. `K_S` is the product of the completions at the finite places in `S`. `Gamma` has finite index in `G(O_S)`, and `Gamma_0` is the intersection of `Gamma` with `G(O)`. For example `Gamma = SL(n,Z[1/p])`, `Gamma_0 = SL(n,Z)`, `n >= 6`.

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint).

1. Let `Gamma'_0` be a subgroup of finite index in `Gamma_0`. The amalgam `Gamma *_(Gamma'_0) Gamma`, the HNN extension `< Gamma, t | t commutes with Gamma'_0 >`, and the wreath product of any nontrivial group `A` with `Gamma` over the set `Gamma/Gamma'_0` are not sofic.
   For `SL(n,O_S)`, `n >= 6`, the same holds with the smaller group `P_12(O)` of the matrices in `SL(n,O)` that fix `e_1` and `e_2^*`, in place of `Gamma'_0`.
2. If `Gamma` is a subgroup of a sofic group `Delta`, then `Gamma` and `Gamma_0` have the same centralizer in `Delta`.
3. In every sofic probability measure preserving action of `Gamma`, every `Gamma_0`-invariant measurable set is `Gamma`-invariant, up to null sets.
4. Let `G(K_S)` act measurably on a standard probability space, preserving the measure. If the action is not trivial almost everywhere, then its restriction to `Gamma` is not sofic. For example the translation action of `SL(n,Z[1/p])` on `SL(n,Q_p)/Gamma'`, for any lattice `Gamma'` in `SL(n,Q_p)` and `n >= 6`, is not sofic. It is ergodic, and it is essentially free modulo the finite centre.

**Meaning of sofic in items 3 and 4.** An action of a countable group `Gamma` on `(X,mu)` is called sofic if there are finite sets `X_n`, maps `rho_n : Gamma -> Sym(X_n)` and, for every measurable `B` in `X`, subsets `B_n` of `X_n`, such that `rho_n` is asymptotically multiplicative, `|B_n|/|X_n| -> mu(B)`, and `B -> B_n` is asymptotically compatible with intersections, complements and the action; all errors are measured by the normalized counting measure. The usual definitions ask for more. Paunescu's soficity of an action asks also that the proportion of fixed points of `rho_n(g)` tends to 0 for `g != 1`. Soficity of the orbit equivalence relation (Elek and Lippner) asks that it tends to the measure of the fixed points of `g`. Both imply the notion used here, so items 3 and 4 hold for both, and the orbit equivalence relations in item 4 are not sofic.

**What is known.** Kun and Thom, https://arxiv.org/abs/2608.06222, prove statements of the same kind for a subgroup of a Kazhdan group that is itself Kazhdan, infranormal and not normal: wreath products with lamp group `Z/2` and doubles are not sofic (Theorem A), the fixed algebra of the subgroup in a sofic action is invariant (Theorem C), and there are free ergodic actions of residually finite groups that are not sofic (Corollary 3.2). Added here is the pair of an `S`-arithmetic group and its arithmetic subgroup, to which their theorems do not apply: by `arithmetic-integral-subgroup-is-incompressible`, `SL(n,Z)` is not infranormal in `SL(n,Z[1/p])`. For `n = 3` the question is recorded in `arithmetic-coset-wreath-is-not-sofic`, and stays open. Bowen and Burton, https://arxiv.org/abs/1906.02172, have a criterion for HNN extensions that assumes flexible stability. Thom's preprint announces stability for arithmetic subgroups of relative rank at least three over number fields; it does not mention `S`-integers.

**Trust.** Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), through `s-arithmetic-inclusions-are-sofic-epimorphisms`. The deduction is short.

**What does not follow.** Nothing is said about `n <= 5`, about anisotropic groups, or about hyperlinearity. This is not a priority claim. Two web searches on 2026-12-16 found no earlier version.
