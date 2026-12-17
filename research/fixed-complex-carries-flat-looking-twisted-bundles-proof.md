---
rg: 2
id: fixed-complex-carries-flat-looking-twisted-bundles-proof
kind: route
title: "Take any twisted bundle, and multiply it by an ordinary bundle whose Chern character is a multiple of the inverse"
target: fixed-complex-carries-flat-looking-twisted-bundles
requires: []
---

We may replace `K` by a homotopy equivalent finite simplicial complex, and we may treat its components one by one: at the end take multiples, so that the ranks agree. So let `K` be connected. All covers below are covers by open stars of a subdivision, so all finite intersections are contractible or empty.

**Definitions.** Represent `θ` by a cocycle `θ_ijk` of constants in `Q/Z`. A *`θ`-twisted bundle* `F` of rank `n` is a family of continuous maps `g_ij : U_ij → U(n)` with

    g_ij g_jk g_ki = exp(2πi θ_ijk).

Let `m` be the order of `θ`. Then there are constants `a_ij` in `Q/Z` with `m θ_ijk = a_ij + a_jk + a_ki`. The maps `exp(-2πi a_ij) g_ij^(⊗m)` are the transition functions of an ordinary bundle `F^(m)` of rank `n^m`. Another choice of the `a_ij` multiplies `F^(m)` by a flat line bundle of finite order, and this does not change its rational Chern character. The part of `ch(F^(m))` in degree 0 is `n^m`, and the rest is nilpotent. So there is exactly one class in `H^even(K; Q)` whose part in degree 0 is `n` and whose `m`-th power is `ch(F^(m))`; the binomial series gives it. This class is the *twisted Chern character* `ch(F)`.

Two properties follow at once.
- If all `g_ij` are constant, that is, if `F` is flat, then `F^(m)` is flat, its rational Chern classes vanish, and `ch(F) = n`.
- If `E` is an ordinary bundle, then `E ⊗ F` is `θ`-twisted, `(E ⊗ F)^(m) = E^(⊗m) ⊗ F^(m)`, and so `ch(E ⊗ F) = ch(E) ch(F)`.

**1. Some twisted bundle.** Let `C` be the sheaf of continuous functions with values in the circle. The constants `exp(2πi θ_ijk)` give a class in `H^2(K; C) ≅ H^3(K; Z)`. Up to sign it is the image of `θ` under the Bockstein map, so it has finite order. By a theorem of Serre, for a finite CW complex every class of finite order in `H^3(K; Z)` comes from a principal bundle of a projective unitary group `PU(r)` (Grothendieck, Le groupe de Brauer I, Theorem 1.6). After a refinement of the cover its transition functions lift to continuous maps `g_ij : U_ij → U(r)`, and `g_ij g_jk g_ki` is a cocycle in the same class of `H^2(K; C)` as `exp(2πi θ_ijk)`. So the two cocycles differ by the coboundary of continuous functions `b_ij` with values in the circle. Replace `g_ij` by `b_ij g_ij`. This is a `θ`-twisted bundle `F` of rank `r`.

**2. An ordinary bundle with the inverse character.** The class `r ch(F)^(-1)` is rational and its part in degree 0 is 1. For a finite CW complex the Chern character `K^0(K) ⊗ Q → H^even(K; Q)` is an isomorphism (Atiyah and Hirzebruch, Vector bundles and homogeneous spaces, 1961). So there are `N ≥ 1` and `ξ` in `K^0(K)` with `ch(ξ) = N r ch(F)^(-1)`, and `ξ` has rank `N`. We may replace `ξ` by a multiple, so let `2N ≥ dim K`.

**3. It is a true bundle.** Write `ξ = [V] - [C^k]` with a bundle `V` of rank `N + k` and a trivial bundle `C^k`. A complex bundle of rank `q` over `K` with `2q > dim K` has a section without zeros, because the unit sphere of a fibre has dimension `2q - 1 ≥ dim K`, and so a trivial line bundle splits off. As long as the rank is above `N`, this condition holds. So `k` trivial lines split off `V`, one after the other, and `ξ = [E]` for a bundle `E` of rank `N`.

**4. Together.** `E ⊗ F` is a `θ`-twisted bundle of rank `n = N r`, and

    ch(E ⊗ F) = ch(E) ch(F) = N r ch(F)^(-1) ch(F) = N r = n.      QED

**Sources.** The number 1.6 of Serre's theorem is taken from three later papers that cite it (arXiv:1510.06133, arXiv:2305.07700, arXiv:1512.07264), as a web search showed them; Grothendieck's text was not opened. That finiteness of `K` is needed there: arXiv:1304.3986, from the same search. The paper of Atiyah and Hirzebruch was not opened either.

**Test.** Let `K` be the 2-torus and `θ` the class with value `1/m`. The theorem gives twisted bundles that look flat, and here they are flat: two unitary `m × m` matrices with `uv = e^(2πi/m) vu`.
