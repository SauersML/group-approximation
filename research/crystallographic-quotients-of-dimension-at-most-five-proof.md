---
rg: 2
id: crystallographic-quotients-of-dimension-at-most-five-proof
kind: route
title: Divide by the solvable radical, list the semisimple groups that fit, and exclude five pairs
target: crystallographic-quotients-of-dimension-at-most-five
requires: [algebraic-crystallographic-actions-known-tools, neutral-line-bundles-exclude-proper-actions]
---
"Part `i`" means part `i` of [[algebraic-crystallographic-actions-known-tools]]. Groups are taken up to finite index where this is harmless.

## 1. Reduction

`Γ` is finitely generated and linear, so it has a torsion-free subgroup of finite index. Replace `Γ` by such a subgroup and `G` by the Zariski closure of `Γ`; after passing to a subgroup of finite index again, `G` is connected. A maximal reductive subgroup of the new `G` still fixes a point of `X`, since it lies in a maximal reductive subgroup of the old one, and so the new `G` is transitive on `X` by part 1. So we are still in setting (S). `N` is replaced by its intersection with `Γ`, which has the same Hirsch length.

Let `Δ = Γ ∩ R(G)`. The Zariski closure of `N` is normal in `G`, and its identity component is solvable. So it lies in `R(G)` up to finite index, and `h(Δ) >= h(N)`. By part 2, `Λ = Γ/Δ` acts properly discontinuously with compact quotient on a space `X_1` as in (S), of dimension

`m = dim X - h(Δ) <= 5`.

`Λ` is finitely generated and linear. We pass to a torsion-free subgroup of finite index and call it `Λ` again. Let `G_1` be its Zariski closure, assumed connected, modulo the kernel of the action on `X_1`. By part 1 we are again in setting (S). The kernel meets `Λ` in a finite group, hence trivially. The group `Λ ∩ R(G_1)` is trivial: it is a solvable normal subgroup of `Λ`, so its preimage in `Γ` is a solvable normal subgroup of a subgroup of finite index of `Γ`; as above, a subgroup of finite index of this preimage lies in `Δ`; so `Λ ∩ R(G_1)` is finite.

We show `m = 0`. Then `Λ` is finite, and `Γ` is virtually solvable. A discrete virtually solvable linear group is virtually polycyclic.

**Notation.** `U = R_u(G_1)`; `S = LT` is a maximal reductive subgroup of `G_1` with Levi subgroup `L` and central torus `T`; `p in X_1` is a fixed point of `S`; `V` is the stabilizer of `p` in `U`, so `X_1 = U/V`; `𝔲, 𝔳` are the Lie algebras; `W = T_pX_1 = 𝔲/𝔳`, of dimension `m`. `K` is a maximal compact subgroup of `L`. The commutator subgroup `[G_1,G_1]` lies in `LU`. By parts 3 and 4:

(1) `m <= dim L/K`; (2) `L` acts faithfully on `W`; (3) every element of `L` has the eigenvalue `1` on `W`.

The projection of `Λ` to `L` (modulo a finite centre) is dense. As `L` is semisimple, the projections of `Λ' = [Λ,Λ]` and `Λ'' = [Λ',Λ']` are dense as well. For `γ in LU` let `s(γ) in L` be its component. We may write `s(γ)` for all `γ in Λ' ⊂ LU`.

## 2. The list

Suppose `m >= 1`. By (1), `L` is not compact.

`L` is connected, so by (3) there is an irreducible summand `W_1` of `W` on which every element of `L` has the eigenvalue `1`. Equivalently, the complexification of `W_1` has the weight `0`. The nontrivial irreducible real representations of semisimple groups with weight `0` in dimension at most `5` are

* dimension `3`: `L` acts through `SO(2,1)` or `SO(3)`;
* dimension `5`: `L` acts through `SO(2,1)` or `SO(3)` on `Sym^4`, or through `SO(5)`, `SO(4,1)` or `SO(3,2)`.

(Irreducible complex representations of dimension at most `5` belong to the types `A_1` in dimensions `2` to `5`, `A_2` in dimension `3`, `A_3` in dimension `4`, `A_4` in dimension `5`, `B_2 = C_2` in dimensions `4` and `5`, and `A_1 × A_1` in dimension `4`; only `A_1` in dimensions `3` and `5` and `B_2` in dimension `5` have the weight `0`. A real irreducible representation that becomes reducible over the complex numbers has the form `P ⊕ P̄` with `dim P <= 2` here, and has no weight `0`.)

*`dim W_1 = 5`.* Then `W = W_1` and `m = 5`. The dimension of `L/K` is `2, 0, 0, 4, 6` in the five cases. By (1), `L = SO(3,2)` (identity component).

*`dim W_1 = 3`.* The rest of `W` has dimension `m - 3 <= 2`, so `L` lies in `SO(2,1) × SL_2(R)` or `SO(3) × SL_2(R)`, and in `SO(2,1)` or `SO(3)` if `m <= 4`. So `dim L/K <= 4`, and `<= 2` if `m <= 4`. This contradicts (1).

*`W_1` trivial.* Then `L` acts faithfully on a complement `W'` of dimension `m - 1 <= 4`, and `dim L/K >= m`.

* `m <= 2`: `L` acts faithfully on a space of dimension at most `1`, so `L = 1`, a contradiction.
* `m = 3`: `L ⊆ SL_2(R)`, so `dim L/K <= 2 < m`, a contradiction.
* `m = 4`: `L ⊆ SL_3(R)` with `dim L/K >= 4`. The proper connected semisimple subgroups of `SL_3(R)` are of type `A_1` and have `dim L/K <= 2`. So `L = SL_3(R)` and `W = 3+1`.
* `m = 5`: `L ⊆ SL_4(R)` with `dim L/K >= 5`. If `W' = 3+1`, then `L ⊆ SL_3(R)`, and so `L = SL_3(R)` as before. If all irreducible summands of `W'` have dimension at most `2`, then `L ⊆ SL_2(R) × SL_2(R)` and `dim L/K <= 4`. If `W'` is irreducible, `L` is `SL_4(R)`, `Sp_4(R)`, or of type `A_1` or `A_1 × A_1`; in the last two cases `dim L/K <= 4`. So `L` is `SL_3(R)` on `3+1+1`, or `SL_4(R)` or `Sp_4(R)` on `4+1`.

Five pairs remain. We write `d+1` for the cases `L = SL_3(R)`, `d = 3`, and `L = SL_4(R)` or `Sp_4(R)`, `d = 4`.

## 3. `SO(3,2)` on `5`

By part 5, `G_1` acts on `X_1 = R^5` by affine maps. The group `Λ'` acts properly discontinuously, and its linear part is contained and dense in `SO(3,2)`, because `Λ' ⊂ LU` and `U` acts by translations. This contradicts part 7.

## 4. `SL_3(R)` on `3+1+1`

Here `m = 5 = dim L/K`. By part 3, `Λ` is a torsion-free discrete subgroup of `G_1/R(G_1)`, which is locally isomorphic to `SL_3(R)`. We pass to a subgroup of finite index that lies in the identity component. It acts freely and properly discontinuously on the contractible manifold `L/K` of dimension `5`, and it has cohomological dimension `5`. So the quotient is compact, and `Λ` is a cocompact lattice. By part 8, `H^1(Λ,E) = 0` for all finite-dimensional real representations `E`.

For `E = R` this says that `Λ/[Λ,Λ]` is finite. So a subgroup `Λ_0` of finite index maps trivially to the abelian group `G_1/LU`, that is, `Λ_0 ⊂ LU`. Let `U = U_1 ⊃ U_2 ⊃ ...` be the lower central series. Suppose that a conjugate of `Λ_0` by an element of `U` lies in `LU_i`. Modulo `U_{i+1}`, the components in the vector group `U_i/U_{i+1}` form a cocycle of `Λ_0` with values in this `L`-module. It is a coboundary, so a further conjugate lies in `LU_{i+1}`. After finitely many steps, `uΛ_0u^{-1} ⊂ L` for some `u in U`. Then `Λ_0` fixes the point `u^{-1}p`. This is impossible, because `Λ_0` is infinite and the action is proper.

## 5. The cases `d+1`

As an `L`-module, `W = E ⊕ 1` with the standard module `E = R^d`. No element of a nonempty Zariski open subset of `L` has the eigenvalue `1` on `E`.

Let `𝔴 = 𝔳 + [𝔲,𝔲]`. This is an ideal of `𝔲`, invariant under `S`, and different from `𝔲` because `𝔲` is nilpotent and `𝔳 != 𝔲`. So `𝔲/𝔴` is a nonzero quotient of `W`.

**Case A: `𝔲/𝔴` has the trivial module `1` as a quotient.** Then there is an ideal `𝔦 ⊇ 𝔴` of codimension `1` in `𝔲`, invariant under `L`, with `L` acting trivially on `𝔲/𝔦` and `𝔦/𝔳 ≅ E`. Let `I = exp 𝔦`. We get a homomorphism `π: LU → U/I ≅ R` of algebraic groups that is trivial on `L`, and `LU` acts on the line `U/I` by translations through `π`. As `Λ' ⊂ LU`, we have `π(Λ'') = 0`.

Choose `g in Λ''` such that `s(g)` does not have the eigenvalue `1` on `E`. Let `g = g_sg_u` be the Jordan decomposition. Then `g_s = us_0u^{-1}` with `u in U` and `s_0 in L`, and `s_0` does not have the eigenvalue `1` on `E` either. By part 4 the fixed point set of `s_0` in `X_1 ≅ W` is the line `1 ⊂ W`. The projection `X_1 = U/V → U/I` is, in the exponential coordinate `W → X_1`, the linear projection `W → W/E`. So it maps the fixed point set of `s_0` bijectively to `U/I`. The same holds for the fixed point set `F = u·Fix(s_0)` of `g_s`.

Since `π` is a homomorphism of algebraic groups to a unipotent group, `π(g_u) = π(g) = 0`. The element `g_u` commutes with `g_s`, so it maps `F` to itself, and it acts trivially on `U/I`. So it fixes every point of `F`, and so does `g`. But `g` has infinite order. This contradicts properness.

**Case B: `𝔲/𝔴` does not have `1` as a quotient.** Then `𝔲/𝔴 ≅ E` and `𝔴/𝔳 ≅ 1`. Let `I = exp 𝔴`. As `V` has codimension `1` in the nilpotent group `I`, it is normal in `I`, and `I/V ≅ R`. The group `I/V` acts on `X_1 = U/V` from the right by `(xV)·(iV) = xiV`. This makes `X_1` a principal bundle with group `R` over `Y = U/I`, which is the vector space `E`. The right action commutes with left multiplications by `U`. It also commutes with `L`: for `l in L` we have `l·(xiV) = (lxl^{-1})(lil^{-1})V`, and `lil^{-1}V = iV` because `L` acts trivially on `𝔴/𝔳`. So `LU`, and with it `Λ'`, commutes with the right action. On `Y` the element `lu` acts by the affine map `y ↦ l(ū + y)`, with linear part `l`.

We verify the hypotheses of [[neutral-line-bundles-exclude-proper-actions]] for `Λ'`. By part 6 there is `g in Λ'` such that `s(g)` is `R`-regular without eigenvalue `±1` on `E`; so no eigenvalue has absolute value `1`. Replacing `g` by `g^{-1}` if necessary, `dim E^+(g) >= d/2`. Also `E^+(g) != E`, because `det s(g) = 1`. The condition `E^+(g) + sE^+(g) = E` on `s in L` is Zariski open. It is satisfied by some `s`: for `SL_d(R)` this is clear; for `Sp_4(R)`, `E^+(g)` is isotropic for the symplectic form, hence Lagrangian, and `Sp_4(R)` acts transitively on Lagrangian subspaces, among which there are complementary ones. As `s(Λ')` is dense in `L`, there is `t in Λ'` with `E^+(g) + s(t)E^+(g) = E`; then `s(t)E^+(g) != E^+(g)`. So `Λ'` does not act properly discontinuously on `X_1`, a contradiction. ∎
