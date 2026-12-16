---
rg: 2
id: crystallographic-quotients-of-dimension-six-proof
kind: route
title: Triangular coordinates, a list of six pairs, one lattice argument and three dynamical lemmas
target: crystallographic-quotients-of-dimension-six
requires: [algebraic-crystallographic-actions-known-tools, crystallographic-quotients-of-dimension-at-most-five, opposite-translations-exclude-proper-actions, two-neutral-directions-exclude-proper-actions, proper-actions-have-discrete-lorentz-part]
---
"Part `i`" means part `i` of [[algebraic-crystallographic-actions-known-tools]].

## 1. Reduction

Section 1 of [[crystallographic-quotients-of-dimension-at-most-five-proof]] does not use the number five, and we use its result and notation. After division by `Γ ∩ R(G)` and passage to subgroups of finite index we have a torsion-free group `Λ`, Zariski dense in a connected group `G_1`, that acts properly discontinuously and with compact quotient on `X_1 = U/V`, of dimension `m <= 6`, with `Λ ∩ R(G_1) = 1`. Here `U = R_u(G_1)`, and `S = LT` is a maximal reductive subgroup that fixes the base point, with Levi subgroup `L` and central torus `T`. `G_1` acts effectively. `W = 𝔲/𝔳` is the tangent space at the base point, `K ⊂ L` is maximal compact, and

(1) `m = cd Λ <= dim L/K`; (2) `L` acts faithfully on `W`; (3) every element of `S` has the eigenvalue `1` on `W`.

The image of `Λ` in `G_1/R(G_1)` is discrete, and the map to it is injective. We must show `m = 0`. The case `1 <= m <= 5` is excluded by [[crystallographic-quotients-of-dimension-at-most-five]] (applied to `Λ` and the trivial normal subgroup: then `Λ` is virtually solvable and dense in the connected group `G_1`, so `G_1 = R(G_1)` and `Λ = Λ ∩ R(G_1) = 1`). So let `m = 6`.

**Triangular coordinates.** Since `𝔲` is nilpotent and `𝔳 != 𝔲`, we have `𝔳 + [𝔲,𝔲] != 𝔲`. Every subspace that contains `[𝔲,𝔲]` is an ideal. So there is an `S`-invariant ideal `𝔲_1 ⊇ 𝔳` such that `M_1 = 𝔲/𝔲_1` is an irreducible `S`-module; every irreducible quotient of `𝔲/(𝔳 + [𝔲,𝔲])` occurs as `M_1` for some choice. We continue with `𝔲_1` in place of `𝔲` and get a chain `𝔲 = 𝔲_0 ⊃ 𝔲_1 ⊃ ... ⊃ 𝔲_r = 𝔳` in which each term is an ideal in the one before, with irreducible quotients `M_j = 𝔲_{j-1}/𝔲_j`. As an `S`-module `W` is the direct sum of the `M_j`. Let `m_j: M_j → 𝔲_{j-1}` be `S`-equivariant linear sections. Then

`(w_1, ..., w_r) ↦ exp(m_1(w_1)) ... exp(m_r(w_r))V`

is a polynomial bijection from `M_1 × ... × M_r` to `U/V`. The group `S` acts linearly in these coordinates. An element `u in U` acts by `w_j ↦ w_j + f_j(w_1, ..., w_{j-1})` with polynomials `f_j`: we have `u exp(m_1(w_1)) = exp(m_1(w_1 + ū))u_1` with `u_1 in exp 𝔲_1` depending polynomially on `w_1`, and we continue with `u_1` and `w_2`. So `G_1` acts by triangular maps in the sense of [[opposite-translations-exclude-proper-actions]], and `λ_j` is the action on `M_j` through `G_1 → S`.

The group `Λ' = [Λ,Λ]` lies in `LU`. Its projection to `L` is Zariski dense, and so is that of `Λ'' = [Λ',Λ']`. For `γ in LU` let `s(γ)` be the component in `L`.

## 2. The list

By (3) and since `S` is connected, there is an irreducible summand of `W` on which every element of `L` has the eigenvalue `1`, that is, with weight `0`. `L` is not compact.

*A summand with weight `0` that is nontrivial and has dimension `6`.* Then it is `W`. The irreducible complex representations of semisimple groups in dimension `6` that are faithful up to finite kernel are the standard representations of `A_5`, `C_3` and `D_3`, the symmetric square for `A_2`, the fifth symmetric power for `A_1`, and tensor products of dimensions `2 · 3` for `A_1 × A_1` and `A_1 × A_2`. None has the weight `0`. (For `A_1 × A_1` the weights are `±1` in the first factor.) If `W` becomes reducible over `C`, then `W ⊗ C = P ⊕ P̄` with `dim P = 3`, and `P` has the weight `0` only if the image of the complexified Lie algebra in `gl(P)` is of type `A_1`. The Lie algebra of `L` acts faithfully on `P`, so it embeds into `sl_2(C)`, and `dim L/K <= 3`, against (1).

*Dimension `5`.* Then `W = 5 + 1`, and `L` acts faithfully on the summand of dimension `5`. By (1) and the list in [[crystallographic-quotients-of-dimension-at-most-five-proof]], `L = SO(3,2)`, up to components.

*Dimension `4` or `2`.* There is no such representation: the irreducible complex representations of dimension `4` have no weight `0`, and those of dimension `2` neither.

*Dimension `3`.* `L` acts on this summand through `SO(2,1)` or `SO(3)`. On the complement, of dimension `3`, `L` acts through a semisimple subgroup `L'` of `SL_3(R)`. If `L' = SL_3(R)`, then `L` is the product, since the two groups have no common factor, and `dim L/K = 7` or `5`; so `L = SL_3(R) × SO(2,1)`. If `L' != SL_3(R)`, then `L'` has type `A_1` or is trivial, and `dim L/K <= 4`.

*Trivial summand.* `L` acts faithfully on a complement `W'` of dimension `5`, and `dim L/K >= 6`.

* `W'` irreducible: `W'` stays irreducible over `C` because `5` is odd, so `L` is `SL_5(R)`, `SO(p,q)` with `p + q = 5`, or of type `A_1`. By (1), `L = SL_5(R)` or `SO(3,2)`.
* `W' = 4 + 1`: `L ⊆ SL_4(R)` is irreducible on `4`. As in the case of dimension five, `L = SL_4(R)` or `Sp_4(R)`; all others have `dim L/K <= 4`.
* `W' = 3 + 2`: `L` is contained in the product of its images, which are `SL_3(R)`, `SO(2,1)`, `SO(3)` on `3` and `SL_2(R)`, `1` on `2`. (A summand of dimension `2` on which `L` acts irreducibly but not absolutely irreducibly gives a trivial action of `L`.) By (1), `L = SL_3(R) × SL_2(R)`.
* Smaller summands: `L ⊆ SL_3(R)` or `L ⊆ SL_2(R) × SL_2(R)`, and `dim L/K <= 5`.

So there are six pairs.

## 3. `SO(3,2)` on `5+1` and `Sp_4(R)` on `4+1+1`

Here `dim L/K = 6 = cd Λ` and the real rank is `2`. Section 4 of [[crystallographic-quotients-of-dimension-at-most-five-proof]] applies word for word: `Λ` is a cocompact lattice in the identity component of `G_1/R(G_1)`; by part 8 all `H^1(Λ, E)` vanish; so a subgroup of finite index is conjugate by an element of `U` to a subgroup of `L`, and has a fixed point in `X_1`. This contradicts properness.

## 4. `SL_5(R)` on `5+1` and `SL_3(R) × SL_2(R)` on `3+2+1`

We apply Statement 2 of [[opposite-translations-exclude-proper-actions]] to `Λ'`; the `S`-modules `M_j` are irreducible for `L` here; the trivial summand is `M_o = R`, in whatever position. The other `M_j` are standard modules `R^d` of factors `SL_d(R)`. By part 6, which holds in the same form for products (Benoist and Labourie; Prasad), there is `g in Λ'` such that `s(g)` has in every factor real eigenvalues with different absolute values, none of absolute value `1`. In `R^2` the expanding space has dimension `1`. In `R^5` or `R^3` we replace `g` by `g^{-1}` if necessary, so that `dim A_j^+(g) >= d/2` for all `j`. Also `A_j^+(g) != M_j`, as the determinant is `1`. The elements `l in L` with `A_j^+(g) + lA_j^+(g) = M_j` for all `j` form a nonempty Zariski open set, so some `t in Λ'` has `s(t)` in it. Then `s(t)A_j^+(g) != A_j^+(g)`. So `Λ'` does not act properly discontinuously, a contradiction.

## 5. `SL_4(R)` on `4+1+1`

The `L`-trivial part of `W` has dimension `2`. It is the sum of two `S`-invariant lines: by (3) some irreducible `S`-summand `M` of `W` has the property that every element of `S` has the eigenvalue `1` on it. It is not `R^4`, so `M` lies in the trivial part. If `dim M = 2`, then `T` acts irreducibly on `M`, and some element of `T` has no eigenvalue `1`. So `dim M = 1`. Hence all `M_j` are irreducible for `L`.

*If `𝔲/(𝔳 + [𝔲,𝔲])` has a trivial quotient,* we choose `M_1 = R`. The group `Λ' ⊂ LU` acts on the coordinate `w_1` by translations, so `Λ''` leaves `w_1` fixed. It acts properly discontinuously on the subspace `w_1 = 0`, by triangular maps with the modules `R^4` and `R` in some order. This contradicts Statement 2 of [[opposite-translations-exclude-proper-actions]], as in section 4.

*Otherwise* `𝔲/(𝔳 + [𝔲,𝔲])` is isomorphic to `R^4`, and the chain is `R^4, R, R`. So `Λ'` acts as in [[two-neutral-directions-exclude-proper-actions]] with `L = SL_4(R)`, and it is not properly discontinuous. This is a contradiction.

## 6. `SL_3(R) × SO(2,1)` on `3+3`

`T` acts on the two absolutely irreducible modules `R^3` and `R^{2,1}` by real characters. By (3) and since `S` is connected, one of the two modules is such that every element of `S` has the eigenvalue `1` on it. It is not `R^3`. So for every `t in T` and every hyperbolic `l in SO(2,1)` the scalar by which `t` acts on `R^{2,1}` is one of the three eigenvalues of `l^{-1}`; hence it is `1`. After passing to a subgroup of finite index of `Λ`, we have `B_γ in SO°(2,1)`, and `γ` acts on `R^3` by a positive multiple of an element of `SL_3(R)`. In triangular coordinates the action has the form (I) or (II) of [[proper-actions-have-discrete-lorentz-part]]. The map `γ ↦ (A'_γ, B_γ)` is injective on `Λ`: its kernel in `G_1` is `R(G_1)`, because `SL_3(R) × SO(2,1)` has trivial centre. So `Λ` has cohomological dimension at most `2`, but `cd Λ = 6`. This contradiction finishes the proof. ∎
