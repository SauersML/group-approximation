---
rg: 2
id: linear-groups-get-as-rich-as-their-balls-grow-proof
kind: route
title: "Connect g and b by one of finitely many elements so that no size is lost in any exterior power; then g is near a flat that depends only on the product; for number fields use all places at once"
target: linear-groups-get-as-rich-as-their-balls-grow
requires: [how-fast-a-group-can-make-everybody-rich]
---

`Γ` is an infinite group with a finite symmetric generating set `S`, `|g|` is the word length, `B(r)` the ball of radius `r`, `β(r) = |B(r)|`, `m(r) = inf |F·B(r)|/|F|` over all finite non-empty `F ⊂ Γ`, `γ = lim m(r)^{1/r}` and `v = lim β(r)^{1/r}`. From the page on coins we use `γ ≤ v`, and Theorem 2: if `N` is an amenable normal subgroup of `Γ`, then `Γ` and `Γ/N` have the same numbers `m(r)` and the same rate `γ`, for the images of the generators. (If `Γ/N` is finite, then `Γ` is amenable and `γ = 1`.)

The letters `C, C', C_1, C_2, ...` and `c, c'` stand for positive numbers that do not depend on `r` and on the elements `g, b, h, ...`.

## 1. A lemma on counting

**Lemma 1.** Let `Γ_0` be a normal subgroup of finite index in `Γ`, and `U ⊂ Γ_0` a finite set. Suppose that for each pair `(g,b) ∈ Γ_0 × Γ_0` an element `u(g,b) ∈ U` is given. For `h ∈ Γ_0` and `r ≥ 0` let `D(r,h)` be the number of all `g ∈ Γ_0` for which there is a `b ∈ Γ_0` with `|b| ≤ r` and `h = g·u(g,b)·b`. Suppose that `D(r,h) ≤ D(r)` for all `h`. Then there are `c > 0` and `C_1` with `m(r+2C_1) ≥ c·β(r+2C_1)/D(r)` for all `r ≥ C_1`.

*Proof.* Let `Γ` be the disjoint union of `Γ_0x_1, ..., Γ_0x_p`, and let `C_1` be at least as large as all `|x_i|` and all `|u|`, `u ∈ U`. One of the cosets `Γ_0x_i` contains at least `β(r-C_1)/p` elements of `B(r-C_1)`. Multiply them on the right by `x_i^{-1}`. So `B_0(r) = B(r) ∩ Γ_0` has at least `β(r-C_1)/p` elements.

Let `F ⊂ Γ` be finite and not empty. Write it as the union of the sets `F_ix_i` with `F_i ⊂ Γ_0`, and choose `i` with `|F_i| ≥ |F|/p`. For `g ∈ F_i`, `b ∈ B_0(r)` and `u = u(g,b)` we have `gub = (gx_i)·(x_i^{-1}ub) ∈ F·B(r+2C_1)`. An element `h` comes from at most `D(r)` different `g`, and for given `h` and `g` from at most `|U|` different `b`. So

`|F·B(r+2C_1)| ≥ |F_i|·|B_0(r)|/(|U|·D(r)) ≥ |F|·β(r-C_1)/(p²|U|·D(r))`.

Finally `β(r+2C_1) ≤ β(r-C_1)·β(3C_1)`. ∎

If `D(r)` is at most a polynomial in `r`, it follows that `γ ≥ v`, so `γ = v`.

## 2. Part 1

**Notation.** `‖·‖` is the operator norm for the usual euclidean norms on `R^n` and on its exterior powers `Λ^iR^n`. Every `g ∈ SL_n(R)` can be written as `g = k_g·a_g·l_g` with `k_g, l_g ∈ O(n)` and `a_g = diag(a_1, ..., a_n)`, `a_1 ≥ ... ≥ a_n > 0`. We fix such a decomposition for each `g`. The numbers `a_i = a_i(g)` are the singular values, and `‖Λ^ig‖ = a_1a_2...a_i`.

**Lemma 2 (connecting elements).** *Let `Γ ⊂ SL_n(R)` be Zariski dense. There are a finite set `U ⊂ Γ` and a `c > 0`, such that for all `g, b ∈ SL_n(R)` there is a `u ∈ U` with `‖Λ^i(gub)‖ ≥ c·‖Λ^ig‖·‖Λ^ib‖` for all `i = 1, ..., n-1` at the same time.*

*Proof.* Let `X_i, Y_i` be linear maps of `Λ^iR^n` to itself with norm 1, for `i = 1, ..., n-1`. The set `Z_i = {u ∈ SL_n(R) : X_i·Λ^iu·Y_i = 0}` is Zariski closed. It is not everything: choose `w` with `Y_iw ≠ 0`; the vectors `Λ^iu·Y_iw`, `u ∈ SL_n(R)`, span `Λ^iR^n`, because this representation is irreducible; so not all of them are in the kernel of `X_i`. As `SL_n` is irreducible as a variety, the union of `Z_1, ..., Z_{n-1}` is not everything, and as `Γ` is Zariski dense, there is a `u ∈ Γ` outside of this union. So the number `min_i ‖X_i·Λ^iu·Y_i‖` is positive for this `u`, and it stays larger than a positive constant if the maps `X_i, Y_i` change a little. The set of all tuples `(X_1, Y_1, ..., X_{n-1}, Y_{n-1})` of maps with norm 1 is compact. So finitely many `u` and one constant `c` are enough. Apply this to `X_i = Λ^ig/‖Λ^ig‖` and `Y_i = Λ^ib/‖Λ^ib‖`. ∎

**Lemma 3 (near a flat).** *For every `C ≥ 1` there is a `C'` with this property. Let `g, h ∈ SL_n(R)` with*

(1) `‖Λ^ih‖ ≥ C^{-1}·‖Λ^ig‖·‖Λ^i(g^{-1}h)‖` *for `i = 1, ..., n-1`.*

*Then `‖g^{-1}·k_h·a_g‖ ≤ C'`.*

*Proof.* Let `a = a_g = diag(a_1, ..., a_n)`, `a_h = diag(b_1, ..., b_n)` and `k = k_g^{-1}k_h`. Then `g^{-1}h = l_g^{-1}·a^{-1}k·a_h·l_h`. By the Gram–Schmidt process `a^{-1}k = qR`, where `q ∈ O(n)` and `R = (R_ij)` is an upper triangular matrix with positive diagonal elements `ρ_1, ..., ρ_n`. Let `e_1, ..., e_n` be the standard basis. Then `‖Λ^i(a^{-1}k)(e_1∧...∧e_i)‖ = ρ_1...ρ_i`. So

`‖Λ^i(g^{-1}h)‖ ≥ ‖Λ^i(a^{-1}k)Λ^i(a_h)(e_1∧...∧e_i)‖ = b_1...b_i·ρ_1...ρ_i`.

As `‖Λ^ih‖ = b_1...b_i` and `‖Λ^ig‖ = a_1...a_i`, (1) gives `ρ_1...ρ_i ≤ C/(a_1...a_i)`. On the other hand `Λ^i(a^{-1})` makes no vector shorter than by the factor `1/(a_1...a_i)`, so `ρ_1...ρ_i ≥ 1/(a_1...a_i)`. Hence

(2) `1 ≤ (ρ_1a_1)(ρ_2a_2)...(ρ_ia_i) ≤ C` for `i = 1, ..., n`;

for `i = n` the product is 1, because all determinants are `±1`. So `ρ_ja_j ≤ C` for all `j`.

Let `i < j`. The minor of `R` with the rows `i, j+1, ..., n` and the columns `j, j+1, ..., n` is `R_ij·ρ_{j+1}...ρ_n`, because below the first row the first column of this submatrix is 0, and the rest is upper triangular. A minor is at most `‖Λ^{n-j+1}R‖ = ‖Λ^{n-j+1}a^{-1}‖ = 1/(a_ja_{j+1}...a_n)`. By (2) for `i = n` and for `j` in the place of `i`, `(ρ_{j+1}a_{j+1})...(ρ_na_n) ≥ 1/C`. So

`|R_ij| ≤ 1/(a_ja_{j+1}...a_n·ρ_{j+1}...ρ_n) ≤ C/a_j`.

So all elements `R_ija_j` of the matrix `Ra` have absolute value at most `C`, and `‖Ra‖ ≤ nC`. Finally `g^{-1}k_ha = l_g^{-1}a^{-1}k_g^{-1}k_ha = l_g^{-1}·a^{-1}ka = l_g^{-1}qRa`. So `C' = nC` is enough. ∎

**The count.** Let `Γ` be discrete and Zariski dense in `SL_n(R)`. Let `U` and `c` be as in Lemma 2, and choose for all `g, b ∈ Γ` an element `u(g,b)` as there. We use Lemma 1 with `Γ_0 = Γ`. Let `h = gub` with `u = u(g,b)` and `|b| ≤ r`. Then `g^{-1}h = ub`, and `‖Λ^i(ub)‖ ≤ ‖Λ^iu‖·‖Λ^ib‖`. So (1) holds with a constant `C` that does not depend on `g, b, r`. By Lemma 3 `‖g^{-1}k_ha_g‖ ≤ C'`.

Fix `h` and `r`. The elements `g^{-1}h` have length at most `r+C_1`, so the logarithms of the norms of `g^{-1}h` and `h^{-1}g` are at most `C_2(r+1)`. Hence `|log a_i(g)-log a_i(h)| ≤ C_2(r+1)` for all `i`. So the points `(log a_1(g), ..., log a_{n-1}(g))` lie in a cube with sides of length `2C_2(r+1)`, and this cube is covered by at most `C_3(r+1)^{n-1}` cubes with sides of length 1.

Let `g` and `g'` be two of our elements whose points lie in the same small cube. The matrices `M = g^{-1}k_ha_g` and `M' = g'^{-1}k_ha_{g'}` have norm at most `C'` and determinant `±1`, so `‖M'^{-1}‖ ≤ C'^{n-1}`. The diagonal matrix `a_g^{-1}a_{g'}` has norm at most `e^{n-1}`, since the last logarithm is minus the sum of the others. So

`g^{-1}g' = M·(a_g^{-1}a_{g'})·M'^{-1}`

has norm at most `C_4`. As `Γ` is discrete, there are at most `C_5` such elements `g^{-1}g'`. So each small cube belongs to at most `C_5` elements `g`, and `D(r,h) ≤ C_3C_5(r+1)^{n-1}`.

By Lemma 1 `m(r+2C_1) ≥ c'β(r+2C_1)/(r+1)^{n-1}` for `r ≥ C_1`. This is the inequality of part 1 for all large radii, and for the others one makes `c` smaller, since `m(r) ≥ 1`. So `γ = v`. As `γ` is the supremum of the numbers `m(r)^{1/r}`, we have `m(r) ≤ v^r`, and so `β(r) ≤ c^{-1}(r+1)^{n-1}v^r`. On the other hand `β(r+s) ≤ β(r)β(s)`, so `β(r) ≥ v^r`. `SL_n(Z)` is discrete, finitely generated, and Zariski dense by the theorem of Borel. ∎

## 3. Part 2: reduction to semisimple groups

Let `Γ ⊂ GL_n(K)` be infinite and finitely generated, `K` a number field.

*The group `H`.* Let `G` be the Zariski closure of `Γ`, `G°` its identity component, and `Γ_1 = Γ ∩ G°`, a normal subgroup of finite index in `Γ`. Let `Q` be the largest solvable normal subgroup of `G°` in the sense of algebraic groups: the preimage in `G°` of the centre of `G°/R`, where `R` is the solvable radical. Then `H = G°/Q` is a connected semisimple group with trivial centre, defined over `K`, or trivial. Let `π: G° → H` be the projection. The group `π(Γ_1)` is Zariski dense in `H`.

*`N ∩ Γ_1 = Γ ∩ Q`.* The group `Γ ∩ Q` is normal in `Γ`, because `Q` is invariant under all automorphisms of `G°`, and it is solvable, so it is in `N`. Conversely, `π(N ∩ Γ_1)` is amenable and normal in `π(Γ_1)`. By Tits it has a solvable subgroup of finite index, since the characteristic is 0. So the identity component of its Zariski closure is solvable. This closure is normal in `H`, because `π(Γ_1)` is dense. As `H` is semisimple, the identity component is trivial, so the closure is finite; a finite normal subgroup of a connected group is central, so it is trivial. Hence `N ∩ Γ_1 ⊂ Q`.

Let `Γ̄ = Γ/N` and let `Γ_0` be the image of `Γ_1` in `Γ̄`. It is a normal subgroup of finite index, and `π` gives an injective map of `Γ_0` onto a Zariski dense subgroup of `H`. By Theorem 2 of the page on coins `γ(Γ) = γ(Γ̄)`. If `H` is trivial, then `Γ̄` is finite, `Γ` is amenable, and `γ(Γ) = 1` is the growth rate of the finite group `Γ̄`. From now on let `H` be nontrivial. We regard `Γ_0` as a subgroup of `H(K)`, and we replace `K` by a finite extension over which `H` is split. We have to show that `γ(Γ̄) = v(Γ̄)`, and by Lemma 1 it is enough to bound `D(r)` for `Γ̄` and `Γ_0` by a polynomial.

*Discreteness.* `Γ_0` has finite index in a finitely generated group, so it is finitely generated. Choose an embedding of `H` into some `SL_M`, defined over `K`. There is a finite set `P` of places of `K`, which contains all archimedean ones, such that the coefficients of the elements of `Γ_0` are integral at all places outside of `P`. For every `C` there are only finitely many elements of `K` that are integral outside of `P` and have absolute value at most `C` at all `v ∈ P`. So:

(3) If `Ω_v ⊂ H(K_v)` is a compact set for each `v ∈ P`, then only finitely many elements of `Γ_0` lie in `Ω_v` for all `v ∈ P`.

*Representations.* Let `A` be a maximal split torus of `H`, `B = A𝐍` a Borel subgroup with the unipotent radical `𝐍`, and `l = dim A`. There are irreducible representations `ϱ_1, ..., ϱ_l` of `H` on vector spaces `V_1, ..., V_l` over `K`, whose highest weights `χ_1, ..., χ_l` are positive multiples of the fundamental weights. As `H` is split, they stay irreducible over every larger field.

For each `v ∈ P` we use the following standard facts about split groups over local fields of characteristic 0 (Bruhat and Tits, *Groupes réductifs sur un corps local* I, 4.4.3; for archimedean places Cartan and Iwasawa; see also Quint, Comment. Math. Helv. 77 (2002), section II). There are a compact subgroup `𝐊` of `H(K_v)` and a norm on each `V_i ⊗ K_v` that is invariant under `𝐊`, such that the following holds. Let `A^+` be the set of all `a ∈ A(K_v)` with `|α(a)| ≥ 1` for all positive roots `α`.

- `H(K_v) = 𝐊A^+𝐊` and `H(K_v) = 𝐊A(K_v)𝐍(K_v)`.
- The norm of a vector is at least the norm of each of its weight components, and `ϱ_i(a)`, `a ∈ A^+`, has the operator norm `|χ_i(a)|`. Every weight `μ` of `ϱ_i` satisfies `|μ(a)| ≤ |χ_i(a)|` for `a ∈ A^+`. Hence `‖ϱ_i(a^{-1})w‖ ≥ |χ_i(a)|^{-1}‖w‖` for `a ∈ A^+` and all `w`.

We write `g = k_ga_gl_g` with `k_g, l_g ∈ 𝐊` and `a_g ∈ A^+`; this depends on `v`. So `‖ϱ_i(g)‖_v = |χ_i(a_g)|_v`.

## 4. Part 2: the two lemmas for `H`

**Lemma 2'.** *There are a finite set `U ⊂ Γ_0` and a `c > 0`, such that for all `g, b ∈ Γ_0` there is a `u ∈ U` with `‖ϱ_i(gub)‖_v ≥ c·‖ϱ_i(g)‖_v·‖ϱ_i(b)‖_v` for all `i = 1, ..., l` and all `v ∈ P` at the same time.*

*Proof.* As for Lemma 2. For given maps `X_{i,v}, Y_{i,v} ≠ 0` of `V_i ⊗ K_v` to itself let `Z_{i,v}` be the set of all `u ∈ Γ_0` with `X_{i,v}ϱ_i(u)Y_{i,v} = 0`. It is contained in a Zariski closed subset of `H` over `K_v` that is not everything, since `ϱ_i` is irreducible over `K_v`. If `Z_{i,v}` were Zariski dense in `H` over `K`, it would also be dense in `H` over `K_v`, since it consists of points over `K`. So the Zariski closure of `Z_{i,v}` over `K` is not `H`. As `H` is connected, it is irreducible as a variety, so the finitely many sets `Z_{i,v}` do not cover the Zariski dense group `Γ_0`. The rest is the same compactness argument as before: the spaces `V_i ⊗ K_v` are locally compact, each `X ≠ 0` has a multiple whose norm lies between 1 and a constant, and these maps form a compact set. ∎

**Lemma 3'.** *Let `v ∈ P`. For every `C ≥ 1` there is a compact set `Ω ⊂ H(K_v)` with this property. Let `g, h ∈ H(K_v)` with `‖ϱ_i(h)‖ ≥ C^{-1}‖ϱ_i(g)‖·‖ϱ_i(g^{-1}h)‖` for `i = 1, ..., l`. Then `g^{-1}k_ha_g ∈ Ω`.*

*Proof.* Let `a = a_g` and `k = k_g^{-1}k_h`, and write `a^{-1}k = q·a'·n` with `q ∈ 𝐊`, `a' ∈ A(K_v)`, `n ∈ 𝐍(K_v)`. Let `w_i ∈ V_i` be a vector with the highest weight `χ_i`. It is fixed by `𝐍`. So `‖ϱ_i(a^{-1}k)w_i‖ = |χ_i(a')|·‖w_i‖`. As `g^{-1}h = l_g^{-1}·a^{-1}k·a_h·l_h`, we get `‖ϱ_i(g^{-1}h)‖ ≥ |χ_i(a_h)|·|χ_i(a')|`. With `‖ϱ_i(h)‖ = |χ_i(a_h)|` and `‖ϱ_i(g)‖ = |χ_i(a)|` the assumption gives `|χ_i(a')| ≤ C|χ_i(a)|^{-1}`. On the other hand `‖ϱ_i(a^{-1}k)w_i‖ ≥ |χ_i(a)|^{-1}‖w_i‖`. So

`1 ≤ |χ_i(a'a)| ≤ C` for `i = 1, ..., l`.

The characters `χ_1, ..., χ_l` generate a subgroup of finite index in the group of all characters of `A`. So `a'a` lies in a compact subset `Ω_1` of `A(K_v)`, which depends only on `C`.

Let `n_1 = a^{-1}na ∈ 𝐍(K_v)`. We show that `n_1` lies in a compact set. Let `φ_i` be the linear form on `V_i ⊗ K_v` that gives the coordinate at `w_i` with respect to the decomposition into weight spaces. So `φ_i(ϱ_i(a)x) = χ_i(a)φ_i(x)`, and `|φ_i(x)| ≤ C_6‖x‖`. We have `(a'n)^{-1} = k^{-1}aq`, so `‖ϱ_i((a'n)^{-1})‖ = |χ_i(a)|`. On the other hand

`(a'n)^{-1} = n^{-1}a'^{-1} = a·n_1^{-1}·a^{-1}a'^{-1} = a·n_1^{-1}·(a'a)^{-1}`.

So `|χ_i(a)|·|φ_i(ϱ_i(n_1^{-1})ϱ_i(a'a)^{-1}x)| ≤ C_6|χ_i(a)|·‖x‖` for all `x`. As `a'a ∈ Ω_1`, there is a `C_7` with

`|φ_i(ϱ_i(n_1^{-1})x)| ≤ C_7‖x‖` for all `x` and all `i`.

In other words: in the dual representations the vectors `n_1·φ_i`, `i = 1, ..., l`, are bounded. Consider the map `𝐍 → V_1^* ⊕ ... ⊕ V_l^*`, `n ↦ (n·φ_1, ..., n·φ_l)`. The orbits of a unipotent group on an affine variety are closed (Kostant and Rosenlicht). The stabiliser of `(φ_1, ..., φ_l)` in `𝐍` is trivial: `φ_i` has the lowest weight of `V_i^*`, so the stabiliser of the line through `φ_i` is a parabolic subgroup that contains the opposite Borel subgroup `B^-`; it is the maximal parabolic subgroup `P_i^-` that belongs to the `i`-th fundamental weight. The intersection of all `P_i^-` is `B^-`, and `𝐍 ∩ B^- = 1`. As the characteristic is 0, the map is an isomorphism of `𝐍` onto a closed subvariety. So its inverse is given by polynomials, and `n_1` lies in a compact subset `Ω_2` of `𝐍(K_v)`, which depends only on `C`.

Finally `g^{-1}k_ha_g = l_g^{-1}·a^{-1}ka = l_g^{-1}·q·a'na = l_g^{-1}q·(a'a)·n_1 ∈ 𝐊Ω_1Ω_2`. ∎

**The count.** Choose `u(g,b)` for `g, b ∈ Γ_0` as in Lemma 2'. Let `h = gub`, `|b| ≤ r`, where `|b|` is the word length in `Γ̄`. As in section 2 the assumption of Lemma 3' holds for each `v ∈ P`, with a constant that does not depend on `g, b, r`. So `g^{-1}k_ha_g` lies in a compact set `Ω_v`, for each `v ∈ P`.

Fix `h` and `r`. The element `ub ∈ Γ_0` has length at most `r+C_1` in `Γ̄`. `Γ_0` has finite index in `Γ̄`, so its length for a finite generating set of `Γ_0` is at most `C_2(r+1)`. So the logarithms of the norms of `ϱ_i(g^{-1}h)` and `ϱ_i(h^{-1}g)` at all `v ∈ P` are at most `C_3(r+1)`. Hence

`| log|χ_i(a_g)|_v - log|χ_i(a_h)|_v | ≤ C_3(r+1)`.

So the points `(log|χ_i(a_g)|_v)_{i,v}` lie in a cube of dimension `l|P|` with sides of length `2C_3(r+1)`. It is covered by at most `C_4(r+1)^{l|P|}` cubes with sides of length 1. If the points of `g` and `g'` lie in the same small cube, then for each `v ∈ P` the element `a_g^{-1}a_{g'}` lies in a compact subset of `A(K_v)`, and so

`g^{-1}g' = (g^{-1}k_ha_g)·(a_g^{-1}a_{g'})·(g'^{-1}k_ha_{g'})^{-1}`

lies in a compact subset of `H(K_v)`. These compact sets do not depend on `g, g', h, r`. By (3) there are at most `C_5` such elements. So `D(r,h) ≤ C_4C_5(r+1)^{l|P|}`.

By Lemma 1 `γ(Γ̄) = v(Γ̄)`. This proves part 2. If `N` is trivial, then `Γ̄ = Γ`. ∎
