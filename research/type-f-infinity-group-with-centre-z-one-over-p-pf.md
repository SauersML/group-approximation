---
rg: 2
id: type-f-infinity-group-with-centre-z-one-over-p-pf
kind: route
title: Build a Thompson group from Abels' matrix groups in which only the inner indices are split
target: type-f-infinity-group-with-centre-z-one-over-p
requires: []
---

[WZ] is S. Witzel, M. Zaremsky, *Thompson groups for systems of groups, and their finiteness properties*, Groups Geom. Dyn. 12 (2018); numbers are those of arXiv:1405.5491v3. Let `R = Z[1/p]` and let `P` be the group of the powers `p^i`, `i` in `Z`.

## Step 1. The groups and the splitting maps

For `n >= 1` let `G_n` be the group of upper triangular matrices `A = (a_ij)` over `R`, with rows and columns `0, 1, ..., n+1`, such that `a_00 = a_{n+1,n+1} = 1` and `a_ii` is in `P` for `1 <= i <= n`. The indices `1, ..., n` are called *inner*. Matrices act on columns; `e_0, ..., e_{n+1}` is the standard basis of `V = R^{n+2}`, `e_i*` are the coordinate functions, and `V_k` is the span of `e_0, ..., e_k`.

The group of all upper triangular matrices of size `n+2` with first and last diagonal entry 1 and units of `R` on the diagonal is of type `F_n` (Abels and Brown; [WZ], Theorem 7.3, where it is called `Ab_{n+1}(Z[1/p])`). The units are `±p^i`, so `G_n` has index `2^n` in it. **So `G_n` is of type `F_n`.** It is torsion-free, because an element of finite order has diagonal entries of finite order in `P`, so it is unipotent.

For `1 <= k <= n` define `κ_k: G_n -> G_{n+1}` as follows. Let `π` be the monotone map from `{0, ..., n+2}` onto `{0, ..., n+1}` that takes the value `k` twice, at `k` and at `k+1`. The entry of `Aκ_k` at `(i,j)` is `a_{π(i)π(j)}`, except that it is 0 if `i > j`, and also if `i = k < j`. This is the map of [WZ], Section 7, for the index `k`. We need only the maps for inner `k`.

**Lemma 1.** `κ_k` is an injective homomorphism. Its image consists of all `X` in `G_{n+1}` for which there is `c` in `P` with

`X(e_k - e_{k+1}) = c(e_k - e_{k+1})` and `e_k* X = c e_k*`.

For such `X` the matrix `A` with `Aκ_k = X` arises by deleting row and column `k`.

*Proof.* From the definition, `X = Aκ_k` has the two properties, with `c = a_kk`. The space `R^{n+3}` is the direct sum of the line spanned by `e_k - e_{k+1}` and of the kernel `U` of `e_k*`, which is spanned by the `e_i` with `i != k`. A matrix `X` with the two properties preserves both. On the line it is multiplication by `c`. On `U` its matrix, in the basis of the `e_i`, is `X` without row and column `k`, which is an element `A` of `G_n`. The number `c` is the entry `a_kk` of `A`, as one sees by comparing the coefficients
of `e_{k+1}` in the first property. So `X` is determined by `A`, products go to products, and every `A` occurs. []

Let `G_0` be the group of the matrices `(1 r; 0 1)`, `r` in `R`, with no inner index. For `m <= n` let `ι: G_m -> G_n` add new inner indices `m+1, ..., n`, just before the last index, on which the matrix is the identity. For `k > n` let `κ_k: G_n -> G_{n+1}` be `ι`. (In [WZ] the index starts at 1. The group `G_0` is used only in the proof of Lemma 2, for `n = 1`; it plays no other role.)

**Lemma 2.** The groups `G_n` with the maps `ι`, `κ_k` and trivial homomorphisms to the symmetric groups form a properly graded cloning system in the sense of [WZ], Definitions 2.16 and 2.18.

*Proof.* As the homomorphisms to the symmetric groups are trivial, the conditions are: `κ_k` is a homomorphism; `κ_l κ_k = κ_k κ_{l+1}` for `k < l` (maps are written on the right); compatibility with `ι`; and proper grading. The first is Lemma 1. For the second, both sides give the matrix with entries `a_{π(i)π(j)}`, where `π` takes the values `k` and `l` twice, except that the row of the first of the two copies of `k`, and that of the first copy of `l`, is zero to the right of the diagonal, and all entries below the diagonal are zero.
Compatibility: doubling an inner index `k <= m` does not touch the added trivial indices, and doubling a trivial index gives two trivial indices. Proper grading asks the following: if `h` is in `G_n`, `1 <= k <= n`, and `hκ_k` is trivial at the last inner index `n+1` (row and column `n+1` are those of the identity), then `h` is trivial at the inner index `n`, that is, `h` comes from `G_{n-1}`. This holds, because row `n+1` of `hκ_k` contains all entries of row `n` of `h`, and column `n+1` of `hκ_k` contains all entries of column `n` of `h` above the diagonal. []

By [WZ], Definition 2.25, the cloning system gives a group `𝒯`. Its elements are classes `[T, A, U]`, where `T` and `U` are finite rooted binary trees with the same number `n` of leaves and `A` is in `G_n`. The class does not change if the `k`-th leaf of `T` and of `U` is split and `A` is replaced by `Aκ_k`. Multiplication is `[T, A, U][U, B, W] = [T, AB, W]`; any two elements can be brought into this form. The map `[T, A, U] -> [T, 1, U]` is a homomorphism onto Thompson's group `F`. For a fixed `T` the map `A -> [T, A, T]` is injective.
The kernel of the homomorphism onto `F` is the union of the images of these maps, which is directed, since two trees have a common refinement. So the kernel is torsion-free, as the `G_n` are. `F` is torsion-free, so `𝒯` is torsion-free.

## Step 2. The centre

**Lemma 3.** The centre of `G_n`, `n >= 1`, consists of the matrices `z_n(r) = 1 + r E_{0,n+1}`, `r` in `R`.

*Proof.* These matrices are central, since the first and the last diagonal entry of every element of `G_n` are 1. Let `A` commute with all diagonal matrices of `G_n`. For two different indices `i, j` with `{i, j} != {0, n+1}` there is a diagonal matrix in `G_n` with different entries at `i` and `j`. So `A` is diagonal up to the entry at `(0, n+1)`. If `A` commutes with `1 + E_{i,i+1}` for `0 <= i <= n` as well, then `a_ii = a_{i+1,i+1}` for these `i`. So all diagonal entries are 1. []

Every `κ_k` with inner `k` maps `z_n(r)` to `z_{n+1}(r)`: we have `π(i) = 0` only for `i = 0`, `π(j) = n+1` only for `j = n+2`, and the exceptional row `k` is not the row 0. So `ζ(r) = [T, z_n(r), T]` does not depend on the tree `T`, because any two trees have a common refinement. It is central:

`ζ(r)[T, A, U] = [T, z_n(r)A, U] = [T, A z_n(r), U] = [T, A, U]ζ(r)`.

Conversely let `g` be central in `𝒯`. Its image in `F` is central, so it is trivial, because `F` has trivial centre. So `g = [T, A, T]` for a tree `T` with `n` leaves. It commutes with all `[T, B, T]`, so `A` is central in `G_n`, and `g = ζ(r)` for some `r`. **So the centre of `𝒯` is `ζ(R)`, isomorphic to `Z[1/p]`.**

## Step 3. The complex

[WZ], Sections 4 and 5, construct a cubical complex `𝒳`, the Stein--Farley complex, on which `𝒯` acts, for every properly graded cloning system. We use the following facts. The vertices are the elements of a poset `𝒫` in which any two elements have a join ([WZ], Lemma 4.3), and every vertex has a number of *feet*, an integer `>= 1`, which grows strictly along `<`. The complex `𝒳` consists of the *elementary* simplices of the order complex of `𝒫`, and it is contractible ([WZ], Proposition 4.8).
The stabilizer of a vertex with `n` feet is isomorphic to `G_n`, and stabilizers of cells have finite index in such groups ([WZ], Lemma 4.9). There are finitely many orbits of cells all of whose vertices have at most `r` feet ([WZ], Lemma 5.5). The number of feet is a Morse function, and the descending link of a vertex with `n` feet is a complex `L_n`, described below ([WZ], Observation 5.8).

**Claim.** *Suppose that for every `m` the complex `L_n` is `(m-1)`-connected for all large `n`. Then `𝒯` is of type `F_∞`.*

*Proof.* (Compare [WZ], Proposition 5.9. There the groups `G_n` with small `n` are replaced by trivial groups. The new system is in general not properly graded, so we argue directly.) Fix `m >= 1`. For `n >= m` the group `G_n` is of type `F_m`, by Step 1. Let `𝒳'` be the full subcomplex of `𝒳` on the vertices with at least `m` feet. It is contractible: the set `𝒫'` of the elements of `𝒫` with at least `m` feet is closed under joins, so its order complex is contractible. If `x` is in `𝒫'` and `x < y`, the whole interval `[x, y]` is in `𝒫'`.
So the proof of [WZ], Proposition 4.8, which passes from the order complex to the elementary simplices by looking at such intervals, applies to `𝒫'` without change. All stabilizers of cells of `𝒳'` are of type `F_m`. The descending link in `𝒳'` of a vertex with `n > m` feet consists of the simplices of `L_n` that belong to matchings with at most `n - m` edges. So it contains the `(n-m-1)`-skeleton of `L_n`. If `n` is large, `L_n` is `(m-1)`-connected and `n - m - 1 >= m`, so this descending link is `(m-1)`-connected.
By Brown's criterion, in the form of [WZ], Corollary 5.4, `𝒯` is of type `F_m`. []

We describe `L_n` ([WZ], Section 5.3). A *matching* `Γ` is a subset of `{1, ..., n-1}` that does not contain two consecutive numbers; think of `k` as the edge that joins the inner indices `k` and `k+1`. If `Γ` has `q` elements, let `κ_Γ: G_{n-q} -> G_n` be the product of the corresponding `q` splitting maps.
The simplices of `L_n` are the pairs `(A, Γ)` with `A` in `G_n` and `Γ` a non-empty matching, where `(A, Γ)` and `(B, Γ)` are the same simplex if `B^{-1}A` is in the image of `κ_Γ`. Faces are given by the subsets of `Γ`.

By Lemma 1, used repeatedly, *the image of `κ_Γ` is the intersection of the images of the `κ_k`, `k` in `Γ`* (here `κ_k: G_{n-1} -> G_n`): if `X` in `G_n` satisfies the two conditions of Lemma 1 for all `k` in `Γ`, delete row and column `k` for one of them; the conditions for the other elements of `Γ` remain, since for `l != k` in `Γ` the vectors `e_l, e_{l+1}` lie in the kernel of `e_k*`.

**The model.** Let `Y_n` be the following complex. A vertex is a triple `(k, u, f)`, where `1 <= k <= n-1`, `u` is in `V = R^{n+2}`, `f` is a linear function on `V`, and
- `u = -e_{k+1} + a e_k + w` with `a` in `R` and `w` in `V_{k-1}`;
- `f` vanishes on `V_{k-1}` and `f(e_k)` is in `P`;
- `f(u) = 1`.

We call `k` the type. Two vertices `(k, u, f)` and `(l, u', f')` are joined if `|k - l| >= 2` and `f(u') = 0 = f'(u)`. A finite set of vertices is a simplex if any two of them are joined. So `Y_n` is a flag complex. Note: *if `k <= l - 2`, then `f'(u) = 0` holds automatically*, because `u` is in `V_{k+1}`, which is contained in `V_{l-1}`.

The *standard vertex* of type `k` is `s_k = (k, e_k - e_{k+1}, e_k*)`. The group `G_n` acts on `Y_n` by `A(k, u, f) = (k, c^{-1}Au, c fA^{-1})`, where `c` is the diagonal entry of `A` at `k+1`. By Lemma 1 the stabilizer of `s_k` is the image of `κ_k`: if `A` fixes `s_k`, then `A(e_k - e_{k+1}) = c(e_k - e_{k+1})` and `e_k* A = c e_k*`.

**Lemma 4.** `G_n` acts transitively on the simplices of `Y_n` with a given set of types. So `(A, Γ) -> {A s_k : k in Γ}` is an isomorphism from `L_n` to `Y_n`.

*Proof.* Let `(k_i, u_i, f_i)`, `1 <= i <= q`, be the vertices of a simplex, `k_1 < ... < k_q`. So `f_i(u_j)` is 1 for `i = j` and 0 otherwise. Put `b_i = f_i(e_{k_i})`, an element of `P`. Define one after the other

`y_i = b_i^{-1} ( e_{k_i} - sum_{l < i} f_l(e_{k_i}) y_l )`.

Then `y_i` is in `b_i^{-1} e_{k_i} + V_{k_i - 1}`, and `f_l(y_i)` is 1 for `l = i` and 0 otherwise. Indeed for `l > i` the function `f_l` vanishes on `V_{k_l - 1}`, which contains `y_i`; for `l = i` the terms `f_i(y_l)`, `l < i`, vanish for the same reason; for `l < i` one uses induction. Let `A` be the linear map with

- `A e_{k_i} = y_i` and `A e_{k_i + 1} = y_i - u_i`, for `1 <= i <= q`;
- `A e_j = e_j - sum_i f_i(e_j) y_i` for all other `j`.

In the last line only those `i` with `k_i < j` contribute. So `A` is upper triangular. Its diagonal entries are `b_i^{-1}` at `k_i` and 1 elsewhere, and `0` and `n+1` are not among the `k_i`. So `A` is in `G_n`. By construction `A(e_{k_i} - e_{k_i+1}) = u_i`. All `f_i` vanish on `A e_j` for the other `j`, and on `y_l - u_l`, and `f_i(y_l)` is 1 for `i = l` and 0 otherwise. So `f_i A = e_{k_i}*`. The diagonal entry of `A` at `k_i + 1` is 1, so `A s_{k_i} = (k_i, u_i, f_i)`. This proves the first statement.
The standard vertices of the types in a matching form a simplex, and the stabilizer of all of them is the image of `κ_Γ`. So the map in the lemma is well defined and bijective, and it respects faces. []

## Step 4. Connectivity

For a set `Δ` contained in `{1, ..., n-1}` let `Y_n(Δ)` be the full subcomplex of `Y_n` on the vertices with type in `Δ`.

**Lemma 5.** Let `v` be a vertex of `Y_n` of type `k`. The link of `v` in `Y_n(Δ)` is isomorphic to `Y_{n-1}(Δ')`, where `Δ'` arises from `Δ` by removing `k-1, k, k+1` and lowering all numbers above `k+1` by 1.

*Proof.* By Lemma 4 we may take `v = s_k`. A vertex `(l, u, f)` with `|l - k| >= 2` is joined to `s_k` if and only if `u` is in the kernel `U` of `e_k*` and `f(e_k) = f(e_{k+1})`. Identify `U` with `R^{n+1}` by its basis, the `e_i` with `i != k`, in their order. Then `(l, u, f)` goes to `(l, u, f|U)` if `l < k`, and to `(l-1, u, f|U)` if `l > k`. As `l` and `l+1` are different from `k`, this is a vertex of `Y_{n-1}`. Conversely a function on `U` has a unique extension with `f(e_k) = f(e_{k+1})`.
The conditions on `f` are respected: if `l >= k+2`, `f` vanishes on `e_{k+1}`, hence on `e_k`; if `l <= k-2`, there is no condition on `f(e_k)`. The relation "joined" is respected, since only values `f(u')` with `u'` in `U` occur, and since types on different sides of `k` differ by at least 4 before and at least 3 after. []

So the link of a simplex with `d+1` vertices in `Y_n(Δ)` is isomorphic to some `Y_{n-d-1}(Δ')` with `|Δ'| >= |Δ| - 3(d+1)`.

**Lemma 6.** If `|Δ| >= 1`, then `Y_n(Δ)` is `(h(|Δ|) - 1)`-connected, where `h(m)` is the integral part of `(m-1)/4`.

Here `(-1)`-connected means non-empty, and there is no condition for smaller numbers.

*Proof.* Induction on `m = |Δ|`. For `m <= 4` the complex is not empty. Let `m >= 5` and `q = h(m) - 1 >= 0`. Let `j` be the smallest element of `Δ`, let `w = s_j`, and put

`X = Y_n(Δ)`, `X_1 = Y_n(Δ minus {j})`, `X_0 = Y_n(Δ minus {j, j+1})`.

We check the assumptions of [WZ], Proposition 5.13 (a version of Hatcher's flow, due to A. Putman); its conclusion is that `X` is `q`-connected.

1. *`X_0` is `(q-1)`-connected*, by induction, since `h(m-2) >= h(m) - 1`.
2. *`(X, X_0)` is `q`-connected.* The vertices of `X` outside of `X_0` have type `j` or `j+1`. No two of them are joined. So `X` arises from `X_0` by attaching cones over the links of these vertices. By Lemma 5 these links are complexes `Y_{n-1}(Δ')` with `|Δ'| >= m - 3`, so they are `(q-1)`-connected by induction, since `h(m-3) >= h(m) - 1`.
3. *The link of a `d`-simplex in `X`, and also in `X_0`, is `(q - d - 2)`-connected.* In both cases the link is a complex `Y(Δ')` with `|Δ'| >= m' := m - 2 - 3(d+1) = m - 3d - 5`. If `m' >= 1`, it is at least `(h(m') - 1)`-connected, and `h(m') >= h(m) - (d+2)`, because `3d + 5 <= 4(d+2)`. So it is `(q - d - 2)`-connected. If `m' <= 0`, then `q <= (3d+4)/4 - 1 = 3d/4 <= d`, so `q - d - 2 <= -2` and there is no condition.
   This is more than [WZ] ask for, and it is needed. They assume `(q - 2d - 2)`-connected, for the use of their Lemma 5.12, which makes a map from a sphere to `X_0` injective on simplices. That lemma is not correct with this weaker assumption: for a sphere of dimension 2, a complex that consists of one edge satisfies it, but no map from the boundary of a tetrahedron to an edge is injective on simplices; it is correct with `q - d - 2`, see A. Genevois, A. Lonjou, C. Urech, arXiv:2010.07225, Lemma 5.19, where the error in the older proof is explained. The sphere is mapped to `X_0`, so the links in `X_0` matter. With the corrected lemma the proof of Proposition 5.13 works as printed.
4. *`X` is a flag complex*, so it is conical at `w`.
5. *The exchange condition.* Let `v = (k, u, f)` be a vertex of `X_0` that is not in the star of `w`. As `j` is the smallest element of `Δ`, we have `k >= j + 2`. Let `t = e_j*(u)` and `v' = (k, u - t e_j, f)`. As `f` vanishes on `V_{k-1}`, which contains `e_j`, we have `f(u - t e_j) = 1`, so `v'` is a vertex of `X_0`. It is joined to `w`, because `e_j*(u - t e_j) = 0` and `f` vanishes on `e_j - e_{j+1}`.
   Let `(l, u', f')` be a vertex of `X_1` that is joined to `v`. Then `f(u') = 0`, and `f'(u - t e_j) = -t f'(e_j) = 0`, because `l > j`, so that `f'` vanishes on `V_{l-1}`, which contains `e_j`. So it is joined to `v'`. Hence the link of `v` in `X_1` is contained in the link of `v'` in `X_1`. By Lemma 5 the link of `v` in `X_1` is `Y_{n-1}(Δ')` with `|Δ'| >= m - 4 >= 1`, and it is `(q-1)`-connected by induction, since `h(m-4) = h(m) - 1`. []

For `Δ = {1, ..., n-1}` we see that `L_n`, which is isomorphic to `Y_n`, is `(h(n-1) - 1)`-connected, and `h(n-1)` tends to infinity with `n`. By the claim in Step 3, `𝒯` is of type `F_∞`. With Step 2 this proves the first part of the theorem, with `𝒯_p = 𝒯`.

## Step 5. The quotient by `Z`

Let `N = ζ(Z)`, a central infinite cyclic subgroup. `𝒯/N` is of type `F_∞`, because `𝒯` and `N` are (R. Geoghegan, *Topological methods in group theory*, Theorem 7.2.21). Its centre contains `ζ(R)/N`. Let `g` in `𝒯` be central modulo `N`. Its image in `F` is central, hence trivial, so `g = [T, A, T]`. For every `B` in `G_n` the matrix `BAB^{-1}` is the product of `A` with some `z_n(r)`, so it differs from `A` only in the entry `(0, n+1)`. The proof of Lemma 3 applies: with diagonal `B` we see that `A` is diagonal up to the entry `(0, n+1)`,
and with `B = 1 + E_{i,i+1}`, `0 <= i <= n`, that all diagonal entries are 1, since `(i, i+1)` is not `(0, n+1)`. So `g` is in `ζ(R)`, and the centre of `𝒯/N` is `ζ(R)/N`, isomorphic to `Z[1/p]/Z`. QED
