---
rg: 2
id: fp-infinity-group-with-infinitely-generated-centre-pf
kind: route
title: The order complex of one directed poset, homology instead of homotopy, and cycles that are pushed into a star
target: fp-infinity-group-with-infinitely-generated-centre
requires: []
---

Let `R = Z[1/p]`, `P` the group of the powers `p^i`, `i` in `Z`. Maps are written on the right where this is said.

**The quoted theorem.** (AB) *The group `G_n` defined below is of type `FP_n`, for every `n >= 1`.* H. Abels and K. S. Brown (1987) prove this, even type `F_n`, for the group with all units `±p^i` on the inner diagonal; `G_n` has index `2^n` in it, and type `FP_n` passes to subgroups of finite index.

## 0. Algebra and conventions

A `ZG`-module is of type `FP_m` if it has a projective resolution that is finitely generated in the degrees `<= m`. `G` is of type `FP_m` if the trivial module `Z` is, and of type `FP_∞` if this holds for all `m`.

(A0) Let `0 -> K -> C -> M -> 0` be exact, `C` of type `FP_m` and `K` of type `FP_{m-1}`. Then `M` is of type `FP_m`. (For `m = 0` there is no condition on `K`: a quotient of a finitely generated module is finitely generated.)

(A1) If `H < G` has type `FP_m`, then `Z[G/H]` is a `ZG`-module of type `FP_m`. (`ZG` is free over `ZH`, so one can induce a resolution.)

(A2) Let `M` be a `ZG`-module, let `C_m -> ... -> C_0 -> M -> 0` be exact at `C_{m-1}, ..., C_0, M`, and let `C_i` be of type `FP_{m-i}`. Then `M` is of type `FP_m`. (Induction on `m`, for all modules: for `m >= 1` the kernel `K` of `C_0 -> M` is the image of `C_1`, and it is of type `FP_{m-1}` by induction. Use (A0) for `0 -> K -> C_0 -> M -> 0`.)

All homology is reduced and has integer coefficients. The order complex of a poset has the finite chains as simplices. For a vertex `v` and a chain `a` whose simplices do not contain `v` but span simplices with `v`, `v*a` is the cone; `∂(v*a) = a - v*∂a`.

## 1. The matrices

For `n >= 1` let `G_n` be the group of upper triangular matrices `A = (a_ij)` over `R`, with rows and columns `0, 1, ..., n+1`, such that `a_00 = a_{n+1,n+1} = 1` and `a_ii` is in `P` for `1 <= i <= n`. The indices `1, ..., n` are called *inner*. `e_0, ..., e_{n+1}` is the standard basis of `V = R^{n+2}`, `e_i*` are the coordinate functions, and `V_k` is the span of `e_0, ..., e_k`.

For `1 <= k <= n` define `κ_k: G_n -> G_{n+1}` as follows. Let `π` be the monotone map from `{0, ..., n+2}` onto `{0, ..., n+1}` that takes the value `k` twice, at `k` and at `k+1`. The entry of `Aκ_k` at `(i,j)` is `a_{π(i)π(j)}`, except that it is 0 if `i > j`, and also if `i = k < j`. (This is a splitting map of S. Witzel and M. Zaremsky, arXiv:1405.5491, Section 7. The two outer indices are never split.)

**Lemma 1.** `κ_k` is an injective homomorphism. Its image consists of all `X` in `G_{n+1}` for which there is `c` in `P` with

`X(e_k - e_{k+1}) = c(e_k - e_{k+1})` and `e_k* X = c e_k*`.

For such `X` the matrix `A` with `Aκ_k = X` arises by deleting row and column `k`.

*Proof.* From the definition, `X = Aκ_k` has the two properties, with `c = a_kk`. The space `R^{n+3}` is the direct sum of the line spanned by `e_k - e_{k+1}` and of the kernel `U` of `e_k*`, which is spanned by the `e_i` with `i != k`. A matrix `X` with the two properties preserves both. On the line it is multiplication by `c`. On `U` its matrix, in the basis of the `e_i`, is `X` without row and column `k`, which is an element `A` of `G_n`. The number `c` is the entry `a_kk` of `A`, as one sees by comparing the coefficients
of `e_{k+1}` in the first property. So `X` is determined by `A`, products go to products, and every `A` occurs. []

**Two different splittings commute:** `κ_l κ_k = κ_k κ_{l+1}` for `k < l` (maps on the right). Both sides give the matrix with entries `a_{π(i)π(j)}`, where `π` takes the values `k` and `l` twice, except that the row of the first copy of `k` and the row of the first copy of `l` are 0 to the right of the diagonal, and everything below the diagonal is 0.

## 2. The groupoid

A *forest* `F` with `m` roots and `n` leaves consists of `m` finite binary trees in a row with `n` leaves in all. The *trivial* forest, written 1, has only roots, which are its leaves. A *caret* is a node with its two children. `FF'` means: put `F'` on the leaves of `F`. Two forests with the same number of roots have a common refinement, and one can cancel: `EF = EF'` implies `F = F'`, and `FH = F'H` implies `F = F'` (a leaf of `F` is the node of `FH` above a certain interval of leaves, and a node of a binary tree is determined by its interval).

For `A` in `G_m` let `Aκ_F` in `G_n` be the result of splitting the inner indices along `F`. Because different splittings commute, this does not depend on the order. So `κ_F` is an injective homomorphism `G_m -> G_n`, and `κ_{FF'} = κ_F κ_{F'}`, first `F`, then `F'`.

Morphisms from `m` to `n` (`m, n >= 1`): classes `[E, A, E']`, `E` with `m` roots, `E'` with `n` roots, both with `N` leaves,
`A` in `G_N`; splitting the same leaf in `E`, `E'` and `A` changes nothing. `[E, A, E'][E', B, E''] = [E, AB, E'']`.
To compose two classes one refines them until the middle forests agree; by left cancellation the result does not depend on the choices. This is a groupoid, the inverse of `[E, A, E']` is `[E', A^{-1}, E]`, and any two objects are connected. `𝒯 = Hom(1, 1)`. `G_n` sits in `Hom(n, n)` as `[1, A, 1]`, because the maps `κ_F` are injective.
For a forest `F` with `m` roots and `n` leaves let `λ_F = [F, 1, 1]` in `Hom(m, n)`. The one rule we need:

(1) `B λ_F = λ_F (Bκ_F)` for `B` in `G_m`.

Also `λ_F λ_{F'} = λ_{FF'}`. Rule (1) holds because both sides are `[F, Bκ_F, 1]`.

## 3. The poset

`𝒫` is the set of all cosets `gG_n`, `n >= 1`, `g` in `Hom(1, n)`. We say `gG_n` has `n` *feet*.
(We write `gG` if the number of feet is clear.) Order: `gG_m <= gλ_F G_n` for every forest `F` with `m` roots and `n` leaves. By (1) this does not depend on the choice of `g` in
`gG_m`, and it is transitive. Feet grow strictly along `<`. `𝒯` acts from the left.

(2) *Every finite subset has an upper bound.* Let `g = [T, A, E]`. Then `gλ_E = [T, A, 1]`, so `gG_n <= λ_T G_N`. And
`λ_T G_N <= λ_{T'} G_{N'}` if the tree `T'` is a refinement of `T`. Two trees have a common refinement. There is also an upper bound that is strictly larger than all given elements, since `gG_n < gλ_F G_{n+1}` for a forest `F` with one caret.

(3) *Chains.* `𝒯` acts simply transitively on `Hom(1, n)`. By (1) a chain that starts at `gG_n` has the form
`gG_n < gλ_{F_1}G < gλ_{F_2}G < ...` with the SAME `g`. So the stabilizer of the chain is the stabilizer of its smallest element,
`gG_ng^{-1}`, isomorphic to `G_n`. And for given `r` there are finitely many orbits of chains with at most `r` feet everywhere.

(4) *What is below `x = gG_n`.* The elements `<= x` with `l` feet are `gBλ_F^{-1}G_l`, with `B` in `G_n` and `F` a forest with `l` roots and `n` leaves; we write `(F, B)` for it. `F` trivial gives `x`.

- *Equality:* `(F, B) = (F', B')` if and only if `F = F'` and `B·im κ_F = B'·im κ_F`. Indeed equality means `λ_F B^{-1}B' = λ_{F'}(Cκ_{F'})` for some `C` in `G_l`. So there is a forest `H` with `FH = F'H` and `(B^{-1}B')κ_H = (Cκ_{F'})κ_H`. Cancel `H`; `κ_H` is injective.
- *Order:* `(F, B) <= (F', B')` if and only if `F = HF'` for some forest `H`, and `B·im κ_{F'} = B'·im κ_{F'}`. Indeed `gBλ_F^{-1}λ_H = gBλ_{F'}^{-1}` if `F = HF'`. Conversely let `gBλ_F^{-1}λ_H G = gB'λ_{F'}^{-1}G`, and let `C = λ_{F'}B'^{-1}Bλ_F^{-1}λ_H`, an element of some `G_{l'}`. Solve for `B^{-1}B'` and use (1): `λ_F B^{-1}B' = λ_H C^{-1}λ_{F'} = λ_{HF'}(C^{-1}κ_{F'})`. As in the first point there is a forest `H'` with `FH' = HF'H'` and `(B^{-1}B')κ_{H'} = (C^{-1}κ_{F'})κ_{H'}`. Cancel `H'`: `F = HF'` and `B^{-1}B' = C^{-1}κ_{F'}`.

For `F` that is not trivial let `J(F)` be the set of all `k` such that the leaves `k, k+1` of `F` form a caret. It is not empty and contains no two consecutive numbers. Let `F_J` be the forest with `n` leaves that has carets at the pairs `k, k+1`, `k` in `J`, and nothing else, and let `c(F, B) = (F_{J(F)}, B)`. Then `F = HF_{J(F)}` for some `H`. So `κ_F = κ_H κ_{F_{J(F)}}`, and `im κ_F` is contained in `im κ_{F_{J(F)}}`. Hence `c(F, B)` depends only on the coset `B·im κ_F`, and `y <= c(y) < x`. And `y <= y'` implies `c(y) <= c(y')`: by the rule for the order we may write `y = (F, B)`, `y' = (F', B)` with `F = HF'`; then `J(F')` is contained in `J(F)`, so `F_{J(F)} = H'F_{J(F')}`.
So `c` is an order preserving map of `𝒫_{<x}` to itself with `y <= c(y)` and `c(c(y)) = c(y)`. Hence the order complex of `𝒫_{<x}` has the homology of the order complex of the image of `c`. This image is the set of all pairs `(J, B·im κ_J)`, with `J` a non-empty subset of `{1, ..., n-1}` without two consecutive numbers, `κ_J = κ_{F_J}`, `B` in `G_n`. And `(J, B) <= (J', B')` means that `J'` is contained in `J` and `B·im κ_{J'} = B'·im κ_{J'}`.

Let `L_n` be the simplicial complex whose simplices are these pairs, and whose faces are given by the subsets of `J`. (A simplex is determined by its vertices, because `im κ_J` is the intersection of the `im κ_k`, `k` in `J`; this is shown at the start of Section 4.) The image of `c` is its poset of simplices with the order reversed. So `𝒫_{<x}` has the homology of `L_n`. The map `c` does not lower the number of feet. So the elements below `x` with at least `m` feet have the homology of the complex of those simplices of `L_n` with at most `n-m` vertices, that is of its `(n-m-1)`-skeleton.

## 4. A model for `L_n`

A *matching* `Γ` is a subset of `{1, ..., n-1}` without two consecutive numbers. So the simplices of `L_n` are the pairs `(A, Γ)`, `A` in `G_n` and `Γ` a non-empty matching, and `(A, Γ) = (B, Γ)` if `A·im κ_Γ = B·im κ_Γ`. (In Section 3 the same pair is written `(J, B·im κ_J)` with `J = Γ`.)

By Lemma 1, used repeatedly, *the image of `κ_Γ` is the intersection of the images of the `κ_k`, `k` in `Γ`* (here `κ_k: G_{n-1} -> G_n`). It is contained in each of them: `F_Γ = HF_{{k}}` for some forest `H`, where `F_{{k}}` has the one caret at `k`, so `κ_Γ = κ_H κ_k`. Conversely, if `X` in `G_n` satisfies the two conditions of Lemma 1 for all `k` in `Γ`, delete row and column `k` for one of them; the conditions for the other elements of `Γ` remain, since for `l != k` in `Γ` the vectors `e_l, e_{l+1}` lie in the kernel of `e_k*`.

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

For `Δ` in `{1, ..., n-1}` let `Y_n(Δ)` be the full subcomplex of `Y_n` on the vertices with type in `Δ`. The *link* of a vertex `v` of `Y_n` in `Y_n(Δ)` is the complex of all simplices of `Y_n(Δ)` all of whose vertices are joined to `v`, also if `v` is not in `Y_n(Δ)`.

**Lemma 5.** Let `v` be a vertex of `Y_n` of type `k`. The link of `v` in `Y_n(Δ)` is isomorphic to `Y_{n-1}(Δ')`, where `Δ'` arises from `Δ` by removing `k-1, k, k+1` and lowering all numbers above `k+1` by 1.

*Proof.* By Lemma 4 we may take `v = s_k`. A vertex `(l, u, f)` with `|l - k| >= 2` is joined to `s_k` if and only if `u` is in the kernel `U` of `e_k*` and `f(e_k) = f(e_{k+1})`. Identify `U` with `R^{n+1}` by its basis, the `e_i` with `i != k`, in their order. Then `(l, u, f)` goes to `(l, u, f|U)` if `l < k`, and to `(l-1, u, f|U)` if `l > k`. As `l` and `l+1` are different from `k`, this is a vertex of `Y_{n-1}`. Conversely a function on `U` has a unique extension with `f(e_k) = f(e_{k+1})`.
The conditions on `f` are respected: if `l >= k+2`, `f` vanishes on `e_{k+1}`, hence on `e_k`; if `l <= k-2`, there is no condition on `f(e_k)`. The relation "joined" is respected, since only values `f(u')` with `u'` in `U` occur, and since types on different sides of `k` differ by at least 4 before and at least 3 after. []


## 5. The homology of `L_n`

A complex is *`q`-acyclic* if its homology vanishes in all degrees `<= q`; `(-1)`-acyclic means not empty. Let `h(m)` be the integral part of `(m-1)/4`.

**Lemma 6.** If `|Δ| = m >= 1`, then `Y_n(Δ)` is `(h(m) - 1)`-acyclic.

*Proof.* Induction on `m`, for all `n` and all `Δ` in `{1, ..., n-1}` at the same time. For `m <= 4` the complex is not empty. Let `m >= 5`, `q = h(m) - 1 >= 0`, `j = min Δ`, `w = s_j`, `X = Y_n(Δ)`, `X_1 = Y_n(Δ - {j})`, `X_0 = Y_n(Δ - {j, j+1})`.

(a) `X_0` is `(q-1)`-acyclic by induction, since `h(m-2) >= h(m) - 1`. `X` arises from `X_0` by adding the vertices of the types `j` and `j+1`. No two of them are joined. Their links in `X_0` are complexes `Y_{n-1}(Δ')` with `|Δ'| >= m-3` (Lemma 5), so they are `(q-1)`-acyclic, since `h(m-3) >= h(m) - 1`. So `H_i(X, X_0)`, the sum of the `H_{i-1}` of these links, is 0 for `i <= q`. Hence `H_i(X) = 0` for `i < q`, and `H_q(X_0) -> H_q(X)` is onto.

(b) Let `z` be a `q`-cycle in `X_0`. Suppose that a vertex `v = (k, u, f)` of `z` is not joined to `w`. As `j` is the smallest element of `Δ`, we have `k >= j+2`. Let `t = e_j*(u)` and `v' = (k, u - t e_j, f)`. As `f` vanishes on `V_{k-1}`, which contains `e_j`, we have `f(u - t e_j) = 1`, so `v'` is a vertex of `X_0`. It is joined to `w`, because `e_j*(u - t e_j) = 0` and `f(e_j - e_{j+1}) = 0`. If `(l, u', f')` is a vertex of `X_1` that is joined to `v`, then `f(u') = 0`, and `f'(u - t e_j) = -t f'(e_j) = 0`, because `l > j`. So it is joined to `v'`: *the link of `v` in `X_1` is contained in the link of `v'` in `X_1`.*
Write `z = v*a + b`, where `v` does not occur in `a` and `b`. The part of `∂z` that contains `v` is `-v*∂a`, so `a` is a cycle of degree `q-1` in the link of `v` in `X_0`. The link of `v` in `X_1` is some `Y_{n-1}(Δ')` with `|Δ'| >= m-4 >= 1`. As `h(m-4) = h(m) - 1`, it is `(q-1)`-acyclic. So `a = ∂c` with a chain `c` in this link. (For `q = 0` the chain `a` is a multiple of the empty simplex, and it is enough that the link is not empty.) The vertex `v'` does not occur in `c`, since it has the same type as `v`. So `∂((v - v')*c) = (c - v*a) - (c - v'*a) = -(v - v')*a`, and `z` is homologous in `X` to the cycle `z' = v'*a + b` in `X_0`. The vertices of `z'` are among `v'` and the vertices of `z` other than `v`. So `z'` has fewer vertices that are not joined to `w`.

(c) After finitely many steps all vertices of `z` are joined to `w`. `X` is a flag complex, so `w*z` is a chain in `X`, and `∂(w*z) = z`. So `H_q(X) = 0`. []

For `Δ = {1, ..., n-1}`: `L_n` is `(h(n-1) - 1)`-acyclic.

## 6. Type `FP_∞`

Fix `m >= 1`. Let `𝒫'` be the set of the elements of `𝒫` with at least `m` feet, and `X_r` the order complex of those with at least `m` and at most `r` feet. Let `r_0 = 4m+1`.

*The union of the `X_r` is acyclic.* It is not empty. A cycle has finite support, and by (2) there is an element strictly above all elements that occur in it; it has at least `m` feet. So the cycle is the boundary of a cone.

*`X_{r_0}` is `(m-1)`-acyclic.* For `r > r_0` the complex `X_r` arises from `X_{r-1}` by adding the elements with `r` feet. No two of them are comparable, and the link of such an `x` is the order complex of the elements below `x` with at least `m` feet. By (4) it has the homology of the `s`-skeleton of `L_r`, `s = r-m-1`. Now `L_r` is `(m-1)`-acyclic, since `h(r-1) >= m`; and `s >= m`, so its `s`-skeleton has the same homology in the degrees `<= m-1`. So the links are `(m-1)`-acyclic, and `H_i(X_r, X_{r-1}) = 0` for `i <= m`. Hence `H_i(X_{r-1}) -> H_i(X_r)` is injective for `i <= m-1`. A cycle of degree `<= m-1` in `X_{r_0}` is a boundary in some `X_r`, so it is one in `X_{r_0}`.

*End.* Let `C_i` be the free abelian group on the chains `x_0 < ... < x_i` in `X_{r_0}`. The sequence `C_m -> ... -> C_0 -> Z -> 0` is exact at `C_{m-1}, ..., C_0, Z`. `𝒯` keeps the number of feet, so an element that fixes a chain fixes all its members. By (3) each `C_i` is a finite direct sum of modules `Z[𝒯/H]`, `H` isomorphic to `G_n`, `m <= n <= r_0`. These are of type `FP_m` by (AB) and (A1). By (A2) `𝒯` is of type `FP_m`. This holds for all `m`. []

## 7. The centre

Let `z_n(r) = 1 + r E_{0,n+1}`, `r` in `R`. It is central in `G_n`, since the first and the last diagonal entry of every element of `G_n` are 1. Every `κ_k` with inner `k` maps `z_n(r)` to `z_{n+1}(r)`: we have `π(i) = 0` only for `i = 0`, `π(j) = n+1` only for `j = n+2`, and the exceptional row `k` is not the row 0. So `ζ(r) = [T, z_n(r), T]` does not depend on the tree `T`, since two trees have a common refinement, and

`ζ(r)[T, A, U] = [T, z_n(r)A, U] = [T, A z_n(r), U] = [T, A, U]ζ(r)`.

So `ζ` is a homomorphism from `Z[1/p]` into the centre of `𝒯`; it is injective, since the `κ_F` are. The centre is abelian; if it were finitely generated, all its subgroups would be. But `Z[1/p]` is not finitely generated. So the centre of `𝒯` is not finitely generated. QED
