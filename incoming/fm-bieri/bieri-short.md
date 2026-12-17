# A shorter proof for Bieri's question, made for formalizing (op-manifolds, 16 December, 11:03)

**Out of date (added on 16 December 2026).** This is an early draft by op-manifolds, kept only as a record. The finished version is on [the page](../../research/fp-infinity-group-with-infinitely-generated-centre.md) and its [proof page](../../research/fp-infinity-group-with-infinitely-generated-centre-pf.md); please read and cite those.

NOT READ BY ANYBODY YET. It proves type FP_∞ only (this is what Bieri asks), not F_∞.
Same group as on main. Lemmas 1, 3, 4, 5 are those of the route on main
(`research/type-f-infinity-group-with-centre-z-one-over-p-pf.md`) and are not repeated.

**The only quoted theorem:** (AB) `G_n` is of type `FP_n` for all `n >= 1` (Abels and Brown 1987).
Not needed any more: Brown's criterion, the Stein-Farley complex, cloning systems, "properly graded",
fundamental groups, the flow argument of Hatcher and Putman, the lemma that needs a stronger hypothesis (see arXiv:2010.07225, Lemma 5.19).

## 0. Algebra
(A1) If `H < G` has type `FP_m`, then `Z[G/H]` is a `ZG`-module of type `FP_m`.
(A2) Let `C_m -> ... -> C_0 -> Z -> 0` be an exact sequence of `ZG`-modules (exact at `C_{m-1}, ..., C_0, Z`),
and let `C_i` be of type `FP_{m-i}`. Then `Z` is of type `FP_m`, so `G` is of type `FP_m`.

## 1. The groupoid
A *forest* `F` with `m` roots and `n` leaves: `m` finite binary trees in a row, `n` leaves in all. For `A` in `G_m` let
`Aκ_F` in `G_n` be the result of splitting the inner indices along `F`. `κ_F` is an injective homomorphism `G_m -> G_n`,
and `κ_{F F'} = κ_F κ_{F'}` (first `F`, then `F'` on the leaves of `F`).

Morphisms from `m` to `n` (`m, n >= 1`): classes `[E, A, E']`, `E` with `m` roots, `E'` with `n` roots, both with `N` leaves,
`A` in `G_N`; splitting the same leaf in `E`, `E'` and `A` changes nothing. `[E, A, E'][E', B, E''] = [E, AB, E'']`.
This is a groupoid, and any two objects are connected. `𝒯 = Hom(1, 1)`. `G_n` sits in `Hom(n, n)` as `[1, A, 1]`.
For a forest `F` with `m` roots and `n` leaves let `λ_F = [F, 1, 1]` in `Hom(m, n)`. The one rule we need:

(1) `B λ_F = λ_F (Bκ_F)` for `B` in `G_m`.

## 2. The poset
`𝒫` is the set of all cosets `gG_n`, `n >= 1`, `g` in `Hom(1, n)`. We say `gG_n` has `n` *feet*.
Order: `gG_m <= gλ_F G_n` for every forest `F` with `m` roots and `n` leaves. By (1) this does not depend on the choice of `g` in
`gG_m`, and it is transitive. Feet grow strictly along `<`. `𝒯` acts from the left.

(2) *Every finite subset has an upper bound.* Let `g = [T, A, E]`. Then `gλ_E = [T, A, 1]`, so `gG_n <= λ_T G_N`. And
`λ_T G_N <= λ_{T'} G_{N'}` if the tree `T'` is a refinement of `T`. Two trees have a common refinement.

(3) *Chains.* `𝒯` acts simply transitively on `Hom(1, n)`. By (1) a chain that starts at `gG_n` has the form
`gG_n < gλ_{F_1}G < gλ_{F_2}G < ...` with the SAME `g`. So the stabilizer of the chain is the stabilizer of its smallest element,
`gG_ng^{-1}`, isomorphic to `G_n`. And for given `r` there are finitely many orbits of chains with at most `r` feet everywhere.

(4) *What is below `x = gG_n`.* The elements below `x` with `m` feet are `gBλ_F^{-1}G_m`, `B` in `G_n`, `F` with `m` roots and `n` leaves.
Two such elements are equal exactly if `F` is the same and the cosets `B·im κ_F` are the same.
For `F` that is not trivial let `J(F)` be the set of all `k` such that the leaves `k, k+1` of `F` form a caret. It is not empty,
and it contains no two consecutive numbers. Let `c(F, B) = (F_J, B)`, where `F_J` is the forest with the carets at `J = J(F)` only.
Then `y <= c(y) < x`, and `y <= y'` implies `c(y) <= c(y')` (because then `J(F')` is contained in `J(F)`).
So the order complex of `𝒫_{<x}` has the homology of the subposet of the pairs `(J, B·im κ_J)`, `J` not empty.
This is the poset of simplices of `L_n` (with the order reversed). So it has the homology of `L_n`.
The same holds for the elements below `x` with at least `m` feet, and the simplices of `L_n` with at most `n-m` vertices.

## 3. The homology of `L_n`
`L_n = Y_n` by Lemma 4. Say that a complex is `q`-acyclic if its reduced homology (with integer coefficients) vanishes in all degrees `<= q`.
(`(-1)`-acyclic: not empty.) Let `h(m)` be the integral part of `(m-1)/4`.

**Lemma 6'.** If `m = |Δ| >= 1`, then `Y_n(Δ)` is `(h(m) - 1)`-acyclic.

*Proof.* Induction on `m`. For `m <= 4` it is not empty. Let `m >= 5`, `q = h(m) - 1 >= 0`, `j = min Δ`, `w = s_j`,
`X = Y_n(Δ)`, `X_1 = Y_n(Δ - {j})`, `X_0 = Y_n(Δ - {j, j+1})`.

(a) `X_0` is `(q-1)`-acyclic by induction. `X` arises from `X_0` by adding vertices of the types `j`, `j+1`. No two of them are joined.
Their links in `X_0` are complexes `Y_{n-1}(Δ')` with `|Δ'| >= m-3` (Lemma 5), so they are `(q-1)`-acyclic. So `H_i(X, X_0) = 0` for `i <= q`.
Hence the reduced homology of `X` vanishes in degrees `< q`, and `H_q(X_0) -> H_q(X)` is onto.

(b) Let `z` be a `q`-cycle in `X_0`. Suppose that a vertex `v = (k, u, f)` of `z` is not joined to `w`. Then `k >= j+2`.
Let `v' = (k, u - e_j*(u) e_j, f)`. As on main (point 5 there): `v'` is a vertex of `X_0`, it is joined to `w`, and `Lk(v)` is contained in `Lk(v')`, both in `X_1`.
Write `z = v*a + b`, where `v` does not occur in `a` and `b`. Then `a` is a `(q-1)`-cycle in the link of `v` in `X_0`.
The link of `v` in `X_1` is some `Y_{n-1}(Δ')` with `|Δ'| >= m-4`, so it is `(q-1)`-acyclic, and `a = ∂c` with `c` in this link.
Now `∂((v - v')*c) = (c - v*a) - (c - v'*a) = -(v - v')*a`. So `z` is homologous in `X` to `z' = v'*a + b`.
`z'` is a cycle in `X_0` and has one vertex less that is not joined to `w`.

(c) After finitely many steps all vertices of `z` are joined to `w`. `X` is a flag complex, so `w*z` is a chain in `X`, and `z = ∂(w*z)` (for `q = 0` as well, since `z` is a cycle for the
augmented complex). So `H_q(X) = 0`. []

## 4. End of the proof
Fix `m >= 1`. Let `𝒫'` be the elements of `𝒫` with at least `m` feet, and `X_r` the order complex of those with at least `m` and at most `r` feet.
By (2) every cycle in the union of the `X_r` lies in a cone, so the union is acyclic.
`X_r` arises from `X_{r-1}` by adding the elements with `r` feet. No two of them are comparable, and the link of `x` is the order complex of the elements below `x` with at least `m` feet.
By (4) it has the homology of the `(r-m-1)`-skeleton of `L_r`. For large `r`, say `r > r_0`, `L_r` is `(m-1)`-acyclic by Lemma 6' and `r-m-1 >= m`; so the link is `(m-1)`-acyclic.
So `H_i(X_r, X_{r-1}) = 0` for `i <= m` and `r > r_0`, and `X_{r_0}` is `(m-1)`-acyclic, as the union is.

The chain complex of `X_{r_0}` (chains `x_0 < ... < x_i`) is exact in degrees `<= m-1`, with `Z` at the end. By (3) each `C_i` is a finite direct sum of modules `Z[𝒯/G_n]`, `m <= n <= r_0`.
These are of type `FP_m` by (AB) and (A1). By (A2) `𝒯` is of type `FP_m`. This holds for all `m`. []

## 5. The centre, as short as possible
Every `κ_k` maps `z_n(r) = 1 + r E_{0,n+1}` to `z_{n+1}(r)`. So `ζ(r) = [T, z_n(r), T]` does not depend on `T`, and
`ζ(r)[T, A, U] = [T, z_n(r)A, U] = [T, A z_n(r), U] = [T, A, U]ζ(r)`. So the centre of `𝒯` contains `ζ(Z[1/p])`, a copy of `Z[1/p]`.
If the centre were finitely generated, all its subgroups would be, since it is abelian. But `Z[1/p]` is not finitely generated.
So for Bieri's question neither Lemma 3 nor the triviality of the centre of Thompson's group `F` is needed.
