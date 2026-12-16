---
rg: 2
id: branching-pair-hypotheses-are-sharp-proof
kind: route
title: "Three wreath products, one ascending HNN extension, and a proper cocycle on Thompson's V"
target: branching-pair-hypotheses-are-sharp
requires:
  - residually-finite-kazhdan-group-containing-its-square
  - branching-kazhdan-pairs-are-not-mf
  - nonabelian-branching-pairs-are-far-from-linear
---

`B^g = g B g^(-1)`. A group is LEF if every finite subset `E` has a map to a finite group that is injective on `E` and multiplicative for products of two elements of `E` that lie in `E`. Residually finite groups are LEF. A countable LEF
group is sofic, so hyperlinear. It is MF, that is, it embeds in the unitary group of `prod_k M_(d_k)/⊕_k M_(d_k)` for some `d_k`: composing with the left regular representations of the finite groups gives unitaries `u_k(g)` with `u_k(g)u_k(h) = u_k(gh)`
for large `k`, and `‖u_k(g) − 1‖ ≥ √2` for `g ≠ 1` and large `k`, since all cycles of a left translation of order `m > 1` have length `m`, so every `m`-th root of unity is an eigenvalue, and one of them is at distance at least `√3` from 1.

**1 and 2.** `σ` exchanges the two factors, and `σ = σ^(-1)`. With `c Γ_i c^(-1) = Γ_(i+1)`: `D^c = Γ_2`, `D^(c^-1) = Γ_3`, both in `A`. `Γ^m` is Kazhdan. A group with a residually
finite subgroup of finite index is residually finite.

**3.** `F` acts on `K^(F) = ⊕_F K` by left translation of the index. `A` and `D` have disjoint supports `U` and `W`, so they commute. The elements `a^(±1)`, `b^(±1)`, `(a^(-1)b)^(±1)` map `W` into `U`, since a reduced word in `a, b` followed by a word that begins with
`y^(±1)` is reduced. So `a, b, a^(-1)b in X`. In the same way `y^(±1)U ⊆ W`, so `y in Y`. So `(A,D)` is a branching pair with `x_1 = a`, `x_2 = b`. `K ≀ F` is LEF: for a finite set `E` let `T ⊆ F` be a finite set that contains the supports and the
`F`-coordinates of elements of `E` and all products of two of these, and let `q : F → Q` be a homomorphism to a finite group that is injective on `T`. Map
`(f, u)` with the support of `f` in `T` to `(q_*f, q(u))`, where `q_*f` is `f` transported by `q`, in the finite group `K ≀ Q`. This is injective on `E` and multiplicative for products inside `E`.

**4.** Conjugation by a signed block permutation matrix, which lies in `EL_(3d)(R)`, permutes the `B_i`. Let `x_1` exchange the blocks 1 and 2, and `x_2` the blocks 1 and 3, and fix the others. Then `D^(x_1^(±1)) = B_2`, `D^(x_2^(±1)) = B_3`,
`D^(x_1^(-1)x_2) = B_3` and `D^(x_2^(-1)x_1) = B_2`. So `x_1, x_2, x_1^(-1)x_2 in X`. `A` and `D` commute and are Kazhdan and not abelian, and `A^t ≤ tΓt^(-1) = B_1 = D`. So `H` is not MF by the second required claim. The kernel `N` of `H → Z`, `t ↦ 1`, `Γ ↦ 0`, is the increasing union of the groups `t^(-n) Γ t^n ≅ Γ`. So `N` is locally residually
finite, hence sofic, and `H = N ⋊ Z` is sofic, as an extension of a sofic group by an amenable group (Elek--Szabó, *On sofic groups*,
J. Group Theory 9 (2006), arXiv:math/0305352, Theorem 1(3)). `A^(t^(-1)) ≤ D` fails: it would give `A ≤ D^t ≤ tΓt^(-1) = B_1 = D`, and `A` would commute with itself.

**5.** A group with property (T) and the Haagerup property is finite, and the Haagerup property passes to subgroups. Let `(A,D)` be a branching pair with `A`, `D`
finite. `A^y ≤ D` and `D^(x_1) ≤ A` give `|A| = |D|`, so all inclusions of conjugates are equalities: `D^(x_1) = A = D^(x_2)` and
`D^(x_1^-1 x_2) = A`. So `A = (D^(x_2))^(x_1^-1) = A^(x_1^-1) = D`. As `A` and `D` commute, `A` is abelian.

*The pair in `V`.* `V` is not abelian, and the groups `A`, `D` below are isomorphic to it. Let `C = {0,1}^N`, let `U` and `W` be the sets of points that start with 0 and with 1, `A` and `D` the groups of elements of `V` that fix the points outside `U`, and outside `W`. Let
`x_1` and `x_2` exchange the cone `W` with `00C` and with `01C` by changing prefixes, and `y` exchange `U` and `W`; each fixes the other points. Conjugation moves
supports. `x_i^(±1)W ⊆ U`; `x_1^(-1)x_2 W = 01C` and `x_2^(-1)x_1 W = 00C`; `y^(±1)U = W`. So `(A,D)` is a branching pair.

*`V` has the Haagerup property* (Farley, Int. Math. Res. Not. 2003, no. 45, 2409--2414, with a corrigendum, Int. Math. Res. Not. 2023, no. 3, 2698--2700; Hughes, Groups Geom. Dyn. 3 (2009), 299--315). A direct proof: for a cone `B` let
`p_B : C → B` be the prefix map. Let `Z = {p_B}` and `E = {g p_B : g in V, B a cone}`, with `V` acting on `E` by composition. A cone `B` has `g p_B not in Z` exactly when `g` is not a change of prefix on `B`. For given `g` these cones form a finite rooted subtree of the binary tree, closed under passing to larger cones; let `m(g)` be
its number of nodes. So `|gZ \ Z| = m(g) < ∞` for all `g`, and `|Z \ gZ| = |g^(-1)Z \ Z| < ∞`. So `b(g) = 1_(gZ) − 1_Z` is a cocycle with values in `ℓ^2(E)`, and `‖b(g)‖^2 ≥ m(g)`. It is proper: if `m(g) = m`, then `g` is given by a
bijection by prefix changes between two partitions of `C` into `m+1` cones, and there are finitely many of these. ∎
