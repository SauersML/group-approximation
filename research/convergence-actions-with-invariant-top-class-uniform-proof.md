---
rg: 2
id: convergence-actions-with-invariant-top-class-uniform-proof
kind: route
title: Compute the compactly supported cohomology of the triple space from the boundary, feed it to the group, and use an invariant class to exclude cut points
target: convergence-actions-with-invariant-top-class-uniform
requires: []
---

Notation is that of the claim. Write `Y = Theta(B)`, a locally compact metrizable space, and `m = n-1 >= 2`. The action on `Y` is
proper and `Gamma` is torsion-free, so it is free and `Y -> Y/Gamma` is a regular covering. Cohomology is sheaf
cohomology, which is Cech cohomology on compact spaces.

**Results used.**
- *Bowditch*, A topological characterisation of hyperbolic groups, J. Amer. Math. Soc. 11 (1998), Theorem 0.1: if `B` is perfect
  and metrizable and `Gamma` is properly discontinuous and cocompact on `Theta(B)`, then `Gamma` is hyperbolic and `B` is
  equivariantly homeomorphic to its boundary. The converse is classical.
- *Bestvina--Mess*, The boundary of negatively curved groups, J. Amer. Math. Soc. 4 (1991), Corollary 1.3, with
  coefficients in the field `k`: for a hyperbolic group `H^i(Gamma; k Gamma)` is the reduced group `H^(i-1)(boundary; k)`.
- *Convergence dynamics* (Gehring--Martin, Tukia): a minimal convergence action of an infinite group on `B`, `|B| >= 3`, has
  perfect `B` and contains a loxodromic element `g`, with distinct fixed points `a`, `b` such that `g^j -> a` uniformly on
  compact subsets of `B - {b}`. The point `h b` is the repelling point of `h g h^-1`, so repelling points are dense.

## Step 0. The case of the sphere, where the idea is visible

Let `B = S^(n-1)`. Then `Y` is a connected manifold of dimension `3n-3`. Projection to the first point is a fibre bundle over
`S^(n-1)` with fibre the space of pairs of distinct points of `R^(n-1)`. So `Y` is homotopy equivalent to the unit
tangent bundle of `S^(n-1)`, a closed orientable manifold of dimension `2n-3`. Hence for every abelian group `A` one has
`H^q(Y; A) = 0` for `q > 2n-3` and `H^(2n-3)(Y; A) = A`, where `Gamma` acts on `H^(2n-3)(Y; Z) = Z` by a sign `chi`.

Let `d = cd(Gamma)` be finite and choose a `Gamma`-module `A` with `H^d(Gamma; A)` nonzero. In the spectral sequence
`H^p(Gamma; H^q(Y; A_chi)) => H^(p+q)(Y/Gamma; A_chi)` the term with `p = d`, `q = 2n-3` is `H^d(Gamma; A)`. It lies in the
corner, so it survives and `H^(d+2n-3)(Y/Gamma; A_chi)` is nonzero. The quotient is a connected manifold of dimension
`3n-3`. So `d <= n`. If `d = n`, the top cohomology of `Y/Gamma` with some local coefficients is nonzero, so `Y/Gamma` is
compact, because a connected noncompact manifold has no cohomology in its top degree.

Conversely, if the action is uniform, then `Gamma` is hyperbolic with boundary `S^(n-1)` by Bowditch, and
`cd(Gamma) = n` by Bestvina--Mess. This proves part 4.

## Step 1. The triple space sees only the cohomology of `B`

**Lemma 1.** Let `B` be connected with `H^i(B; k) = 0` for `i` not in `{0, m}`, and `V = H^m(B; k)`. Then `H_c^q(Y; k) = 0` for `q < n`,
and `H_c^n(Y; k) = V` as `k Gamma`-modules.

*Proof.* Let `Delta` in `B^3` be the set of triples with a repetition. Then `H_c^q(Y) = H^q(B^3, Delta)`. By the Kunneth formula
`H^*(B^3)` lives in degrees `0, m, 2m, 3m`, and `H^m(B^3) = V + V + V`. Since `m >= 2`, `H^(m+1)(B^3) = 0`.

`Delta` is the union of three copies `D_12, D_13, D_23` of `B^2`, where the indices name the equal coordinates. Any two of them meet
in the thin diagonal `D = B`. So `H^*(Delta, D)` is the sum of three copies of `H^*(B^2, D)`. The restriction
`H^m(B^2) = V + V -> H^m(D) = V` is addition, which is onto, and `H^(m+1)(B^2) = 0`. So `H^i(B^2, D) = 0` for `i < m` and for `i = m+1`.
Therefore `H^i(Delta) = 0` for `0 < i < m`, and `H^m(Delta)` is the space of triples `(b_12, b_13, b_23)` with
`b_ij = (s_ij, t_ij)` in `V + V` and all three sums `s_ij + t_ij` equal. Here `s_ij` belongs to the repeated coordinate and `t_ij` to the
single one. Call the common sum `c`.

The restriction `H^m(B^3) -> H^m(Delta)` sends `(a_1, a_2, a_3)` to `b_12 = (a_1+a_2, a_3)`, `b_13 = (a_1+a_3, a_2)`,
`b_23 = (a_2+a_3, a_1)`. It is injective. Its image is the kernel of the map
`(b_12, b_13, b_23) -> c - t_12 - t_13 - t_23` onto `V`: given an element of the kernel, put `a_3 = t_12`, `a_2 = t_13`, `a_1 = t_23`. So the
cokernel is `V`, compatibly with homeomorphisms of `B`. The exact sequence of the pair `(B^3, Delta)` gives the lemma. QED

## Step 2. The spectral sequence

**Lemma 2.** Let `hd_k(Gamma) = h` be finite and let `A` be a `k Gamma`-module. There is a convergent spectral sequence
`E^2_(p,q) = H_p(Gamma; H_c^q(Y; k) tensor A) => H_c^(q-p)(Y/Gamma; A)`, whose differential `d_r` maps `E_(p,q)` to `E_(p-r, q-r+1)`, and
`E^2_(p,q) = 0` unless `0 <= p <= h` and `q >= 0`.

*Proof.* Let `S^*` be a resolution of the constant sheaf `k` on `Y/Gamma` by c-soft sheaves of `k`-spaces, and let `P_*` be a
resolution of the right module `k` by flat right `k Gamma`-modules, of length `h`. A module defines a locally constant sheaf on
`Y/Gamma`, denoted by the same letter. The tensor product of a locally constant sheaf with a c-soft sheaf is c-soft, because
this is a local property and direct sums of c-soft sheaves are c-soft. For a right module `P` there is a natural isomorphism
`P tensor_(k Gamma) Gamma_c(Y; pi^* S^q tensor A) = Gamma_c(Y/Gamma; P tensor S^q tensor A)`. For `P = k Gamma` it is the projection
formula for the covering `pi`. The general case follows, since both sides are right exact in `P` and commute with direct sums.

Consider the double complex `Gamma_c(Y/Gamma; P_p tensor S^q tensor A)`. For fixed `q` it is exact in `p` except at `p = 0`, where it
gives `Gamma_c(Y/Gamma; S^q tensor A)`, since `Gamma_c` is exact on c-soft sheaves. So its total cohomology is
`H_c^*(Y/Gamma; A)`. For fixed `p`, flatness of `P_p` gives the cohomology `P_p tensor_(k Gamma) (H_c^q(Y; k) tensor A)`, whose
homology in the direction of `p` is the stated `E^2`. The filtration by `p` is finite, so the sequence converges. QED

**Proof of part 1.** Let `h <= n`. By Lemma 1 the terms of total degree 0 are `E^2_(p,p)` with `p <= h <= n`, and they vanish for
`p < n`. The differentials leaving `E_(n,n)` end in rows `q < n`, which vanish. Those entering it start at `p > n`. So
`H_c^0(Y/Gamma; A) = H_n(Gamma; V tensor A)`.

**The bound in part 2.** Let `k v` be an invariant line in `V` and suppose `h > n`. Every differential that leaves `E_(h,n)` ends in a
row `q < n`, and those that enter it start at `p > h`. So `H_h(Gamma; V tensor A) = H_c^(n-h)(Y/Gamma; A) = 0` for all `A`. In the top
degree `h` the functor `H_h(Gamma; -)` is left exact, so `H_h(Gamma; k v tensor A) = 0` for all `A`. Every module has the form
`k v tensor A`, so `H_h(Gamma; -) = 0`, a contradiction. Hence `h <= n`.

## Step 3. An invariant line is a fundamental class

**Lemma 3.** Let the action be minimal and let `v` in `V` be nonzero with `Gamma v` inside `k v`. Then `v` restricts to 0 on every
proper closed subset of `B`. Consequently `B - F` is connected for every set `F` of at most two points.

*Proof.* Let `A` be a proper closed subset. Choose a loxodromic `g` whose repelling point `b` is not in `A`, with attracting
point `a`. Cech cohomology is continuous and `H^m({a}) = 0`, so `v` restricts to 0 on some closed neighbourhood `N` of `a`. For large `j`
one has `g^j A` inside `N`. So `(g^j)^* v` restricts to 0 on `A`. It is a nonzero multiple of `v`.

Suppose `B - F` is the union of disjoint nonempty open sets `U` and `U'`. Then `P = U + F` and `Q = U' + F` are proper closed subsets
with union `B` and intersection `F`. In the Mayer--Vietoris sequence `H^(m-1)(F) -> H^m(B) -> H^m(P) + H^m(Q)` the first term
vanishes, since `m-1 >= 1` and `F` is finite. So `v`, which restricts to 0 on `P` and `Q`, is 0. QED

## Step 4. Conclusion

Suppose that `V` contains an invariant line `k v` and that `hd_k(Gamma) = n`. Choose a module `A'` with `H_n(Gamma; A')` nonzero, and `A` with
`k v tensor A = A'`. In the top degree `n` homology is left exact, so `H_n(Gamma; A')` embeds in `H_n(Gamma; V tensor A)`, which is
therefore nonzero. By part 1 the local system `A` on `Y/Gamma` has a nonzero section with compact support. The support of a section of a
locally constant sheaf is open and closed. So `Y/Gamma` has a nonempty compact open subset `K`. Let `W` in `Y` be its preimage, a
nonempty, open and closed, `Gamma`-invariant set.

Then `W = Y`. Indeed fix two distinct points `y, z`. By Lemma 3 the set `B - {y,z}` is connected, so `W` contains all triples
`(x,y,z)` or none. The same holds for the other two coordinates. As `B` is infinite, any two elements of `Y` are joined by a chain in `Y`
that changes one coordinate at a time. So `W = Y`, the quotient `Y/Gamma = K` is compact, and the action is uniform.

*Part 2.* We have shown `hd_k(Gamma) <= n`, and that equality implies uniformity. Then Bowditch's theorem says that `Gamma` is
hyperbolic with boundary `B`. Conversely let the action be uniform. Then `Gamma` is a torsion-free hyperbolic group with boundary `B`. By
Bestvina--Mess `H^i(Gamma; k Gamma) = 0` for `i` different from `n`, and `H^n(Gamma; k Gamma) = V` is nonzero. Such a group has a finite
classifying space, so `hd_k(Gamma) = cd_k(Gamma)` is the largest degree in which `H^i(Gamma; k Gamma)` is nonzero, which is `n`.

Let `k` be finite and `V` nonzero of finite dimension. A subgroup `Gamma'` of finite index fixes `V` pointwise. It is torsion-free, and its
action is minimal, because the limit set of a subgroup of finite index is the same. Also `hd_k(Gamma') = hd_k(Gamma)`: with
`h = hd_k(Gamma)`, a module `M` embeds in the module induced from its restriction to `Gamma'`, so left exactness and Shapiro's lemma embed
`H_h(Gamma; M)` in `H_h(Gamma'; M)`. So the statement for `Gamma'` gives the one for `Gamma`.

*Part 3.* A Poincare duality group of dimension `n` over `k` has `hd_k = n`. So part 2 gives (a) => (b) => (c). If (c) holds, then
`V = H^n(Gamma; k Gamma)` is one-dimensional, so (a) holds. Finally let `dim V = 1` and let the action be uniform. By the computation in part
2, `Gamma` has a finite classifying space and `H^i(Gamma; k Gamma)` is zero for `i` different from `n` and one-dimensional for `i = n`. This is the
definition of a Poincare duality group of dimension `n` over `k`. QED
