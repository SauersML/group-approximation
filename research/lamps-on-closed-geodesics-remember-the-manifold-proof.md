---
rg: 2
id: lamps-on-closed-geodesics-remember-the-manifold-proof
kind: route
title: "Two states of the lamps differ only on one geodesic exactly if their copies of H meet along a line. So a quasi-isometry matches the lines, and for each line it matches the finitely many states of its lamps; the lines are then matched by an isometry, by Schwartz's theorem"
target: lamps-on-closed-geodesics-remember-the-manifold
requires:
  - lamps-on-several-quotients-embedding-theorem
artifacts: []
---
Notation is that of `lamps-on-several-quotients-embedding-theorem`, with `k = 1`; (0.1) and (0.2) are from its proof. "Close" and "bounded" mean: with constants that do not depend on the points, cosets and states in question.

## 1. Blocks

Let `C = Comm_H(N)` be the commensurator of `N`, and `e = [C:N]`. The cosets `hN` and `h'N` have finite Hausdorff distance if and only if `h^(-1)h' in C`. We call the lamps `hxN`, `x in C`, a *block*. So the blocks correspond to the cosets in `H/C`, each block has `e` lamps, and two lamps `λ, μ` are in the same block if and only if `[λ]` and `[μ]` have finite Hausdorff distance. As there are finitely many cosets `xN` in `C`, there is one bound for all these Hausdorff distances. For a block `b` let `F_b` be the group of all states that are supported on `b`; it has `|F|^e` elements. The same words are used for `H'`, `N'`.

The third condition says: *if `[λ]` lies in a bounded neighbourhood of `[μ]`, then `λ` and `μ` are in the same block.*

## 2. From a quasi-isometry to pairs

Let `f: Γ -> Γ'` be a quasi-isometry. The restrictions of `f` to the leaves `cH` are coarse embeddings of `H` with common control functions. By the embedding theorem and the first condition each `f(cH)` is in a bounded neighbourhood of a leaf of `Γ'`, and the same holds for a quasi-inverse. As `N` and `N'` have infinite index, it follows as at the end of section 4 of the proof of the embedding theorem that there is a bijection `α` from the states for `Γ` to the states for `Γ'` such that `f(cH)` has bounded Hausdorff distance from `α(c)H'`. So there are quasi-isometries `β_c: H -> H'`, with common constants, such that `f(c,h)` is close to `(α(c),β_c(h))`. For the quasi-inverse we get `α^(-1)` and quasi-inverses of the `β_c`.

**(2.1)** *Let `c != c'` be states that differ only on a block `b`, and let `λ in b`. Then for every lamp `μ` in the support of `α(c)^(-1)α(c')` the set `β_c([λ])` lies in a bounded neighbourhood of `[μ]`.* Let `h in [λ]`. All `[ν]`, `ν in b`, are close to `h`. By (0.1) `(c,h)` is close to `(c',h)`. So `(α(c),β_c(h))` is close to the leaf `α(c')H'`, and by (0.2) `β_c(h)` is close to `[μ]`.

**(2.2)** *In (2.1) the sets `β_c([λ])` and `[μ]` have bounded Hausdorff distance.* Let `a'` be a state that is nontrivial only at `μ`. Apply (2.1) to the quasi-inverse and to the states `α(c)` and `α(c)a'`: there is a lamp `λ'` of `Γ` such that `β_c^(-1)([μ])` is in a bounded neighbourhood of `[λ']`, where `β_c^(-1)` is a quasi-inverse of `β_c`. By (2.1) `[λ]` is close to a subset of `β_c^(-1)([μ])`. So `[λ]` is in a bounded neighbourhood of `[λ']`. By the third condition `λ` and `λ'` are in one block, and `[λ']` is in a bounded neighbourhood of `[λ]`. So `β_c^(-1)([μ])` is in a bounded neighbourhood of `[λ]`, and `[μ]` is in a bounded neighbourhood of `β_c([λ])`.

*Pairs.* Let `c = 1`. For every lamp `λ` choose a `c' != 1` supported on `λ`, and a `μ` as in (2.1); there is one, as `α` is a bijection. So `β_1([λ])` has bounded Hausdorff distance from `[μ]`. The same holds for the quasi-inverse. So `β_1` is a quasi-isometry of pairs `(H,N) -> (H',N')`.

*Numbers.* Fix a state `c` and a block `b`, and let `λ in b`. By (2.2) all lamps `μ` that occur for some `c' in cF_b` have finite Hausdorff distance from the same set `β_c([λ])`. So they are all in one block `b'` of `Γ'`, which depends only on `c` and `b`. This means `α(cF_b) ⊂ α(c)F'_(b')`. The same argument for the quasi-inverse, with `α(c)` and `b'`, gives a block `b''` of `Γ` with `α^(-1)(α(c)F'_(b')) ⊂ cF_(b'')`. As `F_b` is not trivial, `b'' = b`. So `α` maps `cF_b` bijectively to `α(c)F'_(b')`, and `|F|^e = |F'|^(e')`.

## 3. From pairs to a quasi-isometry

Let `β: (H,N) -> (H',N')` be a quasi-isometry of pairs and `|F|^e = |F'|^(e')`. If `[λ]` and `[λ_1]` have finite Hausdorff distance, then so have their images, and conversely. So `β` gives a bijection `b -> b'` from the blocks of `Γ` to the blocks of `Γ'`, such that `β([λ])` has bounded Hausdorff distance from `[μ]` for all `λ in b` and `μ in b'`. For each block `b` choose a bijection `θ_b: F_b -> F'_(b')` with `θ_b(1) = 1`. A state `c` is a family of elements `c_b in F_b`, almost all of them trivial. Let `α(c)` be the family of the `θ_b(c_b)`. This is a bijection. Let

    f(c,h) = (α(c),β(h)).

We show that neighbours are mapped to points at bounded distance. For `(c,h)` and `(c,hs)` this is clear. Let `(c,h)` and `(ca,h)` be neighbours, where `a` is supported on a lamp `λ` with `h in [λ]`. Then `α(c)` and `α(ca)` differ only on the block `b'` that belongs to the block of `λ`. The point `β(h)` is close to all `[μ]` with `μ in b'`. By (0.1) the images are close. The same holds for the map `(c',h') -> (α^(-1)(c'),β^(-1)(h'))`, where `β^(-1)` is a quasi-inverse of `β`. The two maps are quasi-inverse to each other. So `f` is a quasi-isometry. This proves part 2.

In this section only the second condition was used.

## 4. Closed geodesics

Let `H = π_1(M)`, `n = dim M >= 3`, and `g` as in part 1; we also allow `g` to be a power `g_0^e` of a generator `g_0` of a maximal cyclic subgroup. `H` acts on hyperbolic space `H^n`. Let `L` be the set of all lifts of `γ` to `H^n`. It is the orbit of the axis of `g` under `H`, and the stabilizer of the axis is `<g_0>`: it is torsion-free and has a subgroup `Z` of finite index, so it is infinite cyclic. The same for `H'`, with `L'`.

*The conditions of part 2.* A closed hyperbolic manifold can be triangulated and is aspherical, and `asdim Z = 1`. So part 2 of the embedding theorem gives the first condition, as `1 <= n - 2` and `1 <= n' - 2`. The coset `h<g>` has bounded Hausdorff distance from the line `h(axis of g)`, for an orbit map `H -> H^n`. If one of these lines lies in a bounded neighbourhood of another one, they have the same end points and are equal. This gives the third condition, and it shows that the commensurator of `<g>` is the stabilizer `<g_0>` of the axis. So the second condition holds with index `e`.

So the two groups are quasi-isometric if and only if `|F|^e = |F'|^(e')` and there is a quasi-isometry of pairs `(H,<g>) -> (H',<g'>)`. It remains to show:

**(4.1)** *There is such a quasi-isometry of pairs if and only if `n = n'` and there is an isometry `I` of `H^n` with `I(L) = L'`.*

If `I` is given, compose it with orbit maps `H -> H^n` and `H^n -> H'`. Conversely a quasi-isometry of pairs gives a quasi-isometry `H^n -> H^(n')`, so `n = n'`, and it matches the lines in `L` with the lines in `L'` up to bounded Hausdorff distance. Different lines of `L` have infinite Hausdorff distance, so this is a bijection `L -> L'`. It is uniformly proper: the distance of two lines and the distance of their images bound each other, because the bijection comes from a quasi-isometry. By the theorem of Schwartz (in the form of Theorem 1.4 of Biswas and Mj, for two patterns, where cyclic groups are the Poincaré duality groups of dimension 1) this bijection is induced by an isometry.

**(4.2)** *There is an isometry `I` with `I(L) = L'` if and only if there is a common finite cover as in part 1.* Suppose there is one. The universal covers of `M`, `M''` and `M'` are identified by the coverings, and then the union of the lines in `L` and the union of the lines in `L'` are both the preimage of the same subset of `M''`. A line that is contained in a locally finite union of lines is one of them, because it meets every other line in at most one point. So `L = L'`. Conversely let `I(L) = L'`. Let `S` be the group of all isometries `s` with `s(L') = L'`.

*`S` is discrete.* `L'` is locally finite: a ball meets only finitely many of its lines. The end points of the lines are dense in the sphere at infinity. So there are finitely many lines `l_1, ..., l_r` in `L'` such that only the identity fixes the end points of all of them. If `s in S` is close enough to the identity, then `s(l_j)` meets a given ball around a point of `l_j` in a segment that is close to `l_j`. There are only finitely many lines of `L'` that meet this ball, so `s(l_j) = l_j`, with the same direction, for all `j`. So `s = 1`.

`S` contains the uniform lattices `H'` and `IHI^(-1)`. A uniform lattice has finite index in every discrete group that contains it. So `H'' = H' ∩ IHI^(-1)` has finite index in both. Let `M'' = H^n/H''`. It covers `M'`, and by `I` it covers `M`. The preimage of `γ'` in `M''` is `L'/H''`, and the preimage of `γ` is `I(L)/H''`. They are equal. ∎

## 5. The remarks after the theorem

*Lamps on all elements.* `π_1(M)` is one-ended, finitely presented and not amenable, and for closed hyperbolic manifolds `M`, `M'` of the same dimension `π_1(M)` and `π_1(M')` are quasi-isometric. So the statement is the theorem of Genevois and Tessera for groups that are not amenable.

*Infinitely many classes.* There is a constant `v > 0`, depending on `n`, such that every closed hyperbolic orbifold of dimension `n` has volume at least `v` (D. Kazhdan and G. Margulis). Let `J = vol(M)/v`. Let `γ_1` and `γ_2` be primitive closed geodesics of `M` with sets of lifts `L_1` and `L_2`, and suppose that `I(L_1) = L_2`. Let `S` be the group of all isometries that keep `L_2`. It contains `H` and `IHI^(-1)`, both with index at most `J`. Let `l in L_2`, and let `t` be the smallest translation length along `l` of an element of `S`. The length of `γ_2` is the smallest translation length along `l` of an element of `H`; so it is at least `t` and at most `Jt`, because one of the first `J` powers of an element of `S` lies in `H`. The length of `γ_1` is the same for the group `IHI^(-1)`. So the quotient of the lengths is at most `J`. A closed hyperbolic manifold has primitive closed geodesics of arbitrarily large length. ∎
