---
rg: 2
id: lamps-on-several-quotients-embedding-theorem
kind: claim
title: "Embedding theorem for wreath products whose finite lamps hang on several coset spaces H/N_1, ..., H/N_k at once, for arbitrary subgroups N_i: a coarsely simply connected space that is not coarsely separated by pieces of the walls lies near a coset of H. Over a closed hyperbolic 3-manifold group, with finitely generated N_i of infinite index, every quasi-isometry keeps the cosets of H if and only if all N_i are virtually free"
artifacts: []
distinct_from:
  lamplighter-towers-are-rigid: "There the lamps stand on the elements of a group that is itself a lamplighter group. Here they stand on coset spaces of one group H, of several kinds at once, and the stabilizers N_i of the lamps may be infinite and need not be normal."
---

**In plain words.** A lamplighter walks in a group `H`. The lamps do not stand at single places. Each lamp hangs along a whole coset of a subgroup, like a lamp above a long street, and can be switched from every point of that street. There may be several kinds of streets. If you see only large distances, can you still see the map of the town, that is, the copies of `H` in which no lamp is switched? The theorem says: yes, if the town cannot be cut in two along a street, or along anything that looks like a piece of a street together with the lamps next to it. If a street does cut the town in two, the answer is no: there is a map that keeps all large distances and tears the town along this street.

## Setting

`H` is an infinite finitely generated group, `N_1, ..., N_k` are subgroups (`k >= 1`; not necessarily normal or finitely generated, and the same subgroup may occur more than once), and `A_1, ..., A_k` are nontrivial finite groups. Let `Λ` be the disjoint union of the coset spaces `H/N_1, ..., H/N_k`. An element `λ = hN_i` of `Λ` is a *lamp*; we write `A_λ = A_i`, and `[λ]` for the same coset `hN_i` as a subset of `H`. Let

    Γ = ( ⊕_(λ in Λ) A_λ ) ⋊ H.

The elements are pairs `(c,h)`: a state `c` of the lamps and a place `h`. From `(c,h)` one can switch the lamps `λ` with `h in [λ]`. The cosets `cH` are called *leaves*.

**Walls.** For `m >= 0` let `W_(i,m)` be the subgroup `(⊕ A_λ) ⋊ N_i` of `Γ`, where the sum is over the lamps `λ` with `d_H([λ], N_i) <= m`. It is an extension of a locally finite group by `N_i`.

**Coarse separation.** A family of subsets `S` of a connected graph `Z` *coarsely separates* `Z` if there is an `R` such that for every `D` there are a set `S` of the family and two points of `Z`, both at distance at least `D` from `S`, in different components of `Z` minus the `R`-neighbourhood of `S`.

**Condition (W).** *For all `i` and `m`, and all functions `σ_-, σ_+` with `σ_-(t) -> ∞`, the graph `Z` is not coarsely separated by the family of all subsets `S` that have a map `φ: S -> W_(i,m)` with `σ_-(d(x,y)) <= d(φ(x),φ(y)) <= σ_+(d(x,y))`.* Here `W_(i,m)` has any proper left invariant metric; the choice does not matter.

## Theorem

**1. Embedding theorem.** *Let `Z` be a coarsely simply connected graph, for example a Cayley graph of a finitely presented group, and let (W) hold for `Z`. Then for every coarse embedding `ρ: Z -> Γ` the image `ρ(Z)` lies in the `D`-neighbourhood of a leaf. Here `D` depends only on `Γ`, `Z` and the control functions of `ρ`.*

**2. When (W) holds.** *Let `Z` be the universal cover of a closed aspherical triangulated manifold of dimension `n >= 2`, or its fundamental group. If `asdim N_i <= n - 2` for all `i`, then (W) holds.*

So let `H` and `H'` be fundamental groups of closed aspherical triangulated manifolds of dimensions `n` and `n'`, and let all `N_i` and `N'_j` have asymptotic dimension at most `min(n,n') - 2` (so they have infinite index). *Then every quasi-isometry between `Γ` and `Γ'` maps leaves to leaves, up to a bounded Hausdorff distance.*

**3. When it fails.** *Suppose that some `N_i` coarsely separates `H`: for some `R`, two different components of `H` minus the `R`-neighbourhood of `N_i` contain points arbitrarily far from `N_i`. Then `Γ` has a quasi-isometry to itself that maps the leaf `H` to a set which is not near any leaf.*

This happens for example if `H/N_i` has more than one end with `N_i` normal, if `H` splits over `N_i`, as an amalgam `P *_(N_i) Q` with `N_i` different from `P` and `Q` or as an HNN extension, or if `H` and `N_i` are fundamental groups of closed aspherical manifolds of dimensions `n` and `n - 1`.

**4. Closed hyperbolic 3-manifolds.** *Let `H` be a uniform lattice in the isometry group of hyperbolic 3-space, and let `N_1, ..., N_k` be finitely generated subgroups of infinite index. Then every quasi-isometry `Γ -> Γ` maps every leaf near a leaf if and only if all `N_i` are virtually free.*

Proof: `lamps-on-several-quotients-embedding-theorem-proof`. Two applications: `lamps-on-closed-geodesics-remember-the-manifold` and `lamps-on-a-group-and-on-its-quotient`.

## What was known

- *One kind of lamps, trivial stabilizers.* A. Genevois and R. Tessera, [arXiv:2105.04878](https://arxiv.org/abs/2105.04878), Theorems 1.19 and 5.1: for `k = 1` and `N_1 = 1` the walls are finite, and (W) says that `Z` is uniformly one-ended. They also treat several orbits of lamps with finite stabilizers (Corollary 6.6). A version for spaces with the "thick bigon property" and for halo products is in [arXiv:2401.13520](https://arxiv.org/abs/2401.13520).
- *Infinite lamp groups, trivial stabilizers.* O. Bensaid, A. Genevois and R. Tessera, [arXiv:2401.18025](https://arxiv.org/abs/2401.18025), Theorem 6.1. The idea to ask that `Z` is not coarsely separated by a family of subspaces is theirs. They note that P. Papasoglu (*Quasi-isometry invariance of group splittings*, Ann. of Math. 161 (2005)) used separation by all coarsely embedded copies of a given space, with arbitrary control functions; this is close to (W). Infinite lamp groups are not treated here.
- *One kind of lamps, a normal subgroup.* V. Dumoncel, [arXiv:2409.20159](https://arxiv.org/abs/2409.20159), and thesis, [arXiv:2609.33756](https://arxiv.org/abs/2609.33756), Theorem 3.3.1: `k = 1` and `N_1` normal, finitely generated, of infinite index. Then only finitely many lamps are near a given one, and the walls are cosets of `N_1` up to finite groups.
- These proofs use the quasi-median geometry of graph products. The proof here uses only that a graph product acts on a tree for each of its vertices.
- *Dimension.* That a subspace of asymptotic dimension at most `n - 2` does not coarsely separate a coarse `PD(n)` space is a theorem of H. Patil, [arXiv:2506.21492](https://arxiv.org/abs/2506.21492); for families of subsets of Euclidean spaces see [arXiv:2607.03230](https://arxiv.org/abs/2607.03230). We give a short proof for families in the case that we need.
- *Part 3.* The map is Dumoncel's: Example 4.9 of arXiv:2409.20159, version 3 (Example 3.4.10 of the thesis), has it for `H = Z^2` and `N = Z`, to show that leaves need not be preserved if the subgroup separates. Part 3 is the general form of this example. For groups with more than one end and lamps on the elements a similar map is in Proposition 3.7 of arXiv:2105.04878.

For several kinds of lamps with infinite stabilizers, and for stabilizers that are not normal, we found no earlier source. Searched on 16 December 2026: DataCite by the names of these authors, by the newest titles of Z. He and by words, and the web; most papers were seen only as extracts. Not searched: MathSciNet, Google Scholar, MathOverflow.

## What is left

- Between parts 1 and 3 there is a gap. (W) also forbids that `Z` is cut by a set that looks like a piece of a wall but is not near a coset of `N_i`. We do not know whether the conclusion of part 1 can fail when only such sets cut `Z`.
- `Z` has to be coarsely simply connected. For one-ended spaces without this property we have nothing.
- Infinite lamp groups.

## Status

Written by an AI agent on 16 December 2026. A second AI agent read it and found one missing step in the examples and in part 4; the step was supplied as (0.4), and a third one read the repair and found it correct. No human expert has read it, and nothing is formalized.
