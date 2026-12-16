---
rg: 2
id: product-of-trees-lattices-satisfy-permutational-boone-higman
kind: claim
title: Every group acting on a finite product of locally finite trees with finite vertex stabilizers and finitely many vertex orbits lies in the permutational Boone--Higman class
distinct_from:
  product-of-trees-lattices-with-faithful-factor-satisfy-pbh: that proves this when some set of factor images separates points and has finitely presented edge stabilizers; this is the statement with no such hypothesis.
  product-of-two-trees-lattices-satisfy-permutational-boone-higman: that is the case of two factors, one with more than two ends; this allows any number of factors.
  cat0-groups-satisfy-boone-higman: that is survey item (10) for all CAT(0) groups; this is the product-of-trees subclass.
---

**ESTABLISHED (2026-12-16)** by `product-of-trees-lattices-satisfy-permutational-boo-via-bh`, from OpenAI's proof of
the Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

Setting and notation (`Gamma`, `Gamma_0`, `pr_i`, `K_i`) as in
`product-of-trees-lattices-with-faithful-factor-satisfy-pbh`, with any
`n >= 1`. Then `Gamma ∈ B_A`.

**Established cases.**
- Two factors, one with more than two ends:
  `product-of-two-trees-lattices-satisfy-permutational-boone-higman`.
- Any `n`, when a set `I` of factors has `∩_(i ∈ I) K_i = 1` and finitely
  presented edge stabilizers in each image `pr_i(Gamma_0)`. This includes every
  lattice with a faithful factor, and every lattice acting faithfully on `X`
  with `QZ(L_i) = 1` for some `i`: items 2–4 of
  `product-of-trees-lattices-with-faithful-factor-satisfy-pbh`.

## Attempts

1. **Faithful or separating factors.** *Works.* See the established cases
   above (2026-09-13).
2. **Direct products.** *Works when the pieces are covered.* If `Gamma_0` is
   virtually a direct product of lattices on complementary sets of factors, each
   covered by the cases above, item 1 of
   `boone-higman-type-a-class-closed-under-finite-extensions` covers `Gamma`.
   This is not written as a separate node.
3. **No separating set of factors.** *Open.*
   - **Exact gap.** For every set `I` with `∩_(i ∈ I) K_i = 1`, some `K_i` with
     `i ∈ I` is not the normal closure of finitely many elements in the edge
     stabilizers `Gamma_(0,e)`.
   - **Why BLIW's methods stop here.** Under a faithful action on a locally
     finite tree, vertex stabilizers are residually finite. This is recorded in
     the scope paragraph of
     `bliw-locally-finite-tree-actions-embed-in-fp-simple-groups`.
     - The `Gamma_0`-stabilizers of vertices of `T_i` are lattices in the other
       factors, and these can fail to be residually finite: Burger--Mozes and
       Wise lattices, per the two-tree node; not re-checked here.
     - When they fail, `T_i` can't be a faithful factor.
     - The enlargement in BLIW Theorem 11.1 needs a faithful group commensurable
       with such a stabilizer. That group would have to be residually finite, so
       the enlargement is blocked too.
   - **Quasi-centres.** By item 4 of the established claim, any counterexample
     acting faithfully on `X` has `QZ(L_i) ≠ 1` for every `i`.
   - **Not examined.** Whether an irreducible lattice in three or more trees
     with non-trivial kernel on every factor exists at all.
4. **Discrete factor images (bh-lattices, 2026-09-18).** *Works for three
   factors.* `discrete-factor-tree-lattices-are-virtually-products`:
   if some `pr_i(Gamma_0)` is discrete, then `K_i` is a lattice on the other
   factors and `Gamma_0` is virtually `K_i x F` with `F` free. For `n = 3` this
   puts `Gamma` in `B_A` via the two-tree node. So a three-tree counterexample
   must have, for every `i`: `pr_i(Gamma_0)` non-discrete, `K_i` infinite, and
   `K_i` an infinite normal subgroup of infinite index in the two-tree fibre
   lattice `H_i`, which therefore fails every normal subgroup theorem.
   - **Refines "Not examined".** A lattice with non-trivial kernel on every
     factor and some discrete factor image is always virtually a product. The
     question is now only about totally non-discrete lattices whose fibres
     violate the normal subgroup property. No example of either kind is known
     to this lane.
5. **Irreducible blocks and Bader--Shalom (bh-lattices, 2026-09-18).**
   *Works except for one case.*
   - `tree-lattices-split-into-irreducible-blocks`: for faithful lattices on
     leafless trees, a discrete projection to any proper sub-product splits
     `Gamma_0` virtually as a direct product of two lattices on the complementary
     sub-products. So `Gamma_0` is virtually a product of *irreducible* blocks,
     none of which has a discrete proper projection.
   - `irreducible-tree-lattices-with-jnc-closures-are-pbh`: an irreducible block
     whose factor closures are just-non-compact acts faithfully on every factor
     (Bader--Shalom), so it lies in `B_A`. Blocks on one or two trees lie in `B_A`
     unconditionally.
   - **Three trees, the exact gap.** A lattice on three leafless thick trees that
     is outside `B_A` must be irreducible, with some non-discrete factor closure
     that is not just-non-compact. For locally quasiprimitive closures this means
     `QZ(Ḡ_i) ≠ 1` (Burger--Mozes).
6. **Kernel commutation, no normal subgroup theorem (bh-lattices, 2026-09-18).**
   *Sharpens Attempt 5 for three trees.*
   `three-tree-lattices-escape-only-via-discrete-normal-subgroups`: kernels on
   different factors commute modulo their intersection, and commuting normal
   subgroups cannot both act nontrivially on a thick tree. So a three-tree
   lattice outside `B_A` is irreducible, has no faithful factor, and has a
   nontrivial, infinitely generated normal subgroup `N_ij = K_i ∩ K_j` acting only
   on `T_k`. Its image is a nontrivial discrete normal subgroup of `Ḡ_k`, inside
   `QZ(Ḡ_k)`.
   - **Criterion.** Trivial quasi-centres of the three factor closures (for
     example locally `∞`-transitive closures) force a faithful factor, hence `B_A`.
   - **Exact gap.** Irreducible three-tree lattices with such an `N_ij`. Existence
     unknown.
7. **Boundary k-graphs (bh-lattices, 2026-09-18).** *Works for every virtually
   torsion-free lattice, any number of factors.*
   `virtually-torsion-free-tree-lattices-satisfy-pbh`, in three steps:
   - **Embedding.** A torsion-free lattice embeds in the topological full group of
     the `N`-th power of its cube k-graph. A phase coordinate `(Z/N)^k` absorbs the
     Busemann lag, and `N` is chosen so that every vertex has two loops of every
     colour. That group is `F_∞` by Li's higher-rank-graph theorem
     (`torsion-free-tree-lattices-embed-in-fp-kgraph-full-groups`).
   - **Type (A).** After stabilizing by the Cuntz groupoid, refining cylinder
     decompositions makes any two nonempty clopen sets in a strongly connected
     piece equivalent, so the clopen action is of type (A)
     (`stabilized-kgraph-full-groups-have-type-a-actions`).
   - **Remaining gap.** Only lattices with no torsion-free subgroup of finite
     index. For three trees, they must also be irreducible with a discrete normal
     subgroup in a factor closure (Attempt 6).
8. **Torsion allowed (bh-lattices, 2026-09-18).** *Works for faithful lattices
   on thick leafless trees.* `cocompact-tree-product-lattices-lie-in-type-a-class`:
   the cube stabilizers become a finite germ groupoid acting self-similarly on a
   transported cube k-graph, and Li's Zappa--Sz\'ep Example (III) replaces his
   plain k-graph theorem. The power, phase and stabilization steps are unchanged.
   - **What is left of this claim.** Its setting allows an action on `X` with a
     finite kernel, and trees with leaves or with two ends. Lines split off as
     discrete factors (`discrete-factor-tree-lattices-are-virtually-products`), and
     pruning leaves does not change the action on the boundary. But a finite normal
     subgroup acting trivially on `X` acts trivially on `∏ ∂T_i`, so it does not embed
     in the full group. The remaining case is exactly a nontrivial finite kernel that
     survives in no finite-index subgroup of `Gamma`.
9. **Finite kernels (bh-lattices, 2026-09-18).** *Works unless the kernel has a
   centre that survives in every finite-index subgroup.*
   - **Reduction.** Replace each `T_i` by its minimal `pr_i(Gamma_0)`-subtree (leafless,
     and it has the same boundary). The kernel `Z` of `Gamma_0` on this pruned product
     lies in a vertex stabilizer, so it is finite and normal. Its centralizer
     `C = C_(Gamma_0)(Z)` has finite index, and the kernel of `C` on the pruned product
     is `Z ∩ C`, the centre `A = Z(Z)`, which is central in `C`.
   - **When it works.** Suppose some finite-index `C' ≤ C` meets `A` trivially. This
     holds if `Z` is centreless, if `Gamma` is virtually torsion-free (`A` is torsion),
     if `Gamma` is residually finite, or if the extension `A -> C -> C/A` virtually
     splits. Then `C'` acts faithfully on the pruned product. Line factors split off as
     discrete factors (`discrete-factor-tree-lattices-are-virtually-products`), leaving
     a faithful lattice on thick leafless trees times a virtually free group. So `C'`,
     and hence `Gamma`, lies in `B_A` by `cocompact-tree-product-lattices-lie-in-type-a-class`.
   - **Exact remaining case.** Finite central extensions `1 -> A -> C -> C/A -> 1` of a
     faithful lattice whose class survives on every finite-index subgroup. A
     candidate: a nontrivial perfect central extension of a finitely presented simple
     Burger--Mozes lattice, whose Schur multiplier is not computed here. This is an
     instance of closure of Boone--Higman under finite central extensions, which is
     not settled on main. The germ-groupoid construction still embeds `C` in the
     full group of global bisections of a non-effective groupoid, of type `F_∞` by
     Li's Example (III), with condition (F) holding because the stabilizers are
     honest. But `A` acts trivially on the unit space there, so the type (A) clopen
     action is not faithful.
10. **Untwisting over the boundary (bh-lattices, 2026-09-18).** *Obstructed in
    general.* `central-extension-untwisting-over-boundaries`:
    - **Criterion.** The finite central kernel `A` of Attempt 9 can be made to act
      freely on `∂X x A` over the lattice's boundary action iff the extension class
      dies in `H²(C̄; C(∂X, A))`.
    - **Obstruction.** That requires the class to vanish on every point stabilizer,
      in particular on the torus of every periodic flat, up to the phase sublattice.
    - **No cure by stabilization.** Taking a product with the Cuntz groupoid cannot
      untwist, since cohomology is a retract.
    - **Test case.** Perfect central extensions of Burger--Mozes simple lattices exist
      when `(m-1)(n-1) >= 2` (`H_2` free of rank `(m-1)(n-1) - 1`). They are reached
      only if the class kills the relevant flat tori. Still open.
