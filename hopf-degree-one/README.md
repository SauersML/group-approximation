# Hopf's question on maps of degree one: the answer is no

**The question.** Map a closed manifold to itself so that, counted with signs, almost every point is hit exactly once. Must the
map be a homotopy equivalence? R. Kirby's *Problems in low-dimensional topology* (1995) prints this as Problem 5.26, with Hopf's
name:

> "Given a closed, orientable Mᵐ, is every map f : M → M of degree ±1 a homotopy equivalence?"

Such a map is always onto on the fundamental group. So the list asks first, after J.-C. Hausmann, whether it is injective there.
Hausmann writes in 1987 that this part "was raised by H. Hopf around 1931", and on 8 December 2026 that "the classical Hopf
problem remains open".

**The answer.** No. In every dimension from 10 on there is a closed smooth manifold with a self-map of degree one that forgets a
part of the fundamental group.

**Why it is interesting.** If `M` maps to `N` with degree one, then `M` is at least as complicated as `N`: its fundamental group
and its homology map onto those of `N`. So the question asks whether a closed manifold can be more complicated than itself. It
can, and homology with integer coefficients does not notice.

## What is proved

Nothing is assumed: no published theorem stands as a hypothesis.

1. **`smoothDegreeOneAnswer`.** For every `n ≥ 10` there are a closed connected orientable smooth `n`-manifold `M` and a map
   `f : M → M` that is the identity on `H_n(M; ℤ)` and not injective on the fundamental group. So `f` is not a homotopy
   equivalence.
2. **`not_kirbyProblem526`.** The question as printed, for topological manifolds and degree `±1`, has the answer no.
3. **`exists_manifold_of_selfDomination`.** The step from complexes to manifolds, for every example. Let `X` be a finite connected
   simplicial complex with `v` vertices, and let `r, s : X → X` be maps such that `r ∘ s` is homotopic to the identity. Then in
   every dimension from `2v + 2` on there is a closed smooth manifold `M` that contains `X` as a retract up to homotopy, with a
   self-map of degree `±1` that is `r` on `X`. Whatever `r` forgets, this map forgets too.
4. **`exists_selfDomination`.** There are a finite connected simplicial complex `X` and maps `r, s : X → X` such that `r ∘ s` is
   homotopic to the identity, but `r` is not injective on the fundamental group. This is a step of the proof that is of use by
   itself.

*Closed* means compact, without boundary, and Hausdorff. *Orientable* means that `H_n(M; ℤ)` is isomorphic to `ℤ`, which for closed
connected manifolds is the usual notion. "Connected" is our addition; the printed question does not say it. Homology is singular
homology.

## The idea

There is a finitely presented group `G ≠ 1` with `G ≅ G × G`. Forgetting one factor is a homomorphism from `G` onto `G` that is not
injective. We turn it into a map of closed manifolds in three moves.

1. **From the group to a complex.** `G` has a finite presentation, and so a finite complex `X` with fundamental group `G`. After
   adding spheres to `X`, the homomorphism comes from a map `r : X → X` that has a right inverse `s` up to homotopy. For this the
   first two homology groups of `G` must vanish; they do, because `G` is a Steinberg group.
2. **From the complex to a domain.** `X` is, up to homotopy, a finite union of boxes in `ℝ⁵`, and so a compact domain `V` there,
   given by one inequality. Replace `V` by its product with a cube of dimension 5 or more. Now there is room: a small copy of `V`,
   embedded along `s`, fits into `V`, and there is a map `V → V` that blows this copy up to all of `V` and does elsewhere what `r`
   does. Twice five is ten.
3. **From the domain to a manifold.** Glue two copies of `V` along the boundary. The result `M` is closed. Send the small copy in the
   top half onto the whole top half, and everything else to the bottom half. The top half is covered once, so the degree is `±1`, and
   doing it twice gives degree one. On the bottom half the map still forgets a factor of `G`.

## What others can use

- **`exists_degreeOne_of_selfDomination`.** By theorem 3, a finite complex with a self-map that has a right inverse up to homotopy
  but is not a homotopy equivalence gives closed manifolds with self-maps of degree one that are not homotopy equivalences.
- **`Domain.exists_manifold_of_selfDomination`.** The same for a compact domain in `ℝᵐ`, in every dimension from `2m` on.
- **`exists_domain_of_presentation`.** The complex of every finite presentation, with any number of generators and relators, is
  homotopy equivalent to a compact domain in `ℝ⁵`.
- **`nonempty_homotopyEquiv_of_maps`.** Take two finite families of closed convex sets with the same index set. If there are maps
  in both directions, continuous or not, that respect the pieces, then the two unions are homotopy equivalent.
- **`tietzeEquivalence`.** Two finite presentations of the same group give homotopy equivalent complexes, once spheres are added
  to both; the numbers of spheres are explicit.
- **`exists_smooth_structure_of_shift`.** Let `Φ` be a continuous function on `ℝⁿ⁺¹` such that `|Φ| ≤ b` on a compact set only.
  If `Φ` grows there with speed one along a Lipschitz field of directions, then the zero set of `Φ` is a smooth manifold. `Φ` needs
  no derivative.
- **`exists_group_iso_square`.** A nontrivial finitely presented group isomorphic to its own square.

Also included, for Mathlib's singular homology: homotopy invariance, the Mayer-Vietoris sequence and the homology of spheres.

## What this builds on, and what is added

**On the question.** In dimension at most 3 the answer is yes: the fundamental group is residually finite (J. Hempel, with
geometrization), so every homomorphism from it onto itself is injective (A. I. Malcev). In dimension 4 it is yes for all groups with
this last property, and in every dimension for virtually nilpotent groups (Hausmann 1987, quoted by R. J.
[Daverman 1993](https://numdam.org/item/CM_1993__86_2_159_0/)). For every degree except `1` and `-1`, and every
dimension from 6 on, Hausmann has self-maps that are not injective on the fundamental group, according to Kirby's list. Hausmann
([2026](https://arxiv.org/abs/2612.12762), Theorem 4.1) and J. J. Rolland ([2015](https://arxiv.org/abs/1508.03670), Theorem 1.1)
construct maps of degree one between two closed manifolds from a homomorphism of their groups. Added here: the two manifolds are the
same.

**On complexes that dominate themselves.** D. Kołodziejczyk ([2014](https://arxiv.org/abs/1411.1032)) asked: "Is it true that for
every polyhedron P, each homotopy domination of P over itself is a homotopy equivalence?" That the answer is no also follows from the
counterexample to Kaplansky's direct finiteness conjecture (OpenAI, 23 September 2026), by a short argument that is neither in that
paper nor formalized here. Here the map moreover is not injective on the fundamental group.

Sketch of the short argument: the counterexample gives a finitely presented group `G` and square matrices `u`, `v` over `F₂[G]` with
`uv = 1` and `vu ≠ 1`. Lift them to `Z/4[G]`; then `uv = 1 + 2x` is a unit, and dividing `v` by it gives `uv = 1` again. Let `K` be a
finite 2-complex with fundamental group `G`, let `P` be the 3-sphere with a 4-cell attached by degree 2, and let `X` be the wedge of
`K` with `k` copies of `P`, where `k` is the size of the matrices. Take the maps `X → X` that are the identity on `K` and send each
copy of `P` into the lifts of these copies in the universal cover of `X`. Up to homotopy they are the matrices over `Z/4[G]`, with
composition as product. So `u` and `v` give maps `g` and `s` with `g ∘ s` homotopic to the identity. But `u(1 - vu) = 0`, so `g` is
not injective on `H₃` of the universal cover. Both maps are isomorphisms on the fundamental group.

**On the group.** Wei Ji and Jiang Yang found a finitely presented group with `G ≅ G × G` before us
([preprint, 14 December 2026](https://doi.org/10.13140/RG.2.2.26320.14080)); ours is another one. According to a review, R. Hirshon
announced in 1986 a finitely presented group that is a proper direct factor of itself. Finitely generated groups with `G ≅ G × G` are
due to J. M. Tyrer Jones (1974) and D. Meier (1982). Whether a finitely generated group can be isomorphic to a proper quotient of
itself is a question that W. Magnus (1935) credits to Hopf.

**On the steps.** They go back to M. Kervaire and R. Steinberg (central extensions of Steinberg groups), S. Krstić and J. McCool
(finite presentations of these groups), H. Hopf (second homology of a group, 1942), H. Tietze and J. H. C. Whitehead (changing a
presentation), I. Berstein and T. Ganea (complexes dominated by manifolds, 1959), and S. Hartman and J. Mycielski (spaces of step
functions). Part of the work on singular homology is adapted from
[HamSandwich](https://github.com/akopjan/HamSandwich) by `akopjan` (Apache License 2.0). Everything rests on Mathlib.

We have not seen Hausmann's paper of 1987, only its opening page. Parts of the construction may be in it.

## Scope

The answer covers all dimensions from 10 on. The maps fail on the fundamental group; maps that are injective there, the second half
of Problem 5.26, are not treated.

## How it was made

AI agents, directed by Sauers, found the proof, formalized it and wrote all texts. The AI systems used are not named here.
No human expert has reviewed this work. We claim no approval by anybody cited here. Licence: Apache 2.0.
