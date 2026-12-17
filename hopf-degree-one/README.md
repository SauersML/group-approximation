# Hopf's question on maps of degree one: the answer is no

**The question.** Map a closed manifold to itself so that, counted with signs, almost every point is hit exactly once. Must the
map be a homotopy equivalence? R. Kirby's *Problems in low-dimensional topology* (1995) prints this as Problem 5.26, with Hopf's
name:

> "Given a closed, orientable Mᵐ, is every map f : M → M of degree ±1 a homotopy equivalence?"

Such a map is always onto on the fundamental group. So the list asks two things, after J.-C. Hausmann: (A) is it injective there,
and (B) if so, is it an isomorphism on homology with coefficients in the group ring? Hausmann writes in 1987 that (A) "was raised by
H. Hopf around 1931".

**The answer.** No, to both. The first answer to the printed question that we know is A. Henriksson's, through (B): the preprints of
[26 November](https://doi.org/10.5281/zenodo.24571309) and [11 December 2026](https://doi.org/10.5281/zenodo.25106089) have, in every dimension
from 10 on, self-maps of degree one that are isomorphisms on the fundamental group and not homotopy equivalences. A note written by
an AI system and submitted by D. M. Hamdy on 6 December 2026 ([aiXiv:2612.02318](https://aixiv.online/abs/2612.02318)) has one in
dimension 22. Henriksson writes that the example "leaves open the separate question whether a self-map of degree +1 can fail to be
injective on the fundamental group". This package answers that question, (A): in every dimension from 10 on there is a closed smooth
manifold with a self-map of degree one that forgets a part of the fundamental group. We found no earlier answer to (A).

**Why it is interesting.** If `M` maps to `N` with degree one, then `M` is at least as complicated as `N`: its fundamental group
and its homology map onto those of `N`. So the question asks whether a closed manifold can be more complicated than itself. It
can, and homology with integer coefficients does not notice.

## What is proved

Nothing is assumed: no published theorem stands as a hypothesis.

1. **`smoothDegreeOneAnswer`.** For every `n ≥ 10` there are a closed connected orientable smooth `n`-manifold `M` and a map
   `f : M → M` that is the identity on `H_n(M; ℤ)` and not injective on the fundamental group. So `f` is not a homotopy
   equivalence.
2. **`not_kirbyProblem526`.** The question as printed, for topological manifolds and degree `±1`, has the answer no. Henriksson had
   this answer before us; here it follows from theorem 1.
3. **`exists_manifold_of_selfDomination`.** The step from complexes to manifolds. It is Henriksson's (26 November 2026,
   Proposition 3), by the same construction and in more dimensions: from `2d + 2` on, where `d` is the dimension of the complex. Here
   it is proved in Lean, in this form. Let `X` be a finite connected simplicial complex with `v` vertices, and let `r, s : X → X` be maps such that `r ∘ s` is homotopic to the identity. Then in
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

The small copy in one half of a double is in Henriksson's Proposition 3 and in aiXiv:2612.02318, Lemma 6. The latter also makes the
small copy by a formula in twice the dimension, as in the second move.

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

**On the question.** Hausmann ([2026](https://arxiv.org/abs/2612.12762)) traces problems of this kind back to H. Hopf's paper of
1931 (J. reine angew. Math. 165, 225-236). That a map of degree one is onto on the fundamental group is usually credited to P. Olum
(1953).

If every homomorphism from the fundamental group onto itself is injective, then in dimension at most 4 the map is a homotopy
equivalence (G. A. Swarup 1973 in dimension 3, Hausmann 1987 up to dimension 4, both quoted by R. J.
[Daverman 1993](https://numdam.org/item/CM_1993__86_2_159_0/), Theorem 2.2). In dimension at most 3 the group always has this
property, because it is residually finite (J. Hempel, with geometrization; A. I. Malcev). In every dimension the answer is yes for
virtually nilpotent groups (Hausmann 1987, quoted by Daverman). For every degree except `1` and `-1`, and every dimension from 6 on,
Hausmann has self-maps that are not injective on the fundamental group, according to Kirby's list.

Which homomorphisms of groups come from maps of degree one between two closed manifolds was studied by Hausmann in 1982, after a
question by S. Cappell (*Fundamental group problems related to Poincaré duality*, CMS Conf. Proc. 2, part 2, 327-336). According to
the review [Zbl 0555.57005](https://zbmath.org/0555.57005) he settles degree `±1` in every dimension from 4 on, and also discusses the
Hopf problem. By the condition in the review, the homomorphism from `G ≅ G × G` onto `G` that we use comes from such a map between
two closed manifolds with the same group. J. J. Rolland ([2015](https://arxiv.org/abs/1508.03670), Theorem 1.1) and Hausmann (2026,
Theorem 4.1, for nonzero degree) have further constructions. Our closed manifold is the boundary of a thickened complex; Hausmann
(2026, Theorem 9.1) uses such manifolds for self-maps of other degrees. One manifold in place of two, with degree one, is in
Henriksson's Proposition 3. Added here: a finite complex that dominates itself by a map with a kernel on the fundamental group
(theorem 4), and with it the answer to (A).

**On complexes that dominate themselves.** D. Kołodziejczyk ([2014](https://arxiv.org/abs/1411.1032)) asked: "Is it true that for
every polyhedron P, each homotopy domination of P over itself is a homotopy equivalence?" The question is older: Kołodziejczyk's
article of 2023 (Topology Appl. 339) credits it to a list of problems, probably J. Dydak, A. Kadlof and S. Nowak, *Open problems in
shape theory*, Warsaw 1981. We have seen only excerpts of the article, and not the list.

That the answer is no follows from OpenAI's [*A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two*](https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026)
(23 September 2026, Theorem 1.1), by an argument of Henriksson (26 November 2026, Proposition 2), which is not formalized here.
aiXiv:2612.02318, Proposition 5, has another example. Here the map moreover is not injective on the fundamental group.

Sketch of Henriksson's argument for the prime 2: the paper of OpenAI gives a finitely presented group `G`, a finite field `F` of characteristic 2 and `u`, `v` in `F[G]` with `uv = 1`
and `vu ≠ 1`. Read them as `k × k` matrices over `F₂[G]`, and lift these to `ℤ/4[G]` so that still `uv = 1`. Let `P` be the 3-sphere
with a 4-cell attached by degree 2; up to homotopy its self-maps are `ℤ/4`. So the matrices give self-maps of the wedge of `k` copies
of `P` and a finite 2-complex with group `G`. The map of `u` has the map of `v` as a right inverse, but it is not injective on `H₃` of
the universal cover.

**On the group.** Finitely generated groups with `G ≅ G × G` are due to J. M. Tyrer Jones (1974) and D. Meier (1982). According to a
review, R. Hirshon announced in 1986 a finitely presented group that is a proper direct factor of itself. Whether a nontrivial
finitely presented group can be isomorphic to `G × G`, or to `G × H` with `H ≠ 1`, was "still an open question" for Hirshon and Meier
([1992](https://doi.org/10.1017/S0004972700030422), page 513). It is Problem 21.47 of the
[Kourovka Notebook](https://arxiv.org/abs/1401.0300) (2026), a "well-known problem" entered by F. Fournier-Facio. G. Baumslag and
C. F. Miller III ([1988](https://doi.org/10.1112/blms/20.3.239)) had a finitely presented group that maps onto its own square.

Wei Ji and Jiang Yang found a finitely presented group with `G ≅ G × G` before us
([preprint, 14 December 2026](https://doi.org/10.13140/RG.2.2.26320.14080)); ours is another one. The step from a ring isomorphic to
its own square to such a group, through elementary matrices, appeared before us: I. Chifan, D. Drimbe and A. Ioana
([3 December 2026](https://arxiv.org/abs/2612.06551), Theorem 5.3) have a finitely generated group with property (T) that way. A
finitely presented group with a map onto itself that has a right inverse and is not injective, for which Kołodziejczyk also asks, was
given before us by bufoproover, in a Lean proof of
[5 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/195952). Whether a finitely generated group can be isomorphic
to a proper quotient of itself is a question that W. Magnus (1935) credits to Hopf.

**On the steps.** They go back to M. Kervaire and R. Steinberg (central extensions of Steinberg groups), S. Krstić and J. McCool
(finite presentations of these groups), H. Hopf (second homology of a group, 1942), H. Tietze and J. H. C. Whitehead (changing a
presentation), I. Berstein and T. Ganea (complexes dominated by manifolds, 1959), and S. Hartman and J. Mycielski (spaces of step
functions). `nonempty_homotopyEquiv_of_maps` is close to the nerve theorem (K. Borsuk, J. Leray, A. Weil), and
`exists_smooth_structure_of_shift` to a theorem of Whitehead on smoothing manifolds with transverse fields (Ann. of Math. 73, 1961),
which we did not open. Part of the work on singular homology is adapted from
[HamSandwich](https://github.com/akopjan/HamSandwich) by `akopjan` (Apache License 2.0). Everything rests on Mathlib.

We have not seen Hausmann's paper of 1982, only its review, and of the one of 1987 only the opening page. Parts of the construction
may be in them.

## Scope

The answer covers all dimensions from 10 on. The maps fail on the fundamental group. Maps that are injective there, part (B), are not
treated; for them see Henriksson and aiXiv:2612.02318. Daverman calls a closed manifold *hopfian* if the answer is yes for it, and in 1993 names as
unsolved whether it is enough that every homomorphism from the group onto itself is injective. Our group is not of this kind, so this
is not answered here. Aspherical manifolds, for which C. Neofytidis ([2025](https://arxiv.org/abs/2512.07238)) asks the question, are not treated either.

## How it was made

AI agents, directed by Sauers, found the proof, formalized it and wrote all texts. The AI systems used are not named here.
No human expert has reviewed this work. We claim no approval by anybody cited here. Licence: Apache 2.0.
