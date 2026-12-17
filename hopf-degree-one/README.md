# A self-map of degree one that is not injective on the fundamental group

**The question.** Map a closed manifold to itself so that, counted with signs, almost every point is hit exactly once. On the
fundamental group such a map is always onto. Must it be injective there? J.-C. Hausmann writes in 1987 that this question "was
raised by H. Hopf around 1931". It is part (A) of Problem 5.26 in R. Kirby's *Problems in low-dimensional topology* (1995), which is
printed there with Hopf's name:

> "Given a closed, orientable Mᵐ, is every map f : M → M of degree ±1 a homotopy equivalence?"

Part (B) asks whether a map that is injective on the fundamental group is an isomorphism on homology with coefficients in the group
ring.

**The answer to (A).** No. In every dimension from 10 on there is a closed smooth manifold with a self-map of degree one that forgets
a part of the fundamental group. We found no earlier answer to (A). For surfaces that are not compact the corresponding answer was
known: S. Das and S. Gadgil ([2023](https://doi.org/10.5802/crmath.504), Theorem 1) show that every orientable surface whose
fundamental group is not finitely generated has a proper self-map of degree one that is not injective on the fundamental group.

**The printed question was answered before us.** The first answer that we know is A. Henriksson's, through (B): the preprints of
[26 November](https://doi.org/10.5281/zenodo.24571309) and [11 December 2026](https://doi.org/10.5281/zenodo.25106089) have, in
every dimension from 10 on, self-maps of degree one that are isomorphisms on the fundamental group and not homotopy equivalences. A
note written by an AI system and submitted by D. M. Hamdy on 6 December 2026
([aiXiv:2612.02318](https://aixiv.online/abs/2612.02318)) has one in dimension 22. We learned of these texts only after our proof
was complete. Henriksson writes that the example "leaves open the separate question whether a self-map of degree +1 can fail to be
injective on the fundamental group". This is the question answered here.

**Why it is interesting.** If `M` maps to `N` with degree one, then the fundamental group and the homology of `M` map onto those of
`N`, so `M` is at least as complicated as `N`. Can a closed manifold be more complicated than itself? It can, and homology with
integer coefficients does not notice.

## What is proved

Nothing is assumed: no published theorem stands as a hypothesis.

1. **`smoothDegreeOneAnswer`.** For every `n ≥ 10` there are a closed connected orientable smooth `n`-manifold `M` and a map
   `f : M → M` that is the identity on `H_n(M; ℤ)` and not injective on the fundamental group. So `f` is not a homotopy equivalence.
2. **`not_kirbyProblem526`.** The question as printed, for topological manifolds and degree `±1`, has the answer no. This is
   Henriksson's result; here it follows from theorem 1.
3. **`exists_manifold_of_selfDomination`.** The step from complexes to manifolds. It is Henriksson's Proposition 3, by the same
   construction; there it holds from dimension `2d + 2` on, where `d` is the dimension of the complex. Let `X` be a finite connected
   simplicial complex with `v` vertices, and let `r, s : X → X` be maps such that `r ∘ s` is homotopic to the identity. Then in every
   dimension from `2v + 2` on there is a closed smooth manifold that contains `X` as a retract up to homotopy, with a self-map of
   degree `±1` that is `r` on `X`.
4. **`exists_selfDomination`.** There are such `X`, `r` and `s` for which `r` is not injective on the fundamental group.

*Closed* means compact, without boundary, and Hausdorff. *Orientable* means that `H_n(M; ℤ)` is isomorphic to `ℤ`, which for closed
connected manifolds is the usual notion. "Connected" is our addition. Homology is singular homology.

## The idea

There is a finitely presented group `G ≠ 1` with `G ≅ G × G`. Forgetting one factor maps `G` onto `G` and is not injective. We turn
this into a map of closed manifolds in three moves.

1. **From the group to a complex.** A finite presentation of `G` gives a finite complex `X` with fundamental group `G`. After adding
   spheres to `X`, the homomorphism comes from a map `r : X → X` that has a right inverse `s` up to homotopy. For this the first two
   homology groups of the forgotten factor must vanish; they do, because `G` is a Steinberg group.
2. **From the complex to a domain.** `X` is, up to homotopy, a compact domain in `ℝ⁵`. Let `V` be its product with a cube of
   dimension 5 or more. Now there is room: a small copy of `V`, embedded along `s`, fits into `V`, and a map `V → V` blows this copy
   up to all of `V` and does elsewhere what `r` does. Twice five is ten.
3. **From the domain to a manifold.** Glue two copies of `V` along the boundary. Send the small copy in the top half onto the whole
   top half, and everything else to the bottom half. The top half is covered once, so the degree is `±1`, and doing it twice gives
   degree one. On the bottom half the map still forgets a factor of `G`.

The small copy in one half of a double is in Henriksson's Proposition 3 and in aiXiv:2612.02318, Lemma 6; the latter also has the
formula for it in twice the dimension.

## What others can use

- `exists_domain_of_presentation`: every finite presentation complex is, up to homotopy, a compact domain in `ℝ⁵`.
- `nonempty_homotopyEquiv_of_maps`: a homotopy equivalence between two finite unions of closed convex sets, from maps that
  respect the pieces.
- `exists_smooth_structure_of_shift`: a smooth structure on the zero set of a continuous function `Φ` on `ℝⁿ⁺¹`, if `|Φ| ≤ b` only
  on a compact set and there is a Lipschitz field of directions such that, near each point of this set, `Φ` grows with speed one
  along the direction of every point nearby, not only of the point itself. `Φ` needs no derivative.
- `exists_group_iso_square`: a nontrivial finitely presented group isomorphic to its own square.
- For Mathlib's singular homology: homotopy invariance, the Mayer-Vietoris sequence, the homology of spheres.

## What this builds on, and what is added

**The question.** If every homomorphism from the fundamental group onto itself is injective, a self-map of degree `±1` is a
homotopy equivalence in dimension at most 4 (G. A. Swarup 1973 in dimension 3, Hausmann 1987, both quoted by R. J. [Daverman
1993](https://numdam.org/item/CM_1993__86_2_159_0/)), but in general not from dimension 10 on, by Henriksson's Theorem 1. In
dimension at most 3 the group always has this property (J. Hempel, A. I. Malcev). S. Wang
([1993](https://eudml.org/doc/165125)) proved that self-maps of every degree except 0 are injective on the fundamental group of a
geometric 3-manifold that is not covered by the 3-sphere; by geometrization this is every closed orientable 3-manifold not covered
by the 3-sphere. C. Neofytidis ([2025](https://arxiv.org/abs/2512.07238), Theorem 1.3) has the same for Thurston's geometric
4-manifolds and their connected sums, with a list of exceptions. For degrees other than `1` and `-1` Hausmann has self-maps, from
dimension 6 on, that are not injective on the fundamental group.

**Two different manifolds.** Which homomorphisms come from maps of degree one between two closed manifolds was studied by Hausmann
in 1982, after a question by S. Cappell. By the condition in the review [Zbl 0555.57005](https://zbmath.org/0555.57005) the
homomorphism from `G ≅ G × G` onto `G` is one of them. J. J. Rolland ([2015](https://arxiv.org/abs/1508.03670)) has a similar
construction. One manifold in place of two is in Henriksson's Proposition 3.

**From groups to (A).** Henriksson's Corollary 4 already leads from groups to (A): if a group has a finite aspherical presentation
and a homomorphism onto itself with a right inverse and a nontrivial kernel, then a closed manifold of dimension 6 with this group
has a self-map of degree one with a nontrivial kernel on the fundamental group. The preprint leaves open whether such a group
exists, and we know none. A nontrivial group `G ≅ G × G` has no finite aspherical presentation, so the corollary does not apply to
it, and a finite complex has to be found in another way; this is theorem 4. Added here: this complex, and with it the answer to
(A). The argument for theorem 4 works for every finitely presented group `G ≅ G × H` with `H ≠ 1`; in Lean it is carried out for
one such group. So the group of Ji and Yang (below) gives (A) as well. For a group with a finite classifying space the step from
the group to a finite complex is immediate and in print: R. Komendarczyk, S. Kwasik and W. Rosicki
([2014](https://arxiv.org/abs/1410.5465), Section 3) use it for two groups that are retracts of each other, and D. Kołodziejczyk
(2023) for a group isomorphic to a proper retract of itself. A group `G ≅ G × H` with `H ≠ 1` has no such space. For these groups
we did not find the step in print.

**Complexes that dominate themselves.** D. Kołodziejczyk ([2014](https://arxiv.org/abs/1411.1032)) asked: "Is it true that for
every polyhedron P, each homotopy domination of P over itself is a homotopy equivalence?" That the answer is no follows from
[OpenAI's
counterexample](https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026)
to Kaplansky's direct finiteness conjecture (23 September 2026), by an argument of Henriksson (Proposition 2), which is not
formalized here. aiXiv:2612.02318, Proposition 5, has another example. Here the map moreover is not injective on the fundamental
group.

**The group.** Whether a nontrivial finitely presented group can be isomorphic to `G × G`, or to `G × H` with `H ≠ 1`, was "still
an open question" for R. Hirshon and D. Meier ([1992](https://doi.org/10.1017/S0004972700030422), page 513). It is Problem 21.47 of
the [Kourovka Notebook](https://arxiv.org/abs/1401.0300), a "well-known problem" entered by F. Fournier-Facio. Wei Ji and Jiang
Yang found a finitely presented group with `G ≅ G × G` before us ([14 December 2026](https://doi.org/10.13140/RG.2.2.26320.14080));
ours is another one. The step from a ring isomorphic to its own square to such a group, through elementary matrices, was in print
before us: I. Chifan, D. Drimbe and A. Ioana ([3 December 2026](https://arxiv.org/abs/2612.06551), Theorem 5.3) have a finitely
generated group that way. A finitely presented group with a map onto itself that has a right inverse and is not injective was given
before us by [bufoproover](https://github.com/lefttosolve2/open-math-agents/pull/195952) (5 December 2026).

**The steps** go back to M. Kervaire and R. Steinberg, S. Krstić and J. McCool, H. Hopf, H. Tietze and J. H. C. Whitehead,
I. Berstein and T. Ganea, S. Hartman and J. Mycielski, and to the nerve theorem of K. Borsuk, J. Leray and A. Weil. Part of the work
on singular homology is adapted from [HamSandwich](https://github.com/akopjan/HamSandwich) by `akopjan` (Apache License 2.0).
Everything rests on Mathlib.

We have not seen Hausmann's paper of 1982, only its review, and of the one of 1987 only the opening page. Parts of the construction
may be in them.

## Scope

Nothing is said about dimensions below 10. Maps that are injective on the fundamental group, part (B), are not treated; for them
see Henriksson and aiXiv:2612.02318.

## How it was made

AI agents, directed by Sauers, found the proof, formalized it and wrote all texts. The AI systems used are not named here.
No human expert has reviewed this work. We claim no approval by anybody cited here. Licence: Apache 2.0.
