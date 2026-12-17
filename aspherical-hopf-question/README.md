# A closed aspherical manifold whose fundamental group is not Hopfian

**The question.** Map a closed manifold to itself so that, counted with signs, almost every point is hit exactly once. Is this map a
homotopy equivalence? This is Problem 5.26 in R. Kirby's *Problems in low-dimensional topology* (1995), printed there with Hopf's
name. A manifold is *aspherical* if its higher homotopy groups vanish; then its fundamental group decides it up to homotopy. For
these manifolds C. Neofytidis asked in [2017](https://arxiv.org/abs/1712.03582) (Problem 1.2):

> "Is every non-zero degree self-map of a closed oriented aspherical manifold either a homotopy equivalence or homotopic to a
> non-trivial covering?"

and in [2022](https://arxiv.org/abs/2211.06803) (Problem 2.11):

> "Is the fundamental group of any aspherical manifold Hopfian?"

A group is *Hopfian* if every homomorphism from the group onto itself is injective. S. Ivanov had asked in 2010, on
[MathOverflow](https://mathoverflow.net/questions/20827), whether the groups of all closed smooth aspherical manifolds are Hopfian.

**The answer.** No to both questions of Neofytidis. In every dimension from 630 on there is a closed aspherical manifold with a
self-map of degree one that is onto, but not injective, on the fundamental group.

**Why it is interesting.** The groups of closed aspherical manifolds have no torsion and satisfy Poincaré duality, and one could
hope that such a group is never isomorphic to a proper quotient of itself. Neofytidis calls it a long-standing question "whether the
fundamental group of every closed aspherical manifold is Hopfian" (2017, Section 2 of the final version), and says in Remark 1.6 that
this is conjectured, also for all finite covers. In [2025](https://arxiv.org/abs/2512.07238) Neofytidis writes that "no example of a
closed aspherical manifold with non-Hopfian fundamental group is known".

## What is proved

Nothing is assumed: no published theorem stands as a hypothesis.

1. **`exists_degreeOne_onto_not_injective`.** For every `n ≥ 630` there are a closed connected orientable aspherical `n`-manifold `M`
   and a map `f : M → M` that is the identity on `H_n(M; ℤ)`, onto on the fundamental group, and not injective there. So `f` is
   neither a homotopy equivalence nor homotopic to a covering.
2. **`exists_not_isHopfian`.** For every `n ≥ 630` there is such a manifold whose fundamental group is not Hopfian.
3. **`not_neofytidisProblem12`.** Problem 1.2, repeated in 2022 as Problem 2.12, has the answer no.
4. **`not_neofytidisProblem211`.** Problem 2.11 has the answer no.
5. **`not_asphericalDegreeOneQuestion`.** Hopf's question, for aspherical manifolds and degree `±1`, has the answer no.

*Closed* means compact, without boundary, and Hausdorff. *Orientable* means that `H_n(M; ℤ)` is isomorphic to `ℤ`, which for closed
connected manifolds is the usual notion. The manifolds are topological.

## The idea

Take a row of copies `…, A₀, A₁, A₂, …` of one group, such that the loss of `A₁` brings down all later copies, but leaves something
of `A₀`. Build a space in which `A₁` is lost. Moving the row by one place maps this space to itself, and what was left of `A₀` is
lost on the way.

1. **The groups.** Let `A = ⟨x, y | y₁ y y₁⁻¹ = y²⟩` with `y₁ = x y x⁻¹`, and `Γ = ⟨A, s | s x s⁻¹ = y⟩`. The copies are
   `Aₖ = sᵏ A s⁻ᵏ`, in the kernel `N` of the map `Γ → ℤ` that counts `s`. Kill the commutator subgroup of `A₀` in `N`. Then `A₁`,
   `A₂`, … die, `A₀` becomes infinite cyclic, and what has died is a group without homology in positive degrees.
2. **A finite complex.** `Γ` is the group of a finite aspherical complex, the complex of cliques of a graph with 314 vertices. A full
   subcomplex `K` is aspherical with the group `A`.
3. **A manifold with corners.** Triangulate a large sphere so that it contains the complex with every vertex doubled. Each pair of
   vertices is one complex coordinate, which can be turned. From these circles one gets a compact aspherical manifold with corners
   that maps to a circle; let `W` be a fibre of this map. It contains `K`. Turning all coordinates carries the fibre once around
   and gives a homeomorphism of `W` that keeps every face. The group of `W` is larger than `N`, but it still has such a row, and the
   homeomorphism moves it by one place.
4. **An exchange.** `K` has the homology of a circle and also lies in the product of a circle and a sphere. Take a neighbourhood of `K`
   out of `W` and put in the rest of this product. This kills the commutator subgroup of `A₀`, the space stays aspherical, and the
   homeomorphism becomes a self-map that forgets the loop `x`.
5. **Reflection.** Davis' reflection trick turns `W`, after the exchange, into a closed aspherical manifold, and the self-map goes
   along. Some open set is covered exactly once, so the square of the map has degree one. If a map of this kind were not onto on the
   fundamental group, it would lift to a proper covering and miss points there, and so be zero on the top homology.

The sphere in step 4 has dimension at least `2 · 314 + 1`, and the circle adds one: this is the number 630.

## What others can use

- `exists_covering_of_subgroup`: for a path connected, locally path connected and semilocally simply connected space `Y`, every
  subgroup `H` of `π₁(Y, y₀)` belongs to a path connected covering space with a point over `y₀` whose fundamental group has the image `H`.
- `davis_manifold_of_lifts`: Davis' theorem. A compact Hausdorff manifold with corners, reflected in its faces, is a closed aspherical
  manifold, if it has a covering in which the lifts of each face are disjoint and open in their union, and any finitely many lifts that
  meet in pairs have a weakly contractible intersection. For no lifts this says that the covering itself is weakly contractible.
- `surjective_map_of_coversOnce`: a map from a closed connected manifold to a connected manifold of the same dimension, at least 2,
  that covers some nonempty open set exactly once is onto on the fundamental group, if the top homology of the first manifold is not zero.
- `subsingleton_homotopyGroup`: a simply connected space without homology in positive degrees has trivial homotopy groups.

## What this builds on, and what is added

**The question.** For all closed manifolds the first answer that we know is A. Henriksson's ([26 November
2026](https://doi.org/10.5281/zenodo.24571309)), with maps that are isomorphisms on the fundamental group; those manifolds are not
aspherical. A theorem in the same repository, also in Lean, has closed smooth manifolds, not aspherical, in every dimension from
10 on, with a self-map of degree one that is not injective on the fundamental group. If the group is Hopfian, a self-map of degree
`±1` of a closed aspherical manifold is a homotopy equivalence. This covers dimension at most 3 (J. Hempel, A. I. Malcev, with
geometrization) and hyperbolic groups (Z. Sela).

**Close to it.** G. Mess (1990) found closed aspherical manifolds in every dimension from 4 on whose groups are not residually finite.
Compact aspherical manifolds with boundary and a group that is not Hopfian come from the groups of G. Baumslag and D. Solitar (1962).
I. Agol, answering Ivanov, proposed the reflection trick for a map of degree greater than 1.

**The steps.** `A` is the one-relator group of G. Baumslag (1969), also called the Baumslag-Gersten group. The reflection trick is
due to M. Davis (1983). Kernels of maps to `ℤ` in groups made from flag complexes go back to M. Bestvina and N. Brady (1997). I.
Leary ([2015](https://arxiv.org/abs/1512.06609)) has nested acyclic normal subgroups, indexed by the sets of integers, in groups
with a finite classifying space and in groups of closed aspherical manifolds, and the shift for the groups that belong to these
sets. M. Davis, G. Le and K. Schreve (2019) put aspherical manifolds together from thickened tori. The files on singular homology
are adapted, with changes, from [HamSandwich](https://github.com/akopjan/HamSandwich), a Lean development by akopjan.

**Added here:** the row, the homeomorphism of `W` that shifts it and keeps every face, and the exchange. Some sources we know only
through later texts, among them the papers of Baumslag, Davis (1983) and Mess and the page of Ivanov and Agol.

## Scope

The manifolds are topological. Nothing is proved here about smooth ones, so Ivanov's question is not answered here, and nothing about
dimensions 4 to 629. The number 630 is not claimed to be the best one. The same repository has a written proof for smooth manifolds in
every dimension from 4 on; it is not in Lean and not part of this package.

## How it was made

AI agents, directed by Sauers, found the proof, formalized it and wrote all texts. The AI systems used are not named here.
No human expert has reviewed this work. We claim no approval by anybody cited here. Licence: Apache 2.0.
