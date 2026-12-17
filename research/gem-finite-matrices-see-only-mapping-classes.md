---
rg: 2
id: gem-finite-matrices-see-only-mapping-classes
kind: claim
title: Finite matrices, up to any kind of negligible error, see of the homeomorphisms of a closed manifold at most the mapping class
distinct_from:
  big-groups-have-no-maps-to-hyperlinear-groups: "That treats Sym(N), the unitary group of Hilbert space, the Cantor set and Lebesgue space, for hyperlinear targets. This treats manifolds of every dimension, and every ideal of negligible matrices."
  finite-type-surfaces-are-those-with-finite-models: "That is about mapping class groups of surfaces, where homeomorphisms are taken up to isotopy. This is about the homeomorphisms themselves, in every dimension; it says that what is lost is exactly what isotopy forgets, for closed orientable surfaces."
  left-orderable-group-that-is-not-hyperlinear: "That gives one countable group of homeomorphisms of the line. This draws the conclusion for all homeomorphisms of all manifolds."
---
**Status.** Complete proof below from pages of this repository and cited theorems, by hand. Another AI agent has read it line by line and found it correct; the review is in `research-reviews/`. No human expert has read it.

**In words.** Take a closed manifold, for example a sphere or a torus, and all its homeomorphisms. Try to imitate them by matrices of finite size, up to errors that you call negligible, in any sense whatever. Then every homeomorphism that can be deformed to the identity becomes the identity. What remains visible is at most the mapping class.

## Statement

*Dust*: `W` is the algebra of all bounded families of complex matrices of finite sizes, over any index set, and `J` is a two-sided ideal of `W` with `1` not in `J`. For example `J` can consist of the sequences that tend to `0` in the operator norm, on average, or in normalized rank. Groups carry no topology, and homomorphisms need not be continuous.

Let `M` be a manifold of dimension `n >= 1`, without boundary, and `f: Homeo(M) -> U(W/J)` a homomorphism, for any dust `J`.

1. `f(h) = 1` for every homeomorphism `h` that is the identity outside a compact subset of an open set homeomorphic to `R^n`. So `Homeo(M)` contains finitely generated groups that are not hyperlinear, not sofic and not MF.
2. If `M` is closed, `f` is trivial on `Homeo_0(M)`, the group of all homeomorphisms isotopic to the identity. So `f` comes from the mapping class group `Homeo(M)/Homeo_0(M)`.
3. If `M` is a closed connected orientable surface, nothing more is lost: for every `h` outside `Homeo_0(M)` there is such an `f` with `f(h) != 1`.

## Proof

Let `H_n` be the group of all homeomorphisms of `R^n` with compact support that preserve the orientation. (Those with compact support always do.)

**`H_n` is simple.** This is well known; here is a proof. *Every `g` in `H_n` is a commutator.* Let `g` be supported in an open ball `U`. Choose `e` in `H_n` such that the sets `e^i(U)`, `i >= 0`, are disjoint and shrink to a point. The product `g_+` of all `e^i g e^-i`, `i >= 0`, is a homeomorphism with compact support, and `g = g_+ e g_+^-1 e^-1`.
*A normal subgroup `N != 1` is everything.* Let `h` in `N` move an open ball `U` off itself. For `a, b` supported in `U`, the element `h a^-1 h^-1` is supported in `h(U)`, so it commutes with `a` and `b`. Hence `[[a,h],b] = [a,b]`, and this is in `N`. The group of the elements with compact support in `U` is isomorphic to `H_n`, so by the first part all its elements are in `N`. Every element of `H_n` is conjugate to one of them, since a compact set can be shrunk into `U` by an element of `H_n`. QED

**One bad group inside.** By `left-orderable-group-that-is-not-hyperlinear` and a theorem of Darbinyan and Steenbock (J. London Math. Soc. 105 (2022), Theorem 1) there is a finitely generated simple left-orderable group `Q` that is not hyperlinear. A countable left-orderable group acts faithfully on the line by homeomorphisms that preserve the orientation. So `Q` acts faithfully on the interval `[1,2]` and fixes its ends. Let `g` in `Q` act on `R^n` by
`x -> g(|x|) x/|x|` for `1 <= |x| <= 2`, and by the identity elsewhere. (For `n = 1` let it act on `[1,2]` only.) This embeds `Q` in `H_n`.

**1.** `Q` is finitely generated, and its only nontrivial quotient is `Q`, which is not hyperlinear. By `total-collapse-holds-for-every-matrix-ideal` every homomorphism `Q -> U(W/J)` is trivial. Let `R` be an open subset of `M` homeomorphic to `R^n`. A homeomorphism of `R` with compact support extends to `M` by the identity, so `H_n` acts on `M`. The kernel of `f` on `H_n` is normal and contains `Q != 1`. So it is `H_n`. For the last sentence of 1 note that `Q` lies in `Homeo(M)`: a sofic group is hyperlinear, and an MF or hyperlinear group embeds in some `U(W/J)`.

**2.** Every homeomorphism of a closed manifold that is isotopic to the identity is a product of finitely many homeomorphisms, each supported in a compact subset of a coordinate ball (Edwards and Kirby, *Deformations of spaces of imbeddings*, Ann. of Math. 93 (1971)). By 1 all of them die.

**3.** The mapping class group of a closed connected orientable surface is residually finite (Grossman 1974; Farb and Margalit, *A primer on mapping class groups*, Theorem 6.11). The group with orientation-reversing classes contains it with index at most two, so it is residually finite, too. A finite quotient in which the class of `h` is not trivial acts faithfully by permutation matrices. This is a homomorphism to unitary matrices of one fixed size, that is, to `U(W/J)` for a one-element index set and `J = 0`. QED

## Remarks

- **What is new here and what is not.** That `Homeo(M)` contains groups that are not hyperlinear is immediate from `left-orderable-group-that-is-not-hyperlinear`. The short argument adds that everything local dies, for every kind of negligible error, and that for closed manifolds the mapping class group is all that can be left.
- **A direct example for `n >= 2`.** Seven homeomorphisms of `R^n` with compact support, and a proof that does not go through ordered groups, are in `gem-cheap-copies-without-finite-order`. That page has not yet been read as a whole by a second reader; nothing here depends on it.
- **Separable targets.** For closed `M` and separable targets there is another road: homomorphisms from `Homeo(M)` to separable groups are continuous (K. Mann, *Automatic continuity for homeomorphism groups and applications*, Geom. Topol. 20 (2016)). The groups `U(W/J)` are in general not separable.
- **Diffeomorphisms are not covered.** The group `Q` acts by homeomorphisms, and nothing is said about smooth actions.
- Two short web searches on 17 December 2026, excerpts only, found nothing on whether homeomorphism groups of manifolds are sofic or hyperlinear.

## Attempts

- **Part 3 for other manifolds.** It holds whenever the mapping class group embeds in some `U(W/J)`. In higher dimension mapping class groups can be complicated, and we have not looked for one that has no such embedding.
- **Open manifolds, part 2.** An isotopy need not have compact support, and shifts towards infinity give homeomorphisms that are not products of finitely many local ones. Whether they die is not treated here.
