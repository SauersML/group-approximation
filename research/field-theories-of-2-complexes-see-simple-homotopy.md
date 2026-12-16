---
rg: 2
id: field-theories-of-2-complexes-see-simple-homotopy
kind: claim
title: "Field theories of 2-complexes with values in super vector spaces, or in one of the known well-behaved symmetric tensor categories, take the same value on simple homotopy equivalent 2-complexes; so they cannot detect a counterexample to the Andrews-Curtis conjecture"
distinct_from:
  andrews-curtis-conjecture: "That is the conjecture, which stays open. This says that one class of invariants cannot refute it."
---

**Not continued.** This line of work was closed on 2026-12-16. The page stands as it was when its proof had been read once.

**In words.** In 1992 Quinn proposed to look for counterexamples to the Andrews–Curtis conjecture with topological field theories: numbers for 2-complexes that do not change under Andrews–Curtis moves, and that might differ for two complexes that are simple homotopy equivalent. Bobtcheva showed that such a theory is the same as a cocommutative Hopf algebra with integrals, that is, a finite group in a generalized sense. The Theorem says that theories with values in the categories (a), (b), (c) below cannot do this. The number counts, with multiplicity, the homomorphisms from the fundamental group to the generalized group, and the multiplicity sees the relators only modulo commutators of elements of their own normal closure `N`. By a theorem of Quinn, simple homotopy equivalent complexes have, after moves, relators that agree modulo `[N, N]`.

## Setting

*2CW* is the category of Bobtcheva (arXiv:2309.04830v3): the objects are finite one-point unions of circles, the morphisms are finite 2-complexes with incoming and outgoing circles, up to 2-equivalence (homotopies of the attaching maps of the 2-cells, and expansions and collapses of cells of dimension at most 2). Two closed connected 2-complexes are 2-equivalent exactly if presentations of them are connected by Andrews–Curtis moves, Nielsen moves on the generators, and adding or removing a generator together with a relator equal to it.

A *field theory of 2-complexes with values in C* is a (strong) symmetric monoidal functor `F: 2CW → C`. By Bobtcheva's Theorem A it is the same thing as a cocommutative Hopf algebra `H = F(S^1)` in C with a two-sided integral element `Λ: 1 → H` and a two-sided integral form `λ: H → 1` with `λΛ = 1`. For a presentation `P = <x_1..x_n | r_1..r_m>` with 2-complex `K_P`, the value `F(K_P)` in `End(1)` is the composition: `Λ^(⊗n)`; then copy, invert and multiply the letters as the words `r_i` say, a map `H^(⊗n) → H^(⊗m)`; then `λ^(⊗m)`.

A pretannakian category over an algebraically closed field `k` (abelian, `k`-linear, symmetric, rigid, objects of finite length, `End(1) = k`) is *maximally nilpotent* if for every commutative algebra `X` in its ind-completion the kernel of the map from `X` to its largest quotient that is an ordinary `k`-algebra is a nil ideal (Coulembier, Etingof and Ostrik, arXiv:2306.09727, Section 3.2 and Proposition 3.2.2).

## Theorem

Let `F: 2CW → C` be a field theory of 2-complexes, where C is one of the following.

- (a) Vector spaces over any field `k`, or super vector spaces over a field `k` of characteristic not 2.
- (b) A pretannakian category of moderate growth over an algebraically closed field of characteristic 0; for example the representations of a finite-dimensional triangular Hopf algebra.
- (c) A maximally nilpotent pretannakian category over an algebraically closed field; for example the Verlinde category `Ver_p`, or `Ver_(2^∞)`, or `Ver_9`. More generally, any C with a symmetric monoidal functor to such a category that is injective on `End(1)`.

Let `K` and `K'` be finite connected 2-complexes that are simple homotopy equivalent. Then `F(K) = F(K')`. In particular `F(K) = 1` for every contractible finite 2-complex `K`.

So no such field theory can detect a counterexample to the Andrews–Curtis conjecture, neither to the original one (contractible complexes) nor to the generalized one (simple homotopy equivalent complexes are 2-equivalent).

**Not covered:** symmetric monoidal categories that are not of the kinds (a), (b), (c), and ribbon categories that are not symmetric.

## Tests

By computer, exactly, for the first Frobenius kernel of `SL_2` in characteristic 2 and 3: the standard presentation, AK(1), AK(2), AK(3) and two more presentations of the trivial group have the value 1; `<x, y | [x, y], 1>` and `<x, y | x^p, y>` have the value 0, so the invariant is not constant. The reviewer found the value 1 for AK(2), AK(3) and AK(4) with a separate program in characteristic 3. A pair of complexes that are not contractible and are related by an s-move was not tested.

## Attempts

- *First version: only contractible complexes and finite supergroups.* There the space of homomorphisms is one reduced point, and the value is a power of the determinant of the exponent matrix. The comparison modulo `[N, N]` replaced it.
- *Quinn's own invariants from semisimple categories.* We expect that they are of the form treated here. The argument was written down, but nobody has read it, so it is not claimed.
- *Values in modules over a commutative ring.* Reduction to the residue fields gives only that the difference of the two values is nilpotent. Not settled.

**Novelty.** Known before: every multiplicative invariant whose value on the 2-sphere is invertible is blind (Quinn, arXiv:hep-th/9202044v2, Section 2); Quinn's invariants from Lie families are determined by homology if the Euler characteristic is at least 1 (Bobtcheva and Quinn, arXiv:math/0012212v1, Corollary 1.2); the universal pairing does not see the difference (Khovanov, Krushkal and Nicholson, arXiv:2312.07429v2, Theorem 5.1). The thesis of K. Müller, which we have not seen, excludes certain cases for finite test groups by a criterion on commutators, as Kaden reports (arXiv:1012.2228v1, page 2). We found no earlier source for the Theorem. The web searches of 2026-12-16 had the topic words field theories of 2-complexes, Andrews–Curtis, cocommutative and triangular Hopf algebras, finite supergroups, simple homotopy type, s-move, sliced 2-complexes.

**Status.** Proved by hand in `field-theories-of-2-complexes-see-simple-homotopy-proof`. One AI agent who had not seen it before checked it line by line: correct, with one sentence to repair. That repair and some small ones were made afterwards, and the repaired text was not read again. No human expert has read it, and it is not formalized.
