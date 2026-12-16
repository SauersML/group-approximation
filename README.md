# A type [A₂] action whose image is not finitely presented

This package answers a question of F. Fournier-Facio, X. Wu and M. C. B. Zaremsky with a proof checked
by Lean 4.

**The question.** *Abstract twisted Brin–Thompson groups*,
[arXiv:2603.24687v2](https://arxiv.org/abs/2603.24687v2), Question 5.8, p. 27:

> Does there exist an example of a group action G ↷ S that is of type [A₂] such that G/ker(G ↷ S) is
> not finitely presented? (This is equivalent to the induced action of this quotient on S being not of
> type (A₂).)

An action of G on a non-empty set S is of type [A₂] when G is finitely presented, every point stabilizer
is finitely generated, and G has finitely many orbits on S × S. It need not be faithful.

**The answer** is yes.

## Relation to known results

The answer also follows in a few lines from two papers that are older than the question, and we have found
nobody who says so.

- M. G. Brin, *The chameleon groups of Richard J. Thompson: automorphisms and dynamics*
  ([arXiv:math/9507205](https://arxiv.org/abs/math/9507205)), Theorem 1(iv): Thompson's group F has an
  overgroup N of piecewise linear homeomorphisms of the line in which it is normal, with N/F = T × T, where T
  is Thompson's group of the circle.
- J. Belk and M. C. B. Zaremsky, *Twisted Brin–Thompson groups*
  ([arXiv:2001.04579](https://arxiv.org/abs/2001.04579)), proof of Corollary E: F acts on the dyadic rationals
  with finitely many orbits on pairs, and the stabilizers of points are products of copies of F.

Take a finitely generated subgroup Q of T × T that is not finitely presented, for example ℤ ≀ ℤ, and a free
group Φ of finite rank that maps onto Q. Lift this map to N. Then F ⋊ Φ acts with type [A₂], and its image is
an extension of Q by F, which is not finitely presented because F is finitely generated and Q is not finitely
presented. The example below is a case of this. Only AI agents have read this argument. The proof in this
package assumes neither paper; it is complete in Lean.

## The statement

[`TypeA2/Challenge.lean`](TypeA2/Challenge.lean) states the theorem
`TypeA2.exists_isTypeA2_quotient_not_isFinitelyPresented` over Mathlib alone.
[`TypeA2/ModelTests.lean`](TypeA2/ModelTests.lean) tries the definitions on small examples.

## The example

Let F be Thompson's group, acting on the positive dyadic rationals by piecewise linear maps of the
half line. This action is of type [A₂]: F has three orbits on pairs of points.

Thompson's group of the interval [0, 1] contains two elements a and t that generate a copy of the wreath
product ℤ ≀ ℤ. Repeating a and t on every interval [n, n + 1] gives two permutations of the half line that
normalize F. So the free group F₂ acts on F, and G = F ⋊ F₂ acts on the positive dyadic rationals.

- G is finitely presented, and the action is still of type [A₂], because it extends the action of F.
- An element of F agrees with an integer translation far out, and a repeated map commutes with integer
  translations. So a word in F₂ can be cancelled by an element of F only if it is trivial in ℤ ≀ ℤ.
- Hence G/ker(G ↷ S) retracts onto ℤ ≀ ℤ, which is not finitely presented (G. Baumslag, 1961). A retract
  of a finitely presented group is finitely presented, so G/ker(G ↷ S) is not.

| Files | Content |
|---|---|
| `Generators`, `BrownPresentation`, `UniformWords`, `GridAffine`, `GeometricF`, `PLMoves`, `ResidueInvariance` | F as a finitely presented group of piecewise linear maps |
| `Compact*`, `RstabIso`, `HigmanEpstein`, `GeoFStabilizer`, `HalfLineOrbits` | its stabilizers and orbits on the positive dyadic rationals |
| `FinitePresentation*`, `ProductFinitePresentation`, `SemidirectFinitePresentation`, `Extension`, `Cover`, `HalfLineCover` | finite presentation and type [A₂] for extensions |
| `PartialCommutationLamp`, `IntWreathNotFinitelyPresented` | ℤ ≀ ℤ is not finitely presented |
| `HalfLineWreath`, `HalfLineWreathEmbedding`, `HalfLineReplica` | ℤ ≀ ℤ inside F, and the repeated maps |
| `Witness`, `ActorFinitelyPresented`, `TypeA`, `ImageNotFinitelyPresented`, `Answer`, `Solution` | the example and the theorem |

## What is not claimed

- By Theorem B and Corollary 4.2 of the paper, the example gives a finitely presented
  abstract twisted Brin–Thompson group whose simple quotient is not finitely presented. This consequence is the paper's
  and is not formalized.
- Questions 5.7 and 5.9 of the paper are not treated.
- Finite presentation of groups like F, and facts about their subgroups, are known; they are proved here
  so that nothing is assumed. Several proofs follow K. S. Brown and J. Hyde and Y. Lodha
  ([arXiv:2302.04805](https://arxiv.org/abs/2302.04805)).
- The answer was first committed to this repository in September 2026. Searches of arXiv, Zenodo, papers
  citing the question, the web and the Palomar registry, repeated on 15 and 16 December 2026, found nobody
  who answers the question. No claim of priority is made.

## Checking it

`comparator-type-a2.json` names the compared theorem. The workflow `Palomar package` builds the package,
prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when
the commit message asks for it, runs the complete Palomar preflight.

## How it was made

The mathematical argument was found by Astra, an AI system, using a custom proof tool. Claude
(Anthropic) wrote the Lean development and all text. Another AI agent compared the statement with the
paper. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
