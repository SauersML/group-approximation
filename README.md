# A group in the class of Monod and Shalom that is not acylindrically hyperbolic

N. Monod and Y. Shalom introduced a class of countable groups, `C_reg`, as a cohomological form of
negative curvature: `G` is in `C_reg` if its second bounded cohomology with coefficients in the regular
representation, `H²_b(G; ℓ²(G))`, is not zero. Every countable acylindrically hyperbolic group is in
`C_reg` (U. Hamenstädt; M. Hull and D. Osin; M. Bestvina, K. Bromberg and K. Fujiwara). I. Belegradek
asked whether the converse holds. This package proves in Lean that it does not: there is a countable
group in `C_reg` that is not acylindrically hyperbolic. The group is not finitely generated.

## The question

I. Belegradek, *Topology of open nonpositively curved manifolds*,
[arXiv:1306.1256v3](https://arxiv.org/abs/1306.1256v3), section "Monod-Shalom's class and rank one
elements", Question 8.2, page 16:

> Is every group in `C_reg` acylindrically hyperbolic?

The class is defined there for countable groups.

**What was known.**

- E. Breuillard, M. Kalantar, M. Kennedy and N. Ozawa, *C\*-simplicity and the unique trace property for
  discrete groups*, [arXiv:1410.2518](https://arxiv.org/abs/1410.2518), page 22, write: "The classes
  `C_reg` and `D_reg` both properly contain the class of acylindrically hyperbolic groups". They give no
  example and no reference for this sentence. For `C_reg` we found no source. So the answer may have been
  known to experts; what is offered here is an example with a proof.
- A. Minasyan and D. Osin, *Acylindrical hyperbolicity of groups acting on trees*,
  [arXiv:1310.6289](https://arxiv.org/abs/1310.6289), ask a related question for finitely presented
  groups. This package says nothing about it.
- The main step, the extension of bounded cocycles over a tree, is known for trivial real coefficients
  and finite graphs of groups with amenable edge groups: M. Bucher, M. Burger, R. Frigerio, A. Iozzi,
  C. Pagliantini and M. B. Pozzetti, [arXiv:1305.2612](https://arxiv.org/abs/1305.2612). The proof here
  follows their idea, with coefficients in a Hilbert space.

No earlier answer was found in a search on 16 December 2026. It was a web search, together with the
titles of the papers that cite Belegradek, Minasyan and Osin, and Bucher et al. The papers of Hamenstädt,
of Hull and Osin, and of Bestvina, Bromberg and Fujiwara were not opened, and MathSciNet was not used.

## The statement

[`BelegradekQuestion82/Challenge.lean`](BelegradekQuestion82/Challenge.lean) states the result using only
Mathlib and the definitions in that file. The theorem says: there is a group `G` such that

1. `G` is countable and `H²_b(G; ℓ²(G)) ≠ 0` for the real Hilbert space `ℓ²(G)`,
2. the same holds for the complex Hilbert space `ℓ²(G)`,
3. `G` is not acylindrically hyperbolic.

How this differs from the printed question:

- The question does not say whether `ℓ²(G)` is real or complex. One group works for both.
- `H²_b ≠ 0` is written out: some bounded 2-cocycle is not the coboundary of a bounded 1-cochain.
- "Gromov hyperbolic space" means a geodesic metric space with Gromov's inequality for products.
  Belegradek's text does not fix a definition; Osin's papers, on which it relies, use geodesic spaces.
- The hyperbolic spaces are taken in the universe of the group. By a theorem of Osin
  ([arXiv:1304.1246](https://arxiv.org/abs/1304.1246), Theorem 1.2) a Cayley graph of the group can be
  used, so nothing is lost. That theorem is not proved here.
- The group is not finitely generated. The theorem does not say so, and for finitely generated groups
  the question stays open as far as we know.

## The proof

No published theorem is assumed. The steps, with their files:

1. **Cocycles extend over trees** (`Extension.lean`, `WeakLimit.lean`). Let a group act on a tree, and let
   the stabilizers of the edges at a vertex be cyclic. Then a bounded alternating 2-cocycle of the vertex
   group, with values in a Hilbert space on which the whole group acts, extends to the whole group with
   the same bound. One looks at a triple from each vertex: if the first steps to the three points are
   different, one evaluates the cocycle there, averaged over the edge groups. At most one vertex counts.
   A weak limit of the averages is the extension.
2. **The tree of an HNN extension** (`HNNTree.lean`). The first steps are read off reduced words, by
   Britton's lemma.
3. **A tower** (`Tower.lean`). Every countable group embeds into a countable group in which every element
   has finite order or is conjugate to its square: for each element `x` of infinite order one adds a
   letter `t` with `t x t⁻¹ = x²`, and repeats this infinitely often. By step 1 cocycles extend to the
   union, because the bound never grows.
4. **The start** (`Solution.lean`). Take `C * ⟨t⟩` with `C` of order three, and let `G` be the group
   of step 3. The orientation of triples in `ℤ/3`, times a vector of `ℓ²(G)` that is fixed by `C`, is a
   bounded cocycle of `C`. Extend it to `C * ⟨t⟩` and to `G`.
5. **It is not a coboundary** (`Nontrivial.lean`, `Regular.lean`). If it were, one would obtain a bounded
   function that is a sum of many almost orthogonal translates of one non-zero vector along words
   `a t^{n₁} a t^{n₂} …`. This uses that the matrix coefficients of the regular representation tend to
   zero.
6. **`G` is not acylindrically hyperbolic** (`Acylindrical.lean`). If `g` has finite order or is conjugate
   to its square, then the distance from `x` to `gⁿ x` does not grow linearly. An acylindrical action on a
   hyperbolic space in which all elements are like this has bounded orbits, or the group is finite. In
   both cases the limit set is empty. This is a part of Osin's classification of acylindrical actions,
   with a direct proof.

The first version of the argument is on
[a page of the main branch](https://github.com/SauersML/group-approximation/blob/main/research/monod-shalom-group-without-loxodromics.md).
It has two other groups: a torsion-free simple group in which all non-trivial elements are conjugate, and
the free `ℚ`-group of rank 2. The group in Lean is a variant that needs less theory. It has elements of
order three, and nothing is claimed about its simplicity.

## Checking it

`comparator-belegradek-question-8-2.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the commit message asks for it, runs the
complete Palomar preflight. `BelegradekQuestion82/ModelTests.lean` tries every definition on
known examples and is not part of the statement. One test is not in this package, because it is too long:
a group that *is* acylindrically hyperbolic. For the free group of rank two this is proved, for the same
definitions, on the main branch, as `isAcylindricallyHyperbolic_freeGroup` in
`GroupApproximation/MonodShalom/Comparison.lean`.

## How it was made

The maintainer of this repository directed the work. Claude agents (Anthropic), run in Claude Code, found
the argument, wrote the page, the Lean files and this text. Two other Claude agents read the written proof
on the page and found no error in it; that proof is not word for word the one in Lean. Another Claude agent
compared the Lean statement with the printed question and found it faithful. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
