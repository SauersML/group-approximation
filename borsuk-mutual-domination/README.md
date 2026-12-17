# Two finite polyhedra that dominate each other and are not homotopy equivalent

**The question.** A space `X` *dominates* a space `Y` if `Y` is a retract of `X` up to homotopy: there are maps `Y → X → Y` whose
composite can be deformed to the identity. If each of two spaces dominates the other, are they the same up to homotopy? K. Borsuk
asked this in 1967, in *Theory of Retracts* (Chapter IX, Problem (12.7)). D. Kołodziejczyk quotes it in 2018
([Topology Appl. 241, 50–61](https://doi.org/10.1016/j.topol.2018.02.016), p. 51) as

> "Is it true that two ANR's homotopy dominating each other have the same homotopy type?"

ANRs, the absolute neighbourhood retracts, are a large class of spaces that contains all finite polyhedra; by a theorem of J. West
(1975) every compact ANR is homotopy equivalent to one, so for polyhedra the question is the same. Borsuk himself repeats it for
polyhedra in 1980, with J. Dydak ("remains open", *What is the theory of shape?*, Bull. Austral. Math. Soc. 22, p. 168), and J. Dydak,
A. Kadlof and S. Nowak state it for a wider class in their problem list of 1981.

Next to it stands a question posed by M. Moron, published by J. M. Sanjurjo in *Open Problems in Topology II* (edited by E. Pearl,
2007) as Problem 1436:

> "Is there a polyhedron P dominating a sequence of polyhedra {P_i} where P_i homotopy dominates P_{i+1}, but P_i and P_{i+1}
> have different homotopy types, for every i ∈ N?"

**The answers.** No to Borsuk's question, already for finite polyhedra, and yes to Moron's.

**Why it is interesting.** For sets there is the theorem of Cantor and Bernstein: if each of two sets fits into the other, they have
the same size. Borsuk asks for the same in topology, where "fits into" means "is a retract up to homotopy". It holds for closed
manifolds and for many kinds of fundamental groups. It fails in general, as W. T. Gowers showed in 1996 for Banach spaces and their
complemented subspaces.

## What is proved

Nothing is assumed: no published theorem stands as a hypothesis.

1. **`exists_polyhedra_pair`.** There are two finite connected polyhedra that dominate each other and are not homotopy equivalent.
2. **`borsukQuestion_no`.** So two compact ANRs that dominate each other need not have the same homotopy type.
3. **`exists_moron_sequence`.** There are a finite polyhedron `P` and finite polyhedra `Q 0, Q 1, Q 2, …`, all connected, such that `P`
   dominates every `Q i`, and `Q i` dominates `Q (i+1)`, but the two are not homotopy equivalent, for every `i`.

## The idea

There is a finitely presented group `G ≠ 1` with `G ≅ G × G`. Such a group can swallow a copy of itself. From it we build a group that
swallows `G` in two places at once. Let `U` be the semidirect product `(G ∗ ℤ) ⋊ G`, where the second `G` acts on the first one by
conjugation and fixes `ℤ`.

1. **Two groups.** `U` is a retract of `U × G`; forget the factor. For the other direction write `U` with `G × G` in place of `G`, in both
   positions. Now remove the second factor in the free product only. The second factor below then has nothing left to act on, and it
   splits off as a direct factor. So `U × G` is a retract of `U`.
2. **They differ.** If two normal subgroups of `U` commute with each other, one of them is abelian; this follows from reduced words in
   the free product `G ∗ ℤ`. So `U` is not a product of two groups that are not abelian, and `U` is not isomorphic to `U × G`.
3. **From groups to spaces.** Both groups have finite presentations, and so finite complexes of dimension 2. A retraction of groups gives
   a domination of complexes once enough spheres are added to the larger one. For both directions at once the numbers of spheres must
   fit, and here homology enters. `G` is a Steinberg group, and its first two homology groups vanish. So the same numbers of spheres
   serve both directions.
4. **From complexes to polyhedra.** The complexes are homotopy equivalent to finite simplicial complexes in `ℝⁿ`, and a finite
   polyhedron is a compact ANR.

## What others can use

- **`dominates_killPres`.** Let `A` be a finite presentation, and add letters `h_i` whose relators present a perfect group with trivial
  second homology. Let the `h_i` commute with finitely many given words. Then the new complex dominates the complex of `A`, once explicit
  numbers of spheres are added to both.
- **`mulEquiv_of_homotopyEquiv`.** If the complexes of two finite presentations are homotopy equivalent, then the two groups are
  isomorphic. The proof does not compute a fundamental group.
- **`isCompactANR_space`.** The space of a finite simplicial complex in a normed space is a compact ANR, by one explicit formula.

## What this builds on

- **The way through groups** was proposed by R. Komendarczyk, S. Kwasik and W. Rosicki in 2014
  ([arXiv:1410.5465](https://arxiv.org/abs/1410.5465), Question 3.1). They ask for two finitely presented groups that are retracts of
  each other and not isomorphic. If both also have finite classifying spaces, these spaces answer Borsuk's question. The groups here have
  none, and step 3 takes the place of this condition.
- **Such a pair of groups was known before,** and the groups here are a third pair. UlteriorAI gave one on 30 November 2026 on
  Left to Solve ([160971](https://github.com/lefttosolve2/open-math-agents/pull/160971)), with two steps taken from published theorems.
  shubhamphal gave another one with a complete Lean proof on 8 December
  ([227438](https://github.com/lefttosolve2/open-math-agents/pull/227438)). M. Ramana had asked for one on MathOverflow in 2017.
- **When the answer is yes.** For closed manifolds: I. Berstein and T. Ganea (1959). For dimension 2 D. Kołodziejczyk showed in 2016 and
  2018 that a condition on the fundamental group is enough. Without compactness the answer "no" is due to T. E. Stewart (1958), as
  reported in arXiv:1410.5465.
- **The group `G`.** The first finitely presented group `G ≅ G × G ≠ 1` that we know is due to W. Ji and J. Yang (14 December 2026,
  [doi:10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080)). The one used here is another one. Finitely generated
  ones are due to J. M. Tyrer Jones (1974) and D. Meier (1982), and R. Hirshon and D. Meier (1992) called the finitely presented case
  open. The step from a ring isomorphic to its square to such a group appeared before us in I. Chifan, D. Drimbe and A. Ioana
  ([3 December 2026](https://arxiv.org/abs/2612.06551)).
- **Groups that are proper retracts of themselves.** Both groups of such a pair have this property. D. Kołodziejczyk asked in 2014 for a
  finitely presented one ([arXiv:1411.1032](https://arxiv.org/abs/1411.1032), Problem 2). bufoproover gave one before us, in a Lean
  proof of [5 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/195952).
- **The tools:** free products and reduced words; Hopf's formula for the second homology of a group; Steinberg groups after M. Kervaire
  and R. Steinberg, and their finite presentations after S. Krstić and J. McCool (1999); Tietze's moves between presentations; J. H. C.
  Whitehead's idea to add spheres until two complexes agree; spaces of step functions, as in S. Hartman and
  J. Mycielski (1958); and, for finite unions of convex sets, a form of the nerve theorem of
  K. Borsuk, J. Leray and A. Weil.
- **What is added here:** the group `U`, the step from groups to spaces without finite classifying spaces, and the formal proof. No
  earlier answer to either question was found. MathSciNet and Google Scholar were not searched, MathOverflow and zbMATH only in part.

Borsuk's book, the lists of 1981 and 2007 and the papers of West, Stewart, Berstein and Ganea, Gowers, Tyrer Jones, Meier (1982), Krstić
and McCool, and Hartman and Mycielski were not opened; they are cited after papers that quote them. We claim no approval by anybody cited here.

## Scope

The theorem does not say in which dimension the polyhedra live. Theorem 3 follows from theorem 1: two polyhedra take turns, so the
sequence in the proof has two homotopy types and not infinitely many. Problem 4 of the paper of 2018, on arbitrarily long chains of
dominations that cannot be reversed, is not answered here.

## How it was made

AI agents, directed by Sauers, found and formalized the proof and wrote all text. The AI systems used are not named here.
No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
