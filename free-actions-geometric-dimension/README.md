# Do all free actions of a group have the same geometric dimension?

Let a countable group act freely on a probability space and preserve the measure. The *geometric dimension* of the action is the least
dimension of a measurable family of contractible simplicial complexes on its orbits, on which the orbit relation acts. D. Gaboriau asked
in 2002 (*Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHÉS 95, page 98):

> Question. — Toutes les actions libres d'un groupe produisent-elles des relations de même dimension géométrique ?

(Do all free actions of a group produce relations of the same geometric dimension?)

**The answer is no.** There is a finitely presented group with one free action of dimension 1, while its Bernoulli shift (independent
random labels on the elements of the group, moved by the group), also free, has dimension more than 1.

The question was still open in later work: D. Gaboriau and R. Tucker-Drob ([arXiv:1509.00247](https://arxiv.org/abs/1509.00247),
Section 4) write "It is unknown whether there are groups admitting free p.m.p. actions with different geometric dimensions", and
C. T. Conley, D. Gaboriau, A. S. Marks and R. D. Tucker-Drob ([arXiv:2104.07431](https://arxiv.org/abs/2104.07431), version 3, page 5)
write that "not a single group is known with two free p.m.p. actions having different geometric dimensions". For the *approximate*
dimension it was known that it can depend on the action (D. Gaboriau, [arXiv:1009.0132](https://arxiv.org/abs/1009.0132), after
Theorem 7.3).

## Why it is true

An action has dimension at most 1 exactly if it is *treeable*: one can draw edges between points of the same orbit, measurably, so that
every orbit becomes a tree. There is a finitely presented group with a treeable free action whose Bernoulli shift is not treeable; this
answers Gaboriau's Question VI.2 of 2000 and is proved in the package
[treeable-not-strongly-treeable](https://github.com/SauersML/group-approximation/tree/76fd2a01ec862a7d4ef43b2c2499913b2cbb8296/treeable-not-strongly-treeable). The first action therefore has dimension 1
(the group is infinite, so it is not 0), and the shift has dimension more than 1.

## The theorems

All names are in the namespace `FreeActionsGeometricDimension`.

* `geometric_dimension_depends_on_action`: there is a finitely presented group with a free action on a standard probability space of
  geometric dimension 1, while its Bernoulli shift on [0,1]^Γ, also free, has geometric dimension more than 1.
* `geometricDimensionLE_one_iff`: an action of a countable group has dimension at most 1 exactly if it is treeable. Gaboriau states this
  on page 119 of the paper.
* `finite_of_geometricDimensionLE_zero`: a free action of dimension 0 exists only for finite groups.

Nothing from the literature is assumed: the theorems of others that the proofs use are proved in Lean as well.

## How the definition is read, and what is not formalized

* In the paper (Definition 2.6) a complex over the relation is a measurable field of simplicial complexes on which the relation acts,
  discretely on the vertices. By Lemma 2.8 every such complex embeds in a universal one, whose vertices over a point x are the pairs
  (y, i) with y in the orbit of x and i a natural number. In Lean a complex is **by definition** a part of the universal one.
  **Lemma 2.8 is not formalized.** It is needed to read the lower bound (the shift has dimension more than 1) as a statement about all
  complexes over the relation; the upper bound 1 does not need it.
* Here the complex over almost every point is contractible, and the dimension bounds all simplices. In the paper simplices that are too
  large lie over a null set and can be removed, so the least dimension is the same.
* The theorem gives no value for the dimension of the shift. That it is exactly 2 is argued on paper only, on the research page
  [torsion-free hyperbolic treeable group](https://github.com/SauersML/group-approximation/blob/main/research/torsion-free-hyperbolic-treeable-not-strongly-treeable.md),
  and is not formalized. That page also treats a torsion-free hyperbolic group; the group in Lean is a different one, with torsion.

## The proof

1. `GraphRealization.lean`: a simplicial complex of dimension at most 1 is contractible exactly if its graph is a tree.
2. `DimensionOne.lean`: trees whose vertices are some of the pairs (y, i) give a treeing of the action.
3. `Dimension.lean`: hence dimension at most 1 is the same as treeable, and dimension 0 forces the group to be finite.
4. `TreeableShift.lean` and the files it imports: the group, its treeable free action, and the lower bound for the cost of its Bernoulli
   shift. The method of the lower bound is that of the preprint [*A group without fixed price*](https://github.com/openai/math)
   (OpenAI, October 2026).

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems used
are not named here. Released under the [Apache License 2.0](LICENSE).
