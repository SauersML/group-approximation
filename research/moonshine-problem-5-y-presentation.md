---
rg: 2
id: moonshine-problem-5-y-presentation
kind: claim
root: true
title: "OPEN: the Y-shaped presentation of the monster can be derived from its vertex algebra, including the one extra relation (Borcherds, Problems in moonshine, Problem 5)"
---

**OPEN (looked up on 2026-12-17).** We found no derivation and no text that claims one.

**In plain words.** The monster has more elements than there are atoms in the Earth. But two copies of it, together with a swap, can be described by a tiny picture: sixteen involutions, drawn as a graph with three arms, and one extra relation. The monster is also the symmetry group of a vertex algebra. Nobody has explained why these two descriptions belong together.

## The question

R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 5 (written about 2000): "Explain the connection (if any) between moonshine and the Y presentation of the monster."

**Background.** The Coxeter group of the graph `Y_555`, with one extra relation (the "spider" relation), is the bimonster, the wreath product of the monster with a group of order 2. Conway and Norton conjectured it; the proof is due to Ivanov, and Allcock's paper named below credits Ivanov and Norton.

**The form we aim at** (ours; the question itself is in words): *for the involutions that conformal vectors of central charge 1/2 define on the monster vertex algebra, or on two copies of it, the relations of the presentation, with the extra one, follow from the theory of vertex algebras alone, and the picture of 16 (or 26) nodes arises from the algebra and is not put in by hand.*

## What is known

* **Relations from conformal vectors.** M. Miyamoto, *21 involutions acting on the Moonshine module*, J. Algebra 175 (1995): a set of involutions of `V♮` that satisfies the necessary relations, as Borcherds puts it. He calls the relationship very suggestive. The proof uses the Niemeier lattice of `E_6^4`.
* **Which products can occur.** M. Miyamoto, [arXiv:math/0112031](https://arxiv.org/abs/math/0112031) (2001), finds the two possible inner products of two such vectors whose involutions generate `S_3`. By Sakuma's theorem (2007) two such vectors generate one of nine algebras and the product of the involutions has order at most 6; see `moonshine-problem-10-mckay-e8`.
* **The 26 nodes and the Leech lattice.** M. Kitazume, with M. Miyamoto, RIMS Kôkyûroku 846 (1993, in Japanese), connects the presentation and the 26 node theorem with Lorentzian lattices. Seen as an excerpt only.
* **Complex hyperbolic geometry.** The 26 nodes are the points and lines of the projective plane over the field with 3 elements. They also generate a reflection group on complex hyperbolic 13-space that comes from the complex Leech lattice: T. Basak, [arXiv:0811.0062](https://arxiv.org/abs/0811.0062). D. Allcock conjectured that the bimonster is a deck group there; what is proved is in `moonshine-problem-13-complex-hyperbolic`. This connects the presentation with the Leech lattice, but not with a vertex algebra.

**A difficulty to keep in mind.** The generators of `Y_555` lie in the bimonster and exchange the two copies of the monster. They are not involutions of `V♮` itself. A derivation has to use two copies of `V♮` or a smaller diagram.

## Attempts

None yet that reached a result.
