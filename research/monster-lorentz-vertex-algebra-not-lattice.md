---
rg: 2
id: monster-lorentz-vertex-algebra-not-lattice
kind: claim
title: "The monster vertex algebra tensored with that of II_{1,1} is not isomorphic, as a conformal vertex algebra, to the vertex algebra of II_{25,1}"
---

**In plain words.** After adding a plane, all Niemeier lattices become one and the same lattice. Borcherds asked, as the most naive version of a
question, whether the algebra with the monster symmetry likewise becomes the plain algebra of that lattice; he thought it rather unlikely, but knew of
no disproof. It does not, if the isomorphism must also match the standard conformal vectors (the full Virasoro action, not only the energy L_0): inside
the lattice algebra sits a copy of the 8-dimensional algebra sl_3, and the monster Lie algebra has no finite dimensional subalgebra of dimension more than 6.

**Question.** R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf) (about 2000), Problem 1, last paragraph.
See `moonshine-problem-1-one-piece`.

## Statement
Let X1 = V-natural x V_{II_1,1} and X2 = V_{II_25,1}, over C, with their standard conformal
vectors of central charge 26. There is no isomorphism X2 -> X1 of conformal vertex algebras.

## Relation to earlier work
- S. Möller and B. Rayhaun, [arXiv:2408.07117](https://arxiv.org/abs/2408.07117) (2024), end of 4.2 and Example 4.12, exclude isomorphisms
  that also match chosen Cartan subalgebras. Their Conjecture 4.4 (conjugacy of Cartan
  subalgebras) would remove that condition. The proof above does not need it.
- That the two algebras have different Lie algebras of physical states, of ranks 2 and 26, is
  well known. We found no earlier text that draws the conclusion for this question.

## What stays open
The same question for isomorphisms of vertex algebras that need not preserve the conformal vector. Problem 1 itself, a construction of `V♮` in one
piece, is not touched by this.

Proof: page monster-lorentz-vertex-algebra-not-lattice-proof.
