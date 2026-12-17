---
rg: 2
id: moonshine-problem-1-one-piece
kind: claim
root: true
title: "OPEN: the monster vertex algebra has a construction in one piece, on which the product and the action of the monster are both visible (Borcherds, Problems in moonshine, Problem 1)"
---

**OPEN (looked up on 2026-12-17).** We found no such construction, and no proof that there is none.

**In plain words.** The largest sporadic group, the monster, is the symmetry group of an infinite-dimensional algebra. Everybody who builds this algebra glues it from several parts, and only part of the symmetry can be seen on the parts. Is there a way to write it down at once, so that the whole symmetry is there from the start?

## The question

R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 1 (written about 2000): find a natural construction of the monster vertex algebra `V♮`, as "just one piece".

He suggests to tensor with the vertex algebra of the even Lorentzian lattice `II_{1,1}`, since all Niemeier lattices become equal to `II_{25,1}` after adding `II_{1,1}`. And he names a precise question, whose answer he expects to be no:

**The naive question.** Is `V♮ ⊗ V_{II_{1,1}}` isomorphic to `V_{II_{25,1}}`?

## What is known

* **The naive question, for isomorphisms that preserve the standard conformal vectors: no.** See `monster-lorentz-vertex-algebra-not-lattice` (December 2026). The vertex algebra of `II_{25,1}` contains a copy of `sl_3` in its Lie algebra of physical states, while finite dimensional subalgebras of the monster Lie algebra have dimension at most 6.
* **Earlier, with matching Cartan subalgebras:** S. Möller and B. Rayhaun, [arXiv:2408.07117](https://arxiv.org/abs/2408.07117) (2024), end of Section 4.2 and Example 4.12: no isomorphism of conformal vertex algebras matches the natural Cartan subalgebras, which have dimensions 2 and 26. Without this condition their argument needs their Conjecture 4.4, that all Cartan subalgebras of such a tensor product are conjugate. The notion of genus behind this is due to Y. Moriwaki, [arXiv:2004.01441](https://arxiv.org/abs/2004.01441) (Math. Z., 2021). The naive question itself is not mentioned in the parts of the two papers that we read.
* **The naive question, without conformal vectors: open.** *Is there a linear bijection `V_{II_{25,1}} → V♮ ⊗ V_{II_{1,1}}` that maps `1` to `1` and preserves all products `u_n v`?* The argument above says nothing here, since the space of physical states is defined with the conformal vector. We found no answer.
* **Newer constructions, all of them by gluing:**
  * over the real numbers, with a positive definite form: M. Miyamoto, [arXiv:q-alg/9701012](https://arxiv.org/abs/q-alg/9701012) (Ann. of Math. 159, 2004);
  * by extending the algebra `(V_{EE8}^+)^3`: R. Griess and C. H. Lam, [arXiv:1103.1414](https://arxiv.org/abs/1103.1414) (2011);
  * from the Leech lattice by automorphisms of order 3, 5, 7, 13: T. Abe, C. H. Lam and H. Yamada, [arXiv:1705.09022](https://arxiv.org/abs/1705.09022) (2017);
  * from the Leech lattice by every fixed-point free automorphism without massless states: S. Carnahan, *51 constructions of the Moonshine module*, [arXiv:1707.02954](https://arxiv.org/abs/1707.02954) (2018).
* **Why the symmetry group is finite and simple**, with little group theory: S. Carnahan, [arXiv:2206.15391](https://arxiv.org/abs/2206.15391) (2022).

**What we read.** The abstracts, and Sections 1 to 5.1 of arXiv:2408.07117.

## Attempts

None yet that reached a result.
