---
rg: 2
id: moonshine-problem-9-the-six-other-groups
kind: claim
root: true
title: "PARTLY OPEN: moonshine for the six sporadic groups outside the monster (Borcherds, Problems in moonshine, Problem 9); found for Ru and O'N, and for J1 as a subgroup of O'N; open for J3, J4 and Ly"
---

**PARTLY SETTLED (looked up on 2026-12-17).** For Ru and O'N there are constructions with modular forms, and J1 is a subgroup of O'N. (For Ru we found only the preprints.) For `J3`, `J4` and `Ly` we found nothing.

**In plain words.** Twenty of the twenty-six sporadic groups live inside the monster and share its strange link with modular forms. Six do not. Do they have a moonshine of their own?

## The question

R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 9 (written about 2000): is there anything like moonshine for the six sporadic groups not involved in the monster, the Janko groups `J1`, `J3`, `J4`, the O'Nan group `O'N`, the Lyons group `Ly` and the Rudvalis group `Ru`? And do all finite simple groups act naturally on vertex algebras? Conway and Norton had asked about these groups already in 1979.

**Why the second question needs care.** A bare action is cheap: a finite group is a group of permutations, and permutations act on a tensor power of any vertex algebra. The word "naturally" carries the question. Three precise forms, in our wording ("holomorphic" means strongly rational with only one irreducible module):

* **Form A.** *Is every finite group the full automorphism group of a holomorphic vertex operator algebra `V` with `V_1 = 0`?* (For the six groups in particular.) Then every element has a trace function with modular properties.
* **Form B.** *Which of the six groups act non-trivially on a holomorphic vertex operator algebra of central charge 24 with `V_1 = 0`?* If `V♮` is the only one, as conjectured, the answer is none. Without the condition `V_1 = 0` there is a cheap example that comes from a Lie group: `3.J3` has a representation of dimension 18, and through it `J3` acts on the vertex algebra of the Niemeier lattice with roots `A17 E7`, because the centre of order 3 acts trivially there.
* **Form C.** *Is there a holomorphic vertex operator algebra `V` with `V_1 = 0` and central charge greater than 24, with a non-trivial action of one of the six groups `G`, such that the fixed points `V^G` contain nothing but the Virasoro algebra up to weight 4?* This excludes permutation tricks. A. Matsuo, [arXiv:math/0007169](https://arxiv.org/abs/math/0007169), calls this condition class `S^4` and proves trace formulas under it.

## What is known

* **Rudvalis.** J. F. Duncan, *Moonshine for Rudvalis's sporadic group* I and II, [arXiv:math/0609449](https://arxiv.org/abs/math/0609449), [arXiv:math/0611355](https://arxiv.org/abs/math/0611355) (2006, revised 2008). Two self-dual vertex operator superalgebras with an enhanced conformal structure, of rank 28 and -28. The full symmetry group of the one of rank 28 is `Ru` times a cyclic group of order 7; that of the other is a cyclic cover of `Ru`. All McKay-Thompson series are computed, and the two sets together have a genus zero property.
* **O'Nan and J1.** J. F. R. Duncan, M. H. Mertens and K. Ono, *O'Nan moonshine and arithmetic*, [arXiv:1702.03516](https://arxiv.org/abs/1702.03516) (Amer. J. Math.), and *Pariah moonshine*, [arXiv:1709.08867](https://arxiv.org/abs/1709.08867) (Nature Communications 8, 2017). There is a graded infinite-dimensional module of `O'N` whose McKay-Thompson series are modular forms of weight 3/2; their coefficients involve class numbers and central values of `L`-functions, with congruences for Selmer and Tate-Shafarevich groups. `J1` is a subgroup of `O'N`. The module is shown to exist; no vertex algebra behind it is known to us.
* **J3, J4, Ly.** Nothing found, neither a module with modular forms nor a vertex algebra in the literature.
* **Groups of Lie type** act on vertex algebras over finite fields: R. Griess and C. H. Lam, [arXiv:1308.2270](https://arxiv.org/abs/1308.2270) (2013).

**What we read.** The abstracts; for the last three groups the result of two searches, which could have missed something.

## Attempts

Work on Forms A and B is in progress. There is no reviewed result yet.
