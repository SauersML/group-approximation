---
rg: 2
id: moonshine-problem-9-the-six-other-groups
kind: claim
root: true
title: "PARTLY OPEN: moonshine for the six sporadic groups outside the monster (Borcherds, Problems in moonshine, Problem 9); found for Ru and O'N, and for J1 as a subgroup of O'N; open for J3, J4 and Ly"
---

**PARTLY SETTLED (looked up on 2026-12-17).** For Ru and O'N there are constructions with modular forms, and J1 is a subgroup of O'N. (For Ru we found only the preprints.) For `J3`, `J4` and `Ly` we found nothing. At the central charge of the monster, 24, there is a negative answer for all but `J3`, for holomorphic vertex operator algebras; superalgebras and modules without a vertex algebra are not touched by it (December 2026, see below).

**In plain words.** Twenty of the twenty-six sporadic groups occur inside the monster, as quotients of its subgroups, and many of them share its strange link with modular forms. Six do not. Do they have a moonshine of their own?

## The question

R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 9 (written about 2000): is there anything like moonshine for the six sporadic groups not involved in the monster, the Janko groups `J1`, `J3`, `J4`, the O'Nan group `O'N`, the Lyons group `Ly` and the Rudvalis group `Ru`? And do all finite simple groups act naturally on vertex algebras? Conway and Norton had asked about these groups already in 1979.

**Why the second question needs care.** A bare action is cheap: a finite group is a group of permutations, and permutations act on a tensor power of any vertex algebra. The word "naturally" carries the question. Three precise forms, in our wording ("holomorphic" means strongly rational with only one irreducible module):

* **Form A.** *Is every finite group the full automorphism group of a holomorphic vertex operator algebra `V` with `V_1 = 0`?* (For the six groups in particular.) Then every element has a trace function with modular properties. **Yes:** see `finite-groups-as-full-symmetry-of-holomorphic-voas`. The proof uses a preprint of A. Riesen, [arXiv:2611.03611](https://arxiv.org/abs/2611.03611), not refereed as far as we know, whose argument two AI readers of this project have checked. Since the answer is the same for every finite group, this is not moonshine for the six.
* **Form B.** *Which of the six groups act non-trivially on a holomorphic vertex operator algebra of central charge 24 with `V_1 = 0`?* **None of them**, whether or not `V♮` is the only such algebra: see `six-sporadic-groups-central-charge-24`. (S. Xu, [*Ising equations and the uniqueness of the moonshine vertex operator algebra*](https://doi.org/10.5281/zenodo.25198086) (Zenodo, 14 December 2026), proposes a proof that it is the only one; we read only the abstract.) Without the condition `V_1 = 0` there is exactly one case: `J3` acts on the vertex algebra of the Niemeier lattice with roots `A17 E7`. This comes from a Lie group: `3.J3` has a representation of dimension 18, and its centre acts trivially there.
* **Form C.** *Is there a holomorphic vertex operator algebra `V` with `V_1 = 0` and central charge greater than 24, with a non-trivial action of one of the six groups `G`, such that the fixed points `V^G` contain nothing but the Virasoro algebra up to weight 4?* This excludes permutation tricks. A. Matsuo, [arXiv:math/0007169](https://arxiv.org/abs/math/0007169), calls this condition class `S^4` and proves trace formulas under it. **Open.** For extremal algebras of central charge `24k`, `k ≥ 2` (none is known), each of the six groups fixes a further vector of weight at most `4k + 12`: see `extremal-vertex-algebras-extra-fixed-vectors`. That does not reach weight 4.

## What is known

* **Rudvalis.** J. F. Duncan, *Moonshine for Rudvalis's sporadic group* I and II, [arXiv:math/0609449](https://arxiv.org/abs/math/0609449), [arXiv:math/0611355](https://arxiv.org/abs/math/0611355) (2006, revised 2008). Two self-dual vertex operator superalgebras with an enhanced conformal structure, of rank 28 and -28. The full symmetry group of the one of rank 28 is `Ru` times a cyclic group of order 7; that of the other is a cyclic cover of `Ru`. All McKay-Thompson series are computed, and the two sets together have a genus zero property.
* **O'Nan and J1.** J. F. R. Duncan, M. H. Mertens and K. Ono, *O'Nan moonshine and arithmetic*, [arXiv:1702.03516](https://arxiv.org/abs/1702.03516) (Amer. J. Math.), and *Pariah moonshine*, [arXiv:1709.08867](https://arxiv.org/abs/1709.08867) (Nature Communications 8, 2017). There is a graded infinite-dimensional module of `O'N` whose McKay-Thompson series are modular forms of weight 3/2; their coefficients involve class numbers and central values of `L`-functions, with congruences for Selmer and Tate-Shafarevich groups. `J1` is a subgroup of `O'N`. The module is shown to exist; no vertex algebra behind it is known to us.
* **J3, J4, Ly.** Nothing found, neither a module with modular forms nor a vertex algebra in the literature. Duncan, Mertens and Ono (Nature Communications 8, 2017) write about the pariah groups other than O'N and J1 that "preliminary evidence suggests that the answer to this question is positive"; we saw no evidence described there.
* **Groups of Lie type** act on vertex algebras over finite fields: R. Griess and C. H. Lam, [arXiv:1308.2270](https://arxiv.org/abs/1308.2270) (2013).

**What we read.** The abstracts; for the last three groups the result of two searches, which could have missed something.

## Attempts

Forms A and B are settled as described above, each with one AI review. What remains is the question in its proper sense: something like moonshine for the six groups, above central charge 24 or without a vertex algebra.

* **An inequality that is false.** For a bound on fixed vectors one would like `dim V_r^G ≥ dim V_r / |G|`. It fails in general, since traces can be negative. See the page `extremal-vertex-algebras-extra-fixed-vectors` for what replaces it.
* **Characters alone do not exclude `2^3` at central charge 24.** Suppose that `E = 2^3` acts on `V`, holomorphic with `c = 24` and `V_1 = 0`, and that `V` is not the moonshine module. For each involution `e` in `E` the `e`-twisted module `V(e)` has a line in weight 1/2 and nothing in weight 1. Let `s(e, f) = ±1` be the sign by which `f` in `E` acts on that line, with the actions on the `V(e)` normalised so that `SL_2(Z)` permutes the trace functions of the pairs `(e, f)`. Then `s(e, ·)` is a character of `E` with `s(e, e) = -1`, and comparing constant terms at the three cusps of `Γ(2)` gives `s(f, e) = -s(e, f)` for `e ≠ f`. These rules have a solution. Take for `E` the additive group of the field with 8 elements, write the seven involutions as the powers `x^i`, with `x^3 = x + 1`, and put `s(x^i, x^j) = 1` exactly when `j - i` is 1, 2 or 4 modulo 7. This is the Paley tournament on 7 points. So the signs give no contradiction, and the proof in `six-sporadic-groups-central-charge-24` uses the products of the algebra instead. (Nobody but the author has read the derivation of the rules. That the signs given here satisfy them was checked by a small computation.)
