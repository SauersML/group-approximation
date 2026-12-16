# Twists of symmetric groups that are not quantum permutation groups

A finite quantum group is given by a finite dimensional `C*`-algebra with a Hopf algebra structure, its algebra of
functions. A quantum permutation group is one that acts faithfully on a finite set of points. In 2006 Banica, Bichon
and Collins asked whether every finite quantum group that is obtained from a symmetric group `S_n` by twisting with a
2-cocycle is a quantum permutation group. The answer is no: for every `n ≥ 7` the twist of `S_n` by the four-group
`{1, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}` is a counterexample. This package contains a proof in Lean 4.

## What this builds on

* **The question.** Teodor Banica, Julien Bichon and Benoît Collins asked it in 2006. T. Banica asked it again in
  2026, for all finite groups in place of `S_n` (*Questions on finite quantum permutations*, 30 November 2026,
  Question 3.7).
* **Quantum permutation groups.** Shuzhou Wang defined the quantum symmetry group of `m` points (*Quantum symmetry
  groups of finite spaces*, Comm. Math. Phys. 195, 1998). The form used here, with magic matrices, is that of Banica,
  Bichon and Collins.
* **Twisting.** The twist of a Hopf algebra by a 2-cocycle is due to Yukio Doi (*Braided bialgebras and quadratic
  bialgebras*, Comm. Algebra 21, 1993), and in the dual form to Vladimir Drinfeld. Michel Enock and Leonid Vainerman
  (*Deformation of a Kac algebra by an abelian subgroup*, Comm. Math. Phys. 178, 1996) and Dmitri Nikshych
  (*K_0-rings and twisting of finite-dimensional semisimple Hopf algebras*, Comm. Algebra 26, 1998) twisted finite
  groups by abelian subgroups. Nikshych's twists of the alternating groups by a four-group are the closest relatives
  of the example here.
* **Quantum groups that are not quantum permutation groups.** Teodor Banica, Julien Bichon and Sonia Natale found the
  first finite ones (*Finite quantum groups and quantum permutation groups*, 2011, Theorem 7.4). Their examples are
  not twists of `S_n`; the one of dimension 24 is the dual of a twist of `S_4`. They also showed that the class is not
  stable under twisting, with a twist of another Hopf algebra. In December 2026 Zixuan He showed that Nikshych's Hopf
  algebras of dimension `4p²` are not quantum permutation algebras (https://doi.org/10.5281/zenodo.24802647); they are
  not twists of finite groups.
* **A statement of 1 November 2026.** *On the maximality conjecture for quantum permutation groups* (T. Banica and an
  AI system, https://doi.org/10.5281/zenodo.23858973), Section 4.1, says that a twist of `S_N` by an abelian subgroup
  can be a quantum permutation group only if the twisted algebra of functions on the `N` points is commutative. Read
  literally, this includes the twists used here. No argument is given for actions on other finite sets, and that is
  what is proved here for `n ≥ 7`. Remark 4.2 there is the case of an abelian group that is regular on all `N = n²`
  points, with a nondegenerate cocycle. For `N = 4` that twist is an ordinary group (Theorem 3.3 of the paper of 30
  November 2026).
* **The steps of the proof.** Turning an action of the twisted group back into an action of the ordinary group on a
  noncommutative algebra is the usual correspondence between a Hopf algebra and its twist. That a group of
  permutations with enough short cycles contains the alternating group goes back to Camille Jordan; the special case
  needed here has its own short proof.
* **Lean 4 and Mathlib,** with the work of all their contributors.

The works of Wang, Doi, Drinfeld, Enock and Vainerman, Nikshych and Jordan were not opened for this package; they are
credited from what is generally known and from the papers that cite them. We claim no approval by anybody cited here.

## The question

T. Banica, J. Bichon, B. Collins, *Quantum permutation groups: a survey*, [arXiv:math/0612724](https://arxiv.org/abs/math/0612724)
(2006), Section 15 ("Cocycle twists of the symmetric group"), question (2), p. 15:

> Consider a finite quantum group G obtained as a twisting of S_n. Is it true that G is a quantum permutation group?

For `n ≤ 4` the answer is yes by print: for `n ≤ 3` by Remark 7.5 of
[arXiv:1104.1400](https://arxiv.org/abs/1104.1400), for `n = 4` by the list of quantum groups that act on four points in
Section 16 of the survey. No earlier proof for larger `n` was found (searched on 16 December 2026); the closest text is
the statement of 1 November 2026 described above, for which no proof is given.

## The statement

[`TwistedSymmetricGroups/Challenge.lean`](TwistedSymmetricGroups/Challenge.lean) states the result using only Mathlib and
the definitions in that file. `main_result` has two parts:

1. It is not true that every finite quantum group whose Hopf algebra is a twist of `C(S_n)`, for some `n`, is a quantum
   permutation group.
2. For every `n ≥ 7` there is such a finite quantum group that is not a quantum permutation group.

Differences from print:

* `C(S_n)` is described and not constructed: a Hopf algebra with an algebra isomorphism to the functions on `S_n` that
  turns comultiplication, counit and antipode into the printed formulas.
* In print a quantum permutation group is a quotient of the Hopf algebra `A_s(m)` given by generators and relations. Here
  the algebra is generated by the entries of a magic matrix with the printed comultiplication and counit. This is the
  same: such entries give a surjective homomorphism of bialgebras from `A_s(m)`, and it respects the antipodes by itself.
* In the survey the quotient maps respect the star. Here they need not, so "not a quantum permutation group" is at least
  as strong as in print.
* The question does not say how the star is related to the twist. In the proof it is the star of `C(S_n)` twisted by a
  unitary cocycle.
* Nothing is said about `n = 5, 6` or about twists by other subgroups.

## The proof

`x` and `y` are two generators of the four-group and `F = (1⊗1 + x⊗1 + 1⊗y - x⊗y)/2`, so `F² = 1`.

1. **The twist** (`KleinTwist.lean`). The functions on `S_n` with the product `f ⋆ g` twisted by `F` on both sides form a
   finite quantum group. All axioms come from one injective map into functions with values in 4 × 4 matrices.
2. **Back to the ordinary group** (`Solution.lean`). A magic matrix with the printed comultiplication makes `S_n` act
   linearly on the functions on `m` points, with a twisted product rule. For the product `u ∘ v = m F(u ⊗ v)` every
   element of `S_n` is an automorphism (`Rigidity.lean`).
3. **Characters.** A character of the algebra with the product `∘` is fixed by an element other than 1 of the four-group,
   and so of each conjugate of it. A group of permutations of at least seven points that meets every conjugate of the
   four-group contains the alternating group (`DoubleTranspositions.lean`). So all even permutations fix all characters.
   Therefore each orbit of the four-group on the `m` points has one or four points.
4. **Traces.** On an orbit with four points the sum of the values is a trace for `∘`, and the even permutations fix every
   trace. A 3-cycle that commutes with the four-group must then fix the four points. The even permutations that act
   trivially on the functions on the orbit form a normal subgroup of the alternating group, so they are all of it. But `x`
   moves the points of the orbit, a contradiction.
5. **Conclusion.** The even permutations act trivially. So the entries of the magic matrix are constant on the cosets of
   the alternating group and do not generate the algebra.

## Checking it

`comparator-twisted-symmetric-groups.json` names the compared theorem. The workflow `Palomar package` builds the package,
prints the axioms of the compared theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the
commit message asks for it, runs the complete Palomar preflight. `TwistedSymmetricGroups/ModelTests.lean` tries the
definitions on known examples, among them `C(S_n)` itself, and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named
here. A separate AI agent compared the statement with the printed question. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
