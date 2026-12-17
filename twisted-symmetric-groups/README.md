# A finite quantum group that acts on finite sets only trivially

## The question

In 2006 Teodor Banica, Julien Bichon and Benoît Collins asked in *Quantum permutation groups: a survey*
([arXiv:math/0612724](https://arxiv.org/abs/math/0612724), Section 15, question (2)):

> Consider a finite quantum group G obtained as a twisting of S_n. Is it true that G is a quantum permutation group?

A finite quantum group is given by a finite dimensional `C*`-algebra with a Hopf algebra structure, its algebra of
functions. It is a quantum permutation group if it acts faithfully on a finite set of points. A twisting changes the
product of the algebra of functions by a 2-cocycle and keeps the coproduct.

## The answer

No. Twisted alternating groups `A_n`, `n ≥ 7`, are finite quantum groups whose only action on a finite set is the trivial
one, which fixes every point. The answer no was stated earlier, in one sentence and without a proof, in a paper of 1 November
2026 (see "What this builds on"). Here it is proved.

That every action is trivial, and not just that none is faithful, follows from the plain no by a known fact. A twist keeps
the coalgebra and the tensor category, so an action of a twist of `G` is faithful or comes from a twist of a proper quotient of
`G` (Nichols and Richmond, 1996, and Nikshych, 1998, through the Grothendieck ring; see César Galindo and Sonia Natale,
[arXiv:math/0608734](https://arxiv.org/abs/math/0608734), Section 2.2). For `n ≥ 5` the only proper quotients are the trivial
group for `A_n`, and the trivial group and `S_n / A_n` for `S_n`.

Every finite group acts faithfully on a finite set, for example on itself. So this is a phenomenon of quantum groups alone,
and it appears after a small change of a familiar group. The survey points out the opposite surprise for a small `n`: a twist
of `A_5` acts faithfully on four points, which `A_5` itself cannot do. From `n = 7` on the twisted `A_n` acts only trivially.

## The theorems

Let `n ≥ 7`, and twist by the four-group `{1, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}`.

1. **Twisted alternating groups act trivially.** The twist of `A_n` is a finite quantum group, and in every action on a
   finite set every point is fixed. In Lean: `twisted_alternatingGroup_acts_trivially`.
2. **Twisted symmetric groups act through the sign.** The twist of `S_n` is a finite quantum group, and every action on a
   finite set comes from the group `S_n / A_n` of order two. In particular it is not a quantum permutation group. In
   Lean: `twisted_symmetricGroup_acts_through_sign`.
3. **The answer to the question is no.** In Lean: `not_banicaBichonCollinsQuestion`.

The Lean statements say that some twist has these properties; the proof uses the one by this four-group.

An action on `m` points is given by its coefficients, a magic matrix `(u i j)` of size `m` in the algebra of functions with
`Δ(u i j) = ∑ u i k ⊗ u k j` and `ε(u i j) = δ i j`. This is the same as a homomorphism of Hopf algebras from `A_s(m)`, the
algebra of functions on the quantum group of all permutations of `m` points.

## The proof

The idea is to undo the twist. An action of the twisted group on a commutative algebra, the functions on the points, becomes
an action of the ordinary group on an algebra that is no longer commutative. Ordinary group theory then shows that this
algebra leaves no room for the even permutations to move anything.

Let `x` and `y` be two generators of the four-group and `F = (1⊗1 + x⊗1 + 1⊗y - x⊗y)/2`, so `F² = 1`.

1. **Untwist.** The coefficients of an action make the ordinary group act linearly on the functions on the `m` points, with a
   product rule that is twisted by `F`. For the new product `u ∘ v = m F(u ⊗ v)` every group element is an automorphism.
2. **Characters.** Functions with different signs under `x` and `y` anticommute for `∘`. So a character of the new algebra
   is fixed by one of `x`, `y`, `xy`, and by a nontrivial element of every conjugate of the four-group.
3. **Seven points.** A group of permutations of at least seven points that contains a double transposition on every set of four
   points contains a 3-cycle, and then all even permutations. So the even permutations fix every character. It follows
   that each orbit of the four-group on the `m` points has one or four points.
4. **Traces.** On an orbit with four points the sum of the values is a trace for `∘`, and the even permutations fix every
   trace. A 3-cycle that commutes with the four-group must fix the four points. The even permutations that act trivially
   on the functions on this orbit form a normal subgroup of `A_n`, so they are all of `A_n`. But `x` moves the four points, a
   contradiction.
5. **Conclusion.** The four-group acts trivially, and so does its normal closure `A_n`.

The argument is short and uses standard tools. Known classifications can also be used to study the actions of a twist on
finite sets: Viktor Ostrik's of module categories ([arXiv:math/0202130](https://arxiv.org/abs/math/0202130), Section 3) and
the description of twisted algebras by double cosets of Pavel Etingof and Shlomo Gelaki
([arXiv:math/9812118](https://arxiv.org/abs/math/9812118)). Sébastien Palcoux works in this way
for five points. The proof of Theorem 9.9 of that paper (see "What this builds on") notes, for the four-group used here, that
the twisted functions on an orbit of four points are the 2 x 2 matrices; this is the algebra of step 4.

## What this builds on

* **The question** is due to Banica, Bichon and Collins (2006). Banica asked it again in 2026 for all finite groups in place
  of `S_n` (*Questions on finite quantum permutations*, [Question 3.7](https://doi.org/10.5281/zenodo.24695157)). The
  twists used here answer this too, with no.
* **Quantum permutation groups** were defined by Shuzhou Wang (*Quantum symmetry groups of finite spaces*, Comm. Math. Phys.
  195, 1998). The form with magic matrices is that of the survey.
* **Twisting** by a 2-cocycle is due to Yukio Doi (1993), and in the dual form to Vladimir Drinfeld. M. V. Movshev
  (*Twisting in group algebras of finite groups*, Funct. Anal. Appl. 27, 1993), Michel Enock and Leonid Vainerman (1996) and
  Dmitri Nikshych (*K_0-rings and twisting of finite-dimensional semisimple Hopf algebras*, Comm. Algebra 26, 1998) twisted
  finite groups by abelian subgroups. The twist of `A_n` used here is Nikshych's. Juan Cuadra and Ehud Meir
  ([arXiv:1804.01121](https://arxiv.org/abs/1804.01121), J. London Math. Soc. 100, 2019, Theorem 3.3 and Remark 3.4) studied
  the same twists of `A_n` and `S_n` for another question, Hopf orders over number rings.
* **The first finite quantum groups that are not quantum permutation groups** were found by Banica, Bichon and Sonia Natale
  ([arXiv:1104.1400](https://arxiv.org/abs/1104.1400), 2011, Theorem 7.4). They are not twists of `S_n`; the one of dimension 24
  is the dual of a twist of `S_4`. The same paper shows that a twist of a quantum permutation group need not be a quantum
  permutation group (Remark 7.8 and Corollary 7.9). What is twisted there is the dual of the Drinfeld double of `S_4` or
  `S_5`, not an ordinary group. In 2026 Zixuan He found
  [further ones](https://doi.org/10.5281/zenodo.24802647), which are not twists of groups.
* **A statement of November 2026.** *On the maximality conjecture for quantum permutation groups*
  ([zenodo.23858973](https://doi.org/10.5281/zenodo.23858973), 1 November 2026), Section 4.1, p. 17, takes the twist `S_N^σ` of
  `S_N` by any abelian subgroup and the functions on the `N` points with the twisted product, and says: "For `S_N^σ` to be a
  quantum permutation group, this algebra must be commutative." For the twists used here it is not commutative, so this
  sentence gives the answer no. It is stated there without proof; we did not find a proof there for general finite sets.
* **Twists that do act.** Julien Bichon (*Quelques nouvelles déformations du groupe symétrique*, C. R. Acad. Sci. Paris 330,
  2000) twisted symmetric groups by subgroups generated by disjoint transpositions; these twists act faithfully on the same
  points (survey, Theorem 15.1). The twist of `A_5` is in the survey, Section 16, and in Banica and Bichon, *Quantum groups
  acting on 4 points* ([arXiv:math/0703118](https://arxiv.org/abs/math/0703118), Lemma 6.4). A condition under which a twist
  acts is Proposition 8.1 of Banica, Bichon and Natale. Sébastien Palcoux shows
  ([*Permutation algebras in fusion categories and weak group-theoreticity*](https://hexagonmath.org/pdf/2612.00061v2), 2026,
  Section 2.2) that a twist of a group of permutations of `n` points is a quantum permutation group if the twisted algebra of
  functions on these points is commutative. For the other four-group, generated by `(1 2)` and `(3 4)`, this holds for every
  `n ≥ 4`.
* **Moving actions through a twist** is known in general: An De Rijdt and Nikolas Vander Vennet
  ([arXiv:math/0611175](https://arxiv.org/abs/math/0611175), Ann. Inst. Fourier 60, 2010) proved that the actions of
  monoidally equivalent compact quantum groups on unital `C*`-algebras correspond to each other in a natural bijection. For
  twists see also Banica, Bichon and Stephen Curran ([arXiv:1002.3146](https://arxiv.org/abs/1002.3146), Theorem 1.3) and
  Theorem 8.3 of Banica, Bichon and Natale. Proposition 3.6 of *Questions on finite quantum permutations* uses it for actions
  on few points.
* **Permutation groups.** That a group of permutations with short cycles contains `A_n` goes back to Camille Jordan.

We found no earlier proof of the theorems. The works of Wang, Doi, Drinfeld, Movshev, Enock and Vainerman, Nichols and
Richmond, Nikshych, Bichon (2000) and Jordan were not opened; they are credited from the papers that cite them. Of De Rijdt
and Vander Vennet only the abstract and the introduction were read, and of He only the summary. We claim no approval by
anybody cited here.

## What can be reused

* **Rigidity**, `TwistedAction.eq_one`. Let `G` be a group of permutations of a finite set with at least seven points that
  contains all even permutations, and let `K` be the four-group on four of the points. For every finite set `X` and every
  `W : TwistedAction K X`, an action of the twisted group written as a representation of `G` on the functions on `X`, each even
  permutation `g` has `W.V g = 1`.
* **The twist by a four-group**, `KleinTwist`. For every finite group `G` and commuting `x, y` in `G` with `x² = y² = 1`, the
  functions on `G` with the twisted product are a finite quantum group (`KleinTwist.isFiniteQuantumGroup`) and a twist of the
  algebra of functions on `G` (`KleinTwist.isTwistOf`).
* **Permutation groups**, `MeetsConjugates.alternatingGroup_le`. A group of permutations of a finite set with at least seven
  points that contains, for every conjugate of the four-group, one of its three double transpositions contains all even
  permutations.

## Scope

The theorems are about `n ≥ 7` and one twist of each group. Some lower bound on `n` is needed: the twist of `A_5` acts
faithfully on four points, and this twist of `S_4` is an ordinary group (Palcoux, Section 2.2). The twists of `S_5`, `A_6` and
`S_6` are not treated.

## How it was made

AI agents, directed by Sauers, found the argument, formalized it in Lean 4 with Mathlib, and wrote this text. No human expert has
checked it. The AI systems used are not named here.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
