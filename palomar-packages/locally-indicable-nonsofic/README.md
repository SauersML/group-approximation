# A left-orderable, locally indicable group that is not hyperlinear

## The question

In 2020 I. Goldbring, S. Kunnawalkam Elayavalli and Y. Lodha proved an alternative ([*Generic algebraic properties in spaces of
enumerated groups*](https://arxiv.org/abs/2006.14048), Trans. Amer. Math. Soc. 376 (2023), Corollary 1.3.7):

> For any P ∈ 𝒫, either all groups in 𝒢_P are sofic or else the generic group in 𝒢_P is nonsofic.

Here `𝒫` is a list of properties, among them left orderability and local indicability, and `𝒢_P` is the space of the countably
infinite groups with the property `P`. No group that is not sofic was known then, so for these two properties nobody could say which
case holds. For the class of all groups they credit the observation to L. Glebsky° (their Remark 1.3.8).

Already in 2018 A. Jaikin-Zapirain and D. López-Álvarez pointed out that locally indicable groups are not known to be sofic
([*The strong Atiyah and Lück approximation conjectures for one-relator groups*](https://arxiv.org/abs/1810.12135), Math. Ann. 376
(2020), 1741–1793, Introduction).

In 2024 D. Kielak and B. Sun met the same question ([*Agrarian and ℓ²-Betti numbers of locally indicable groups, with a
twist*](https://doi.org/10.1007/s00208-024-02835-7), Math. Ann. 390, page 3569): "it is currently unknown if locally indicable groups
are sofic."

A group is *locally indicable* if each nontrivial finitely generated subgroup maps onto the integers. It is *left-orderable* if it
has a linear order that is invariant under multiplication from the left. It is *sofic* if its finite pieces can be imitated by
permutations of finite sets, and *hyperlinear* if they can be imitated by unitary matrices of finite size. Sofic groups are
hyperlinear.

## The answer

**There is a finitely generated group that is left-orderable and locally indicable, but not hyperlinear, and so not sofic.**

So the second case of the alternative holds for both properties: the generic countable left-orderable group is not sofic, and
neither is the generic countable locally indicable group.

Such groups are tame in many ways: they act faithfully on the line, and their group rings over fields have no zero divisors. Still no
finite matrices can imitate this one.

## The two theorems

**`main_result`** is the statement in bold. Sofic and hyperlinear are the conditions in Theorems 3.5 and 3.6 of V. G. Pestov's
[survey](https://arxiv.org/abs/0804.3968). By a theorem of Burns and Hale locally indicable groups are left-orderable; here both
are proved directly.

**`not_isHyperlinear_of_freeCopies`** is a general test. Suppose that a group `G` has these data, called
`FreeCopies` in Lean:

* a finitely generated subgroup `A`, a group `P` with `A` inside its commutator subgroup, and an infinite set of rooms;
* homomorphisms `copy k : P → A`, one for each room `k`, and `everywhere : P → A`. Copies in different rooms commute, and
  `everywhere b · (copy k b)⁻¹` commutes with all copies in the room `k`;
* an element `s` whose square commutes with `A`, such that `A` commutes with its copy outside the rooms, `s⁻¹ A s`;
* elements `p_k` that conjugate `s⁻¹ a s` to `copy k a`, for `a` in `A`, and commute with the copies of `A` in the other rooms;
* a switch `x` that commutes with `A`, and an element `z` of `s⁻¹ A s` with `z x = c x z`, where `c` is central in `G`.

If `c ≠ 1`, then `G` is not hyperlinear, and so not sofic.

## The idea

**The test.** Consider finite families of matrices that `A` hardly moves by conjugation. Since `A` lies in the commutators of `P`,
such a family can be made almost still for most of the rooms at a bounded cost. Carry it into these rooms, hide switches in other
rooms, and exchange inside and outside by `s`. This gives a new family that `A` hardly moves, and it is finer than the old one. But
for matrices of one size a minimax argument gives a family that no other one beats in this way. This is a contradiction, unless `c`
is close to `1`.

**The group.** A free group with six letters moves the rooms by six explicit permutations. A program is a permutation together with
a program for each room, without end. Two of the permutations exchange two halves of the rooms, the one except in a row, the other
except at a single place. So one commutator says "in every room of the row" with the one and "in one room" with the other. Five programs
generate `A`, two HNN extensions add `s` and the `p_k`, and a semidirect product with functions to the integers adds `x`.

**Why it is locally indicable.** HNN extensions do not keep this property in general. They do under a condition on the edge groups
(`tame_hnn` below). The proof uses the action on a tree.

## What this builds on

Works marked ° were not opened; they are cited from the others.

* **Groups that are not sofic.** That they exist is a discovery of OpenAI
  ([*Nonsofic groups exist*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), August 2026). The method here goes back to that proof
  and to G. Kun and A. Thom ([2608.06222](https://arxiv.org/abs/2608.06222)).
* **Groups that are not hyperlinear** were found by [J. Liu](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf)°
  and by V. Alekseev, J. Liu and A. Thom ([2609.37761](https://arxiv.org/abs/2609.37761)), after A. Thom
  ([2609.27795](https://arxiv.org/abs/2609.27795)).
* **The notions:** G. Higman°, R. G. Burns and V. W. D. Hale° (locally indicable); M. Gromov°, B. Weiss° (sofic); A. Connes°,
  F. Rădulescu° (hyperlinear); G. Elek and E. Szabó° (sofic groups are hyperlinear).
* **The tools:** the minimax theorem (J. von Neumann°, M. Sion°; in Mathlib by A. Chambert-Loir and A. Dedecker after H. Komiya°);
  HNN extensions (G. Higman, B. H. Neumann and H. Neumann°, J. L. Britton°; in Mathlib by C. Hughes); wreath products and recursions
  (B. H. Neumann and H. Neumann°, V. Nekrashevych°); trees (J.-P. Serre° with H. Bass). Splitting one homomorphism into
  two that commute is known from mitotic and binate groups (G. Baumslag, E. Dyer and A. Heller° 1980, K. Varadarajan° 1985, A. J.
  Berrick° 1989). That local indicability passes to graphs of groups with cyclic edge groups is due to A. Karrass and D. Solitar°
  (1970, Theorem 9); J. Howie° generalized this (1982, Theorem 4.2, on one-relator products). Lemmas like the one on trees are due to
  Y. Antolín, W. Dicks and Z. Šunić for left orders ([1503.01736](https://arxiv.org/abs/1503.01736), after
  [1405.1676](https://arxiv.org/abs/1405.1676)° and I. M. Chiswell°), and to S. P. Fisher, G. Gardam and P. Sánchez-Peralta.
* **Lean 4 and Mathlib**, with the work of all their contributors.

New here are the test, its proof and the group. We found no earlier answer, and no left-orderable group that was proved before not
to be sofic. We claim no approval by anybody cited here.

**Were earlier groups locally indicable?**

* *No.* The groups of Kun and Thom, F. Fournier-Facio ([2608.02025](https://arxiv.org/abs/2608.02025)) and K. Zeng
  ([2610.03424](https://arxiv.org/abs/2610.03424)) contain infinite groups with property (T). Those of N. Mghirbi and S. Douglas
  ([2611.04599](https://arxiv.org/abs/2611.04599)) and of W. Lee and A. Miasnikov ([2612.02155](https://arxiv.org/abs/2612.02155)) have
  a group ring with zero divisors. In those of K. Ersoy ([2610.42140](https://arxiv.org/abs/2610.42140)) all proper subgroups are cyclic.
  The groups of A. Thom ([2612.24298](https://arxiv.org/abs/2612.24298), 15 December 2026), among them Deligne's central extension of
  Sp(2g,ℤ) for g ≥ 5, also contain infinite groups with property (T).
* *Open.* This is so for OpenAI's torsion-free hyperbolic group that is not residually finite (manuscript of 23 September 2026). It is
  not sofic, by [Douglas and Mghirbi](https://github.com/Apsiape/hyperbolic-group-not-sofic) (version 1.0.0 of 7 October 2026). We do
  not know whether it is locally indicable, and Douglas and Mghirbi call the question open (version 1.2.1, page 14, and Question (3) on
  page 15). They also show in Section 6.3 that a positive answer would refute a conjecture of A. Jaikin-Zapirain, that every locally
  indicable group is "Hughes-free embeddable" (stated so by S. P. Fisher, G. Gardam and P. Sánchez-Peralta,
  [arXiv:2611.34571](https://arxiv.org/abs/2611.34571)).
  If the group is locally indicable, then it is a locally indicable group that is not sofic, and it was there before ours. This
  package would then only add an example with a complete proof in Lean. It is not known to us whether the group is hyperlinear, so
  "not hyperlinear" would not follow.
* *Not settled in print.* The hyperbolic group of H. Sandhu and Thom (17 October 2026; by its acknowledgments Sandhu obtained the
  construction with AI on 7 October) depends on bijections that can be chosen
  freely. The paper does not discuss local indicability. An argument of ours that is not part of this package says no for almost
  every choice; special choices are undecided. If some choice gives a locally indicable group, the last remarks hold for it too.

## What can be reused

* `not_isHyperlinear_of_freeCopies`, the test as stated above. Its strong form is `FreeCopies.central_to_one`: for every `ε > 0` there
  are a finite set `F` in `G` and `δ > 0` such that every map from `G` to unitary matrices of any size that respects products in `F` up
  to `δ` sends `c` to within `ε` of `1`.
* `tame_hnn`: let `φ` be an isomorphism between two subgroups of a left-orderable, locally indicable group `G`. Suppose that for each
  of them, `E`, there is a linear order on the cosets of `E` that `G` preserves, and that every subgroup `H` not inside `E` that is
  generated by `H ∩ E` and finitely many elements has a nonzero homomorphism to the integers that vanishes on `H ∩ E`. Then the HNN
  extension of `G` by `φ` is left-orderable and locally indicable. The first condition says that `E` is left relatively convex in the
  sense of Antolín, Dicks and Šunić; the second is close to their Theorem 5 and Remark 6, relative forms of the theorem of Burns and Hale.

## Scope

The theorem gives one group. It does not say that this group is finitely presented, and the step to the generic group is the corollary
of 2020, not part of the Lean proof. We have not decided whether the group is Hughes-free embeddable, so nothing follows here about the
conjecture of Jaikin-Zapirain named above.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named here.
The proof assumes nothing from the literature; it uses Mathlib and Lean's three standard axioms. No human expert has reviewed this
work. Licence: Apache 2.0.
