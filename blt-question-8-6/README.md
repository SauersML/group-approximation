# An amenable LERF group that is not permutation stable

Almost solutions of equations in permutations need not be near true solutions, even if every finitely
generated subgroup of the group behind the equations can be seen in its finite quotients.

**The question** was asked in 2018 by O. Becker, A. Lubotzky and A. Thom, [*Stability and invariant random
subgroups*](https://arxiv.org/abs/1801.08381), Question 8.6 (Duke Math. J. 168 (2019), 2207-2234):

> Is every amenable LERF group P-stable?

**The answer is no.** There is a counterexample with three generators.

The words mean the following. Take permutations of a finite set that satisfy sufficiently many relations
of a finitely generated group at almost every point. The group is *permutation stable*, or P-stable, if they
are always close to permutations of the same set that satisfy all relations at every point. It is *LERF* if every
finitely generated subgroup is an intersection of subgroups of finite index.

**Why it is interesting.** In an amenable P-stable group every almost normal subgroup is a limit of
subgroups of finite index. Becker, Lubotzky and Thom proved this and remarked that the converse would give
the answer yes. In a LERF group every subgroup is such a limit, so the converse is false: good
approximation of all subgroups, one at a time, does not make a group stable. A. Levit and A. Lubotzky
[proved](https://arxiv.org/abs/1909.11842) that wreath products of two finitely generated abelian groups,
which are LERF, are P-stable. T. Zheng [proved it](https://arxiv.org/abs/1901.04428) for the Grigorchuk
group, which is LERF by a theorem of R. I. Grigorchuk and J. S. Wilson (J. London Math. Soc. 68, 2003) and
about which Becker, Lubotzky and Thom had asked as well, and H. Ishikura
[for free metabelian groups](https://arxiv.org/abs/2301.07586), which are LERF by a theorem of
R. C. Alperin. The group here becomes one of the wreath products when its centre is divided out. So a central
extension can destroy stability and keep LERF.

## The theorem

`exists_amenable_lerf_not_permutationStable`: there is a group that is finitely generated, amenable and
LERF, and that is not permutation stable.

The definitions of P-stable and LERF are those of the paper. Amenable means Foelner's condition; the paper
does not spell out a definition. That the group is not stable is proved for every finite family of
generators.

## The idea

A central element `g` is hidden behind another element `e`. Almost actions can forget `e` and still see
`g`. True actions cannot.

1. **The group.** On the integers sit lamps with values in `F_2 x F_2`, and a generator `t` shifts them.
   Lamps commute up to central elements, and the centre consists of the sequences over `F_2` that are
   constant from some place on. In the coordinate `k` of the centre, the commutator of two lamps depends
   only on their relative position, by a pattern that is periodic with a period growing with `k`.
2. **It is not stable.** For every `k` there is a map to a finite group that kills `e` and not `g`. On any
   given finite set it is multiplicative as soon as `k` is large. This gives almost actions in which `e`
   moves no point and `g` moves every point. In a true action on a finite set some power of `t` acts
   trivially. Then `g` acts like a commutator with `e`, so it moves at most twice as many points as `e`.
3. **It is LERF.** A finitely generated subgroup either meets the centre in a finite group or contains all
   central sequences that vanish up to some place. So it is enough to treat the quotients by these
   sequences. Such a quotient contains a subgroup of a lamplighter group with finite index, and there
   modules over the polynomial ring `F_2[X]` separate a subgroup from an element outside.
4. **It is amenable.** Intervals in the integers, combined with finite groups of lamps, are Foelner sets.

## What this builds on

* **Stability in permutations** begins with L. Glebsky and L. M. Rivera, *Almost solutions of equations in
  permutations* (Taiwanese J. Math. 13, 2009), and G. Arzhantseva and L. Paunescu, *Almost commuting
  permutations are near commuting permutations* (J. Funct. Anal. 269, 2015). They show that a sofic
  P-stable group is residually finite; step 2 has the same pattern. Becker, Lubotzky and Thom extended it
  to almost normal subgroups and applied it to groups of H. Abels. That an
  element can be a product of few conjugates of `e` in every finite quotient without lying in the normal
  closure of `e` is the kind of obstruction that Glebsky and Rivera study for free groups (*Sofic groups and
  profinite topology on free groups*, J. Algebra 320, 2008, Theorem 4.3). C. Eckhardt
  ([2025](https://arxiv.org/abs/2501.07791)) and C. Eckhardt and T. Shulman
  ([2022](https://arxiv.org/abs/2207.01089)) have related examples for matrices.
* **The group.** The nearest known groups are central extensions of a lamplighter group in which two lamps
  commute up to one central element of order two, by a pattern of distances. A. Genevois introduced them
  ([MathOverflow 394830](https://mathoverflow.net/q/394830); F. Fournier-Facio and A. Genevois, Proc. Amer.
  Math. Soc. 151, 2023). C. Bodart ([2025](https://arxiv.org/abs/2507.13203), Propositions 5.1 and 5.3)
  proved that such a group is residually finite exactly if its pattern is periodic, and that a subgroup of
  finite index then embeds in the lamplighter group. How small the finite quotients can be that show the
  central element is the subject of a preprint of Z. He
  ([14 December 2026](https://doi.org/10.5281/zenodo.25182879)). M. Chapman, Y. Dikstein and A. Lubotzky
  ([2024](https://arxiv.org/abs/2410.02913), Section 4, with C. Bodart) showed that one of these groups,
  with a pattern that is not periodic, is amenable and not stable; it is not residually finite, so it is not
  LERF. The group here joins infinitely many periodic patterns. L. Vandeputte
  ([2025](https://arxiv.org/abs/2508.16452)) studies such extensions with lamps in the integers, periodic
  patterns and residual finiteness included, also with an infinitely generated centre. P. Hall built groups
  of this kind with a prescribed centre (*Finiteness conditions for soluble groups*, 1954).
* **Many finite groups in one.** Joining infinitely many finite groups in this way goes back to B. H. Neumann
  (*Some remarks on infinite groups*, 1937). A. Levit and A. Lubotzky
  ([2019](https://arxiv.org/abs/1910.11722)) proved that Neumann's groups are P-stable, although they have
  quotients that are not residually finite. The group here also has such a quotient, and it is not P-stable.
  J. Brieussel and T. Zheng ([2015](https://arxiv.org/abs/1510.08040)) join lamplighter groups.
* **LERF.** Early examples are free groups (M. Hall) and polycyclic groups (A. I. Mal'cev). For the
  lamplighter groups in step 3 it is a theorem of Y. de Cornulier (*Finitely presented wreath products and
  double coset decompositions*, 2006), extended by R. C. Alperin
  ([2006](https://arxiv.org/abs/math/0609611)); the case needed is proved here again. That LERF passes to
  finite extensions is due to P. Scott (*Subgroups of surface groups are almost geometric*, 1978); see also
  H. Wilton ([2005](https://arxiv.org/abs/math/0511414)). The use of modules follows P. Hall (*On the
  finiteness of certain soluble groups*, 1959) and rests on theorems of D. Hilbert and O. Schreier.
* **Amenability** is due to J. von Neumann (1929), the condition used here to E. Foelner (1955).
* **Lean 4 and Mathlib,** with the work of all their contributors.

Not opened: the paper of Glebsky and Rivera on almost solutions, Grigorchuk and Wilson, Abels, He, Genevois, Fournier-Facio and
Genevois, both papers of P. Hall, Neumann,
Brieussel and Zheng, M. Hall, Mal'cev, de Cornulier, Scott, von Neumann, Foelner, Hilbert, Schreier, and the
journal version of the paper with the question. They are cited from the other papers or from general
knowledge. We claim no approval by anybody cited here.

## What others can use

* `IsLERF.of_finiteIndex`: if a subgroup of finite index in a group is LERF, then the group is LERF.
  `IsLERF.of_injective`: a group that embeds into a LERF group is LERF.
* `isLERF_of_periodic`: let `V` be a finite vector space over `F_2`, `M` a finite abelian group, and `f_n`,
  for every integer `n`, a biadditive map from `V x V` to `M` that depends only on `n` modulo some `N > 0`.
  Then the triples `(x, z, i)`, with `x` a finitely supported function from the integers to `V`, `z` in `M`
  and `i` an integer, form a LERF group under `(x, z, i)(y, w, j) = (x + y', z + w + s, i + j)`. Here `y'` is
  `y` shifted by `i`, and `s` is the sum of all `f_(b-a)(x(a), y'(b))`. For `V` and `M` of order two this
  is in essence due to Bodart (Propositions 5.1 and 5.3), with Scott's lemma.
* `exists_lipschitz`: for every word `w` in `m` letters there is a constant `C` such that, for every `n` and
  any two families of `m` permutations of `n` points, the two values of `w` differ at a share of the points
  that is at most `C` times the sum of the shares at which the single permutations differ.

## Scope

The theorem is about permutations of the same number of points. The group is not claimed to be finitely
presented, so a related question of Arzhantseva and Paunescu is not answered: whether, for finitely
presented amenable groups, P-stability is equivalent to every normal subgroup being an intersection of
subgroups of finite index.

## Who made it

AI agents, directed by Sauers, found and formalized the proof. The AI systems used are not named here.
No human expert has checked it.

Released under the Apache License 2.0.
