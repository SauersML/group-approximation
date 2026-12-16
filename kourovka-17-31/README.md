# A nontrivial soluble right-orderable group has infinite abelianization, finitely generated or not

*New is only the case of groups that are not finitely generated. For finitely generated groups the
answer follows at once from Chiswell and Kropholler (1993).*

A group is *right-orderable* if it has a total order such that `a < b` implies `a c < b c`. This
package proves that the quotient of a nontrivial soluble right-orderable group by its derived subgroup
is infinite.

## What this builds on

**The question.** It was asked by V. V. Bludov and A. H. Rhemtulla in the *Kourovka Notebook*, edited by
E. I. Khukhro and V. D. Mazurov, 17th issue (2010). It is also in the list of V. V. Bludov, A. M. W. Glass,
V. M. Kopytov and N. Ya. Medvedev, on arXiv since June 2009.

**The notions.**

- Right-ordered groups are defined here as in Chiswell and Kropholler, page 22, and in Linnell, page 1. They
  were studied by P. Conrad, *Right-ordered groups*, Michigan Math. J. 6 (1959), 267-275.
- The total left-invariant preorders of the second part are the *relative orders* of Y. Antolín and
  C. Rivas, *The space of relative orders and a generalization of Morris indicability theorem*,
  J. Topol. Anal. 13 (2021), 75-85, [arXiv:1802.05217](https://arxiv.org/abs/1802.05217), Definition 1.3, which
  they call folklore.

**Finitely generated groups.** That nontrivial finitely generated soluble right-orderable groups map onto
the integers is Theorem A of I. M. Chiswell and P. H. Kropholler, *Soluble right orderable groups are locally
indicable*, Canad. Math. Bull. 36 (1993), 22-29. It generalises a result of A. H. Rhemtulla on polycyclic
groups (*Polycyclic right ordered groups*, Lecture Notes in Math. 848 (1981), 230-234). D. Witte Morris
proved it for all amenable groups, with an idea of É. Ghys. So the *statement* of the second part below,
`hasHom_of_preorder`, is not new: the group acts on the ordered set of classes of the preorder, and
Theorem A applies to the quotient that acts faithfully. It is also a special case of Theorem 3.1 of Antolín and
Rivas: a finitely generated group with a proper, relatively convex and co-amenable subgroup maps onto the
integers. Here that subgroup consists of the elements equivalent to 1; it contains a term of the derived
series, and so it is co-amenable. The proof given here is a different one. It starts from the definitions, and
most of its steps have forerunners:

- *The coarser preorder* corresponds to the convex hull of a normal subgroup and the order on its cosets:
  Chiswell and Kropholler, Lemmas 3 and 4.
- *Comparing the intervals spanned by the powers of an element* is similar to the comparison of convex hulls
  inside an abelian normal subgroup in Section 4 of Chiswell and Kropholler. It is also similar to the invariant
  families of intervals, any two of them nested or disjoint, which J. Brum, N. Matte Bon, C. Rivas and
  M. Triestino obtain from an abelian normal subgroup (*Solvable groups and affine actions on the line*,
  J. Éc. polytech. Math. 12 (2025), 23-69, [arXiv:2209.00091](https://arxiv.org/abs/2209.00091), Section 5.2).
- *The limit along an ultrafilter* is a compactness argument. Lemma 8 of Chiswell and Kropholler is one, too.
  The space of all left orders of a group is compact by A. S. Sikora, *Topology on the spaces of orderings of
  groups*, Bull. London Math. Soc. 36 (2004), 519-526, and by an observation of Ghys that Witte Morris
  reports; for relative orders see Theorem 1.4 of Antolín and Rivas.
- *Counting powers of one element* goes back to O. Hölder's theorem on Archimedean orders (1901). Chiswell and
  Kropholler do it for a central element in a group that need not be commutative, and note that the count is
  additive up to an error of 0 or 1 (page 23, and the proof of Theorem B(iv)).
- *That conjugation multiplies the map `t` by a positive number, and that these numbers give a map to the
  reals*, is the idea of J. F. Plante, *Solvable groups acting on the line*, Trans. Amer. Math. Soc. 278 (1983),
  401-414, there for measures. B. Farb and J. Franks explain it in *Group actions on one-manifolds, II:
  Extensions of Hölder's Theorem*, [arXiv:math/0102025](https://arxiv.org/abs/math/0102025), Section 3.
- *That `t` vanishes on commutators*, because a commutator with a power grows while the count stays bounded, is
  close to the proof of Theorem B(ii) of Chiswell and Kropholler.

**Groups that are not finitely generated.** The nearest earlier theorem that was found is V. M. Tararin's, see
the next section. That a soluble group with finite abelianization is generated, as a normal subgroup, by
representatives of the abelianization is standard. For the main step of the first part, `catch_conjugates`, no
earlier source was found.

**Lean 4 and Mathlib,** with the work of all their contributors.

*What was opened:* the paper of Chiswell and Kropholler; the introduction and Section 1 of Witte Morris; the
introduction of Antolín and Rivas and their Theorem 3.1; in Brum et al. and in Farb and Franks the passages
named above; page 1 of Linnell; and the two problem lists. The works of Conrad, Hölder, Plante, Rhemtulla, Sikora and Tararin were not
opened; they are cited from these papers or, for Hölder, from general knowledge.

We claim no approval by anybody cited here.

## The question

*Unsolved Problems in Group Theory. The Kourovka Notebook*, No. 21, arXiv:1401.0300v52
(14 December 2026), Problem 17.31, page 115, V. V. Bludov and A. H. Rhemtulla:

> Can a soluble right-orderable group have finite quotient by the derived subgroup?

It is also Problem 2.32 of V. V. Bludov, A. M. W. Glass, V. M. Kopytov and N. Ya. Medvedev, *Unsolved
problems in ordered and orderable groups*, arXiv:0906.2621, page 12.

**The question was asked in 2009.** The arXiv list, posted on 15 June 2009, has it under the heading "New
problems". The Notebook has it since 2010, under the heading "Problems from the 17th Issue (2010)". No older
source was found; the Russian list that the arXiv list continues was not opened.

**The answer is no, apart from the trivial group.**

What was known before: for finitely generated groups the result is due to I. M. Chiswell and
P. H. Kropholler (Canad. Math. Bull. 36 (1993), 22-29). D. Witte Morris, *Amenable groups that act on
the line* (Algebr. Geom. Topol. 6 (2006), 2509-2518), gives the same for all finitely generated
amenable groups. Both prove that the group is locally indicable, which says nothing about the
abelianization of a group that is not finitely generated. The nearest earlier result that was found for other
groups is a theorem of V. M. Tararin on extensions of an abelian group by a finitely generated soluble group
(*On convex subgroups of right-ordered groups*, Siberian Math. J. 35 (1994), 1036-1039, Theorem 3). That paper
was not opened; the theorem is cited as P. A. Linnell quotes it, *Left ordered groups with no
nonabelian free subgroups*, [arXiv:math/0007087](https://arxiv.org/abs/math/0007087), page 1.

On 16 December 2026 two separate searches by AI agents found no earlier answer for groups that are not
finitely generated. Among other places arXiv, zbMATH and the DataCite register, which contains Zenodo, were
searched; MathSciNet was not. Tararin's paper and the book of V. M. Kopytov and N. Ya. Medvedev, *Right-ordered
groups* (1996), were not opened. A search can miss work, and no claim of priority is made. `formalization.yaml`
says more about what was searched.

## The statement

[`Kourovka1731/Challenge.lean`](Kourovka1731/Challenge.lean) uses only Mathlib and one definition,
`RightOrderable`, which writes out the four conditions on a strict total order that is invariant under
multiplication from the right. The theorem `kourovka_17_31` says: if `G` is a group with at least two
elements, soluble and right-orderable, then `G ⧸ commutator G` is infinite.

Differences from the printed question:

- The question does not exclude the trivial group, for which the answer is trivially yes. The theorem
  has the hypothesis `Nontrivial G`.
- The theorem says that the quotient is infinite, not that `G` maps onto the integers. That would be
  false in general: by the solution of Problem 3.5 of arXiv:0906.2621 there is a soluble orderable
  group whose quotient by the derived subgroup is periodic.

## The proof

No theorem from the literature is assumed. Suppose that `G` is nontrivial, soluble and right-orderable,
with finite abelianization.

**First part** (`Kourovka1731/Conjugates.lean`). A finite set `E` of representatives of the
abelianization generates `G` as a normal subgroup, because `G` is soluble. For every finite set `X`
there is a finite nonempty set `F` such that, for all `g` in `F`, the conjugate `g X g⁻¹` lies in the
subgroup `H` generated by the conjugates of `E` by elements of `F` (`catch_conjugates`). The proof goes
down the derived series: write `X` through conjugates of `E`, and apply the previous stage to the
conjugating elements. Now choose `X` so large that each `e` in `E` has a power in the derived subgroup
of the group generated by `X`. The conjugates of `e` that generate `H` then have powers in the derived
subgroup of `H`. So `H` is finitely generated and nontrivial, and every additive map from `H` to the
real numbers is zero.

**Second part** (`Kourovka1731/Preorder.lean`). A finitely generated group with a nontrivial total
left-invariant preorder, for which some term of the derived series is trivial, has a nonzero additive
map to the real numbers (`hasHom_of_preorder`). This contains what is needed of the theorem of Chiswell
and Kropholler. It is an induction on the number of that term. Let `A` be the term before it. Either a
coarser preorder or a preorder built with an ultrafilter makes `A` trivial, and the induction applies;
or the powers of one element `a` of `A` reach above and below every element. In the last case counting
powers of `a` gives an additive map `t` on `A`, and conjugation by `h` multiplies `t` by a positive
number `c(h)`. If `c` is not constant, its logarithm is the map. If `c = 1`, then counting powers of
`a` is additive on the whole group up to a bounded error, and so `t` vanishes on commutators; this is
only possible if `A` is the whole group, and then `t` is the map.

`Kourovka1731/Solution.lean` puts the two parts together: `H` is soluble and right-orderable, so it has
a nonzero additive map to the real numbers, a contradiction.

## Checking it

`comparator-kourovka-17-31.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed), checks every proof of the package once more in
Lean's kernel (Mathlib is not checked again) and, when the commit message asks for it, runs the complete Palomar
preflight. `Kourovka1731/ModelTests.lean` tries the definition on known examples and is not part of the statement.

On 16 December 2026 the workflow built commit `7d871e77f80b73f2616152b79b6678aa11a6e820` without errors
([run 49905814725](https://github.com/SauersML/group-approximation/actions/runs/49905814725)). The compared theorem
depends only on the three axioms above. The kernel check accepted `Preorder`, `Conjugates`, `Solution` and
`ModelTests`. The only `sorry` is the one in `Challenge.lean`, which states the theorem without proof. The build was
made when the package had a branch of its own. It has been moved into this folder since, and no Lean file was
changed.

## How it was made

AI agents, directed by Sauers, found the argument, checked it and wrote the Lean files and all text. One of
the agents that read the proof found the short form of the last step of the first part. The AI systems used are
not named here. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
