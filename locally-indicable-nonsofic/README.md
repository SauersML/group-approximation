# A locally indicable group that is not sofic, and not even hyperlinear

A group is *locally indicable* if each of its nontrivial finitely generated subgroups has a homomorphism onto the integers. A
group is *sofic* if finite pieces of it can be imitated by permutations of finite sets, and *hyperlinear* if they can be
imitated by unitary matrices of finite size. Sofic groups are hyperlinear. This package proves that there is a finitely
generated group that is locally indicable and not hyperlinear. So it is not sofic either.

A stronger statement is proved on paper only: there is also a finitely presented locally indicable group that is not hyperlinear
([page](https://github.com/SauersML/group-approximation/blob/main/research/fp-locally-indicable-group-that-is-not-hyperlinear.md)).
The proof uses a form of Higman's embedding theorem for locally indicable groups. It was found and written by AI agents, it is
not part of this Lean package, and no human expert has checked it.

**What this rests on.** The hard part, that groups that are not sofic exist at all, is OpenAI's (August 2026). This work came
after that breakthrough and builds on it: the method goes back to that of OpenAI and of Kun and Thom. The first groups that are not
hyperlinear, as far as we know, are by Liu and by Alekseev, Liu and Thom (September 2026). The formal proof uses none of
their groups or theorems: it assumes nothing from the literature. "Not hyperlinear" is stronger than "not sofic", and only "not
sofic" was asked about.

**State of the build.** Commit `b320dd6b1` compiles completely under Lean 4.37.0 with Mathlib
([run 49874058014](https://github.com/SauersML/group-approximation/actions/runs/49874058014)). The theorem depends on the axioms
`propext`, `Classical.choice` and `Quot.sound` only. Lean's kernel then accepted all proofs of the package a second time; Mathlib
was not checked again. Since that commit only this file and `formalization.yaml` were changed.
The build was made when the package had a branch of its own. It has been moved into this folder since, and no Lean file was
changed.

**Who made it.** AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. No human expert has
reviewed this work.

## What this builds on

Works marked with ° were not opened for this package. They are cited from the other works named here or from general knowledge.
The others were read in the parts that are used.

**The question and its notions**

* The question is taken from a paper of D. Kielak and B. Sun of 2024; the next section quotes it.
* Locally indicable groups go back to G. Higman, *The units of group-rings*°, Proc. London Math. Soc. (2) 46 (1940), 231–248. That
  they can be ordered from the left is due to R. G. Burns and V. W. D. Hale, *A note on group rings of certain torsion-free
  groups*°, Canad. Math. Bull. 15 (1972), 441–445.
* Sofic groups were introduced by M. Gromov, *Endomorphisms of symbolic algebraic varieties*°, J. Eur. Math. Soc. 1 (1999),
  109–197, and named by B. Weiss, *Sofic groups and dynamical systems*°, Sankhyā Ser. A 62 (2000), 350–359. Hyperlinear groups
  have their origin in A. Connes, *Classification of injective factors*°, Ann. of Math. 104 (1976), 73–115; the name is due to
  F. Rădulescu, [arXiv:math/0004172](https://arxiv.org/abs/math/0004172)°. The conditions used here, and these credits, are from
  the survey of V. G. Pestov, [arXiv:0804.3968](https://arxiv.org/abs/0804.3968).
* That sofic groups are hyperlinear is due to G. Elek and E. Szabó, *Hyperlinearity, essentially free actions and L²-invariants.
  The sofic property*°, Math. Ann. 332 (2005), 421–441 (Theorem 3.3 in Pestov's survey).

**The method**

* OpenAI, *Nonsofic groups exist* (full reference under "Earlier work"). In Proposition 2.3 there, a group and a second group that
  commutes with it are both carried into the first one by one conjugation, and the sizes of the pieces in which the group moves are
  compared. Here a group `A` and a second copy of `A` that commutes with it are used in a similar way, and it is compared how fine
  certain families of matrices are.
* G. Kun and A. Thom analyzed the mechanism of OpenAI's proof and found further applications
  ([arXiv:2608.06222](https://arxiv.org/abs/2608.06222)).
* The way from "not sofic" to "not hyperlinear" was opened by A. Thom, *A conditional construction of a nonhyperlinear group and
  the centralizer problem*, [arXiv:2609.27795](https://arxiv.org/abs/2609.27795), by J. Liu, *Nonhyperlinear groups exist*°, and
  by V. Alekseev, J. Liu and A. Thom, [arXiv:2609.37761](https://arxiv.org/abs/2609.37761). Our proof is a different one.

**The steps of the proof**

* *The test.* Families of matrices, the comparison of two families, "copies in many rooms cost little" and "hidden switches are
  noticed" were first worked out, also by AI agents, for a group with elements of order two, in
  [`lamps.tex`](https://github.com/SauersML/group-approximation/blob/main/notes/short-proof/lamps.tex) in the same repository.
* *The family that no other one beats* comes from the minimax theorem of J. von Neumann, *Zur Theorie der Gesellschaftsspiele*°,
  Math. Ann. 100 (1928), 295–320, in the form of M. Sion, *On general minimax theorems*°, Pacific J. Math. 8 (1958), 171–176. We
  use its proof in Mathlib by A. Chambert-Loir and A. Dedecker, which follows H. Komiya, *Elementary proof for Sion's minimax
  theorem*°, Kodai Math. J. 11 (1988).
* *The programs* form an iterated wreath product, and one of them contains itself. Such recursions are known from self-similar
  groups: V. Nekrashevych, *Self-similar groups*°, Amer. Math. Soc., 2005. With wreath products and commutators, B. H. Neumann and
  H. Neumann put every countable group into a group with two generators, *Embedding theorems for groups*°, J. London Math. Soc. 34
  (1959), 465–479. Our use of commutators, to do in one room what was done in many, is similar.
* *The elements `σ` and `p`* are added by the construction of G. Higman, B. H. Neumann and H. Neumann, *Embedding theorems for
  groups*°, J. London Math. Soc. 24 (1949), 247–254, with the lemma of J. L. Britton, *The word problem*°, Ann. of Math. 77
  (1963), 16–32. Both are in Mathlib, by C. Hughes.
* *The switch* comes from a semidirect product with a group of functions, a standard construction.
* *The lemma on trees* belongs to the theory of J.-P. Serre, *Arbres, amalgames, SL₂*°, Astérisque 46 (1977), written with H. Bass.
  For left orders in the place of homomorphisms to the integers, a lemma of the same shape is Theorem 14 of Y. Antolín, W. Dicks
  and Z. Šunić, *Left relatively convex subgroups*, [arXiv:1503.01736](https://arxiv.org/abs/1503.01736). They build on W. Dicks and
  Z. Šunić, [arXiv:1405.1676](https://arxiv.org/abs/1405.1676)°, and generalize I. M. Chiswell, *Right orderability and graphs of
  groups*°, J. Group Theory 14 (2011), 589–601. Our condition on the edge groups is similar to the first one in their Remark 6.
  Other conditions under which a graph of groups is locally indicable are in the first theorem of S. P. Fisher, G. Gardam and
  P. Sánchez-Peralta, [arXiv:2611.34571](https://arxiv.org/abs/2611.34571).
* *Lean 4 and Mathlib*, with the work of all their contributors.

We claim no approval by anybody cited here.

## The question

D. Kielak and B. Sun, *Agrarian and ℓ²-Betti numbers of locally indicable groups, with a twist*, Math. Ann. 390 (2024),
3567–3619, [doi:10.1007/s00208-024-02835-7](https://doi.org/10.1007/s00208-024-02835-7), Introduction, page 3569, after Corollary 1.3:

> We remark that it is unclear whether the main result of [4] generalises our Theorem 4.4 as it is currently unknown if
> locally indicable groups are sofic.

Here [4] is J. Boschheidgen and A. Jaikin-Zapirain, *Twisted ℓ²-Betti numbers of sofic groups*, arXiv:2201.03268. The sentence
is a remark in an introduction, not a numbered question. It is in the journal version and not in arXiv:2112.07394v2. The answer
is no: locally indicable groups need not be sofic. We do not discuss what follows for the two theorems that the sentence compares.

The question also stands behind an older alternative. I. Goldbring, S. Kunnawalkam Elayavalli and Y. Lodha, *Generic algebraic
properties in spaces of enumerated groups*, Trans. Amer. Math. Soc. 376 (2023), 6245–6282,
[arXiv:2006.14048](https://arxiv.org/abs/2006.14048), Corollary 1.3.7, proved that either all countable locally indicable groups are
sofic, or the generic one is not. With the theorem here, the second is the case.

## Earlier work

* OpenAI, *Nonsofic groups exist*, Chapter 3 of
  [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), August 2026:
  the first group that is not sofic, the group of units of the binary Leavitt algebra over the field with two elements.
* F. Fournier-Facio, *A torsion-free non-sofic group*, [arXiv:2608.02025](https://arxiv.org/abs/2608.02025), August 2026.
* G. Kun and A. Thom, *Nonsofic wreath products of residually finite groups*,
  [arXiv:2608.06222](https://arxiv.org/abs/2608.06222), August 2026.
* J. Liu, [*Nonhyperlinear groups exist*](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf),
  September 2026, and V. Alekseev, J. Liu and A. Thom, *Spectral gap, internality of relative commutants, and
  non-hyperlinear groups*, [arXiv:2609.37761](https://arxiv.org/abs/2609.37761): groups that are not hyperlinear.
* K. Zeng, *QWEP stability under twisted crossed products*, [arXiv:2610.03424v2](https://arxiv.org/abs/2610.03424v2),
  Theorem 1.1(iii), October 2026: finitely generated torsion-free groups that are not hyperlinear.
* H. Sandhu and A. Thom, *An example of a non-sofic hyperbolic group*, [arXiv:2610.24836](https://arxiv.org/abs/2610.24836),
  October 2026: a torsion-free hyperbolic group that is not sofic. It builds on a torsion-free hyperbolic group of OpenAI that is
  not residually finite.
* S. Douglas and N. Mghirbi, [*Non-soficity of OpenAI's torsion-free hyperbolic group*](https://github.com/Apsiape/hyperbolic-group-not-sofic),
  version 1.2.1, November 2026: that group of OpenAI is not sofic.
* Further torsion-free groups that are not sofic: N. Mghirbi and S. Douglas, *Kaplansky's conjectures fail for torsion-free
  hyperbolic groups in positive characteristic*, [arXiv:2611.04599](https://arxiv.org/abs/2611.04599), November 2026, with another
  group of OpenAI among them; W. Lee and A. Miasnikov, [arXiv:2612.02155](https://arxiv.org/abs/2612.02155), December 2026; and
  K. Ersoy, *Non-sofic Tarski monsters*, [arXiv:2610.42140](https://arxiv.org/abs/2610.42140), October 2026.

**Are these groups locally indicable?** A note for experts.

* *No, because of property (T).* Zeng's groups contain an infinite group with property (T). Such a group is finitely generated and
  has no homomorphism onto the integers, so no group that contains one is locally indicable. The same holds for the groups of
  Theorem A of Kun and Thom, and for the group of Fournier-Facio, which has property (T) itself.
* *No, because of zero divisors.* The groups of Mghirbi and Douglas and of Lee and Miasnikov are not sofic because some group
  algebra is not directly finite. Then it has zero divisors, and by a theorem of Higman the group is not locally indicable. Mghirbi and
  Douglas say this about their groups.
* *No, because all proper subgroups are cyclic.* This holds for the torsion-free groups of Ersoy. They are finitely generated, and
  with a homomorphism onto the integers they would be solvable, and so sofic.
* *Open.* This is so for two hyperbolic groups: OpenAI's group that is not residually finite (manuscript of 23 September
  2026; not sofic by Douglas and Mghirbi, version 1.0.0 of 7 October 2026), and the group of Theorem A of Sandhu and Thom (17 October
  2026). For OpenAI's group Douglas and Mghirbi call the question open (version 1.2.1, page 14, and Question (3) on page 15). They also
  show in Section 6.3 that a positive answer would refute a conjecture of A. Jaikin-Zapirain, that every locally indicable group is
  "Hughes-free embeddable" (stated so by S. P. Fisher, G. Gardam and P. Sánchez-Peralta,
  [arXiv:2611.34571](https://arxiv.org/abs/2611.34571)). Sandhu and Thom do not discuss the question.
  If one of the two groups is locally indicable, then it is a locally indicable group that is not sofic, and it was there before
  ours. This package would then only add an example with a complete proof in Lean. It is not known to us whether these two groups are
  hyperlinear, so "not hyperlinear" would not follow.

As far as we know, no group was proved before to be locally indicable and not sofic. For the two hyperbolic groups above, which
were known before not to be sofic, it is open whether they are locally indicable. We searched arXiv, MathOverflow, zbMATH,
DataCite, the Palomar registry, OpenAI's list of results and several preprint and solver sites on 16 December 2026, and the papers
that cite Kielak and Sun and 17 related papers. We found no earlier answer to the question. MathSciNet and Google Scholar were not
searched. A search can miss work, and no claim of priority is made.

## The statement

[`LocallyIndicableNonsofic/Challenge.lean`](LocallyIndicableNonsofic/Challenge.lean) states the result using only Mathlib and
the definitions in that file. There is a group `G` such that

1. `G` is finitely generated;
2. `G` is locally indicable: every nontrivial finitely generated subgroup of `G` has a surjective homomorphism to `ℤ`. This is
   the definition of Kielak and Sun;
3. `G` is not hyperlinear;
4. `G` is not sofic.

Kielak and Sun do not define "sofic". The file uses the conditions of Theorems 3.5 and 3.6 in V. G. Pestov, *Hyperlinear and
sofic groups: a brief guide*, Bull. Symbolic Logic 14 (2008), 449–480, [arXiv:0804.3968v8](https://arxiv.org/abs/0804.3968v8).
For every finite set `F` in the group and every `ε > 0` they ask for a map to permutations of a finite set, or to unitary
matrices of finite size, that respects products in `F` up to `ε`, sends `1` to within `ε` of the identity if `1` lies in `F`, and
keeps different elements of `F` at distance at least `1/4`. The distances are the normalized Hamming distance and the normalized
Hilbert–Schmidt distance. Pestov remarks that the number `1/4` is arbitrary.

An AI agent that had not seen the proof compared the statement with the printed sentence and with Pestov's theorems, and found
that it matches.

## The proof

**A test for not being hyperlinear.** Think of a hotel with infinitely many rooms, and of a finitely generated group `A` that
works in it. Suppose that `A` contains, for enough of its elements, both "do this in every room of a certain row" and "do this in
room `k` of the row only". Add a second copy of `A` outside the hotel that commutes with the first, and three kinds of elements:

* `σ` exchanges the two copies;
* `p_k` carries the outer copy into room `k` and does not touch what happens in the other rooms of the row;
* a switch `x` commutes with `A`, and one element `z` of the outer copy satisfies `z x z⁻¹ = c x`, where `c` is central.

Then in every good enough approximate representation by unitary matrices, `c` goes to a matrix close to `1`. If `c ≠ 1`, the
group is not hyperlinear.

The reason, roughly: consider finite families of matrices that `A` moves only a little under conjugation. Working in all rooms at
once costs `A` a bounded amount, so most rooms are almost still. Such a family can be carried into the rooms and combined with
switches hidden in other rooms; after the exchange `σ` this gives a new family that `A` hardly moves, and it is finer than the old one.
For matrices of finite size a minimax argument gives a family that no other one beats in this way. This is a contradiction
unless `c` is close to `1`. (Folders `Hotel`, `Lamps`, `Perfect`, and the files next to them.)

**The group.** (Folder `FirstGroup`.)

1. The free group with six letters acts on the rooms by six explicit permutations. A group of "programs" is built from it: a
   program moves the rooms and then runs another program in each room, without end.
2. Five programs generate `A`. Two of the permutations exchange two sides of the hotel. One of them spares a whole row of rooms, the
   other a single place. So one and the same commutator gives "in every room of the row" with the first and "in one room" with the
   second.
3. `σ` and `p` are added by two HNN extensions, and the switch by a semidirect product with a group of functions with values in
   the integers.
4. The subgroup with eight generators, namely the five programs, `σ`, `p` and the switch, is the group of the theorem.

**It is locally indicable.** (Folder `Orders`.) Free groups are locally indicable, and extensions keep the property. HNN extensions
do not keep it in general. They do here, because the edge groups `E` have this property: if a subgroup `H` of the vertex group does
not lie in `E`, and is generated by finitely many elements together with `H ∩ E`, then `H` has a nonzero homomorphism to the
integers that is zero on `H ∩ E`. The proof uses the action of the group on a tree. For left orders in the place of homomorphisms to the integers, a lemma of the same shape
is due to Y. Antolín, W. Dicks and Z. Šunić, *Left relatively convex subgroups*, [arXiv:1503.01736](https://arxiv.org/abs/1503.01736).

`Compare.lean` leads from there to the definitions of the statement: a nonzero homomorphism to the integers gives a surjective one,
and sofic groups are hyperlinear, by permutation matrices.

The written proofs, with all details, are on two pages of the repository: the
[test](https://github.com/SauersML/group-approximation/blob/main/research/nonhyperlinear-by-copies-of-a-perfect-group-proof.md)
and the
[group](https://github.com/SauersML/group-approximation/blob/main/research/locally-indicable-not-hyperlinear-from-a-free-group-proof.md).
The formal proof of the test goes another way than the page at one point: it does not cut at the spectrum of `c`.
In the comments of the Lean files, "the page" and "the text" mean the written proof.

## Checking it

The Challenge is not imported by any other file, because its theorem is not proved there. `LocallyIndicableNonsofic/Defs.lean`
repeats its definitions word for word, and the proof files use this copy. `Solution.lean` proves the compared theorem
`main_result`.

`comparator-locally-indicable-nonsofic.json` names the compared theorem. The workflow `Palomar package` builds the package and
prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed). Then Lean's kernel checks
every proof of the package again; Mathlib is not checked again. When the commit message asks for
it, it also runs the complete Palomar preflight. `LocallyIndicableNonsofic/ModelTests.lean` tries the definitions on known
examples and is not part of the statement: the integers are locally indicable, the group with two elements is not, and finite
groups are sofic and hyperlinear.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text, this file included. The AI systems used
are not named here. The result was first committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026 (commit `1c4d09fc7`), with a
different group. The group used here and its Lean proof for Lean 4.32.0 were committed on the same day (commits `164835beb`,
`d6e5d67ee`). Separate AI agents checked the written proof. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
