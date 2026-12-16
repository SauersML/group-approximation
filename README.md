# A locally indicable group that is not sofic, and not even hyperlinear

**State of the build.** The main proof was compiled under Lean 4.32.0. This package uses Lean 4.37.0. The second
build compiled 69 of its 72 files and stopped at one line of `Compare.lean`, which is repaired here. There is no complete build yet.

A group is *locally indicable* if each of its nontrivial finitely generated subgroups has a homomorphism onto the integers. A
group is *sofic* if finite pieces of it can be imitated by permutations of finite sets, and *hyperlinear* if they can be
imitated by unitary matrices of finite size. Sofic groups are hyperlinear. This package proves that there is a finitely
generated group that is locally indicable and not hyperlinear. So it is not sofic either.

**What this rests on.** The hard part, that groups that are not sofic exist at all, is OpenAI's (August 2026). This work came
after that breakthrough and builds on it: the method goes back to that of OpenAI and of Kun and Thom. The first groups that are not
hyperlinear, as far as we know, are by Liu and by Alekseev, Liu and Thom (September 2026). The formal proof uses none of
their groups or theorems: it assumes nothing from the literature. "Not hyperlinear" is stronger than "not sofic", and only "not
sofic" was asked about.

## The question

D. Kielak and B. Sun, *Agrarian and ℓ²-Betti numbers of locally indicable groups, with a twist*, Math. Ann. 390 (2024),
3567–3619, [doi:10.1007/s00208-024-02835-7](https://doi.org/10.1007/s00208-024-02835-7), Introduction, page 3569, after Corollary 1.3:

> We remark that it is unclear whether the main result of [4] generalises our Theorem 4.4 as it is currently unknown if
> locally indicable groups are sofic.

Here [4] is L. Boschheidgen and A. Jaikin-Zapirain, *Twisted ℓ²-Betti numbers of sofic groups*, arXiv:2201.03268. The sentence
is a remark in an introduction, not a numbered question. It is in the journal version and not in arXiv:2112.07394v2. The answer
is no: locally indicable groups need not be sofic. We do not discuss what follows for the two theorems that the sentence compares.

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

A note for experts. Zeng's groups contain an infinite group with property (T). An infinite group with this property is finitely
generated and has no homomorphism onto the integers, so no group that contains one is locally indicable. The same holds for the
groups of Theorem A of Kun and Thom, and for the group of Fournier-Facio, which has property (T) itself. For the two
hyperbolic groups we do not know whether they are locally indicable. Douglas and Mghirbi ask this about OpenAI's group (Question (3)
in their Section 7) and call it open; Sandhu and Thom do not discuss it. If one of these groups is locally indicable, then it is
a locally indicable group that is not sofic, and it was there before ours. It is not known either whether these two groups are
hyperlinear, so "not hyperlinear" would not follow.

We searched arXiv and the web on 16 December 2026, and the lists of papers that cite 15 related papers. We found no earlier
answer to the question. MathOverflow was not covered. A search can miss work, and no claim of priority is made.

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

Claude (Anthropic), working as Claude Code agents under the author's direction, found the argument and wrote the Lean proof and
all text, this file included. The result was first committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026 (commit `1c4d09fc7`), with a
different group. The group used here and its Lean proof for Lean 4.32.0 were committed on the same day (commits `164835beb`,
`d6e5d67ee`). Separate AI agents checked the written proof. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
