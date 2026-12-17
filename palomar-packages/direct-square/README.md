# A nontrivial finitely presented group isomorphic to its direct square

There is a group `G`, not trivial, with finitely many generators and finitely many relations, that is
isomorphic to `G × G`. One can take the Steinberg group `G = St_5(R)` of a certain ring `R`, which has finitely
many generators and relations and is itself isomorphic to `R × R`.

**Answered by Wei Ji and Jiang Yang (preprint, 14 December 2026). We found another proof two days later, without
knowing theirs.** So the statement of this package is not new. Their paper is *A
universal finitely presented Kazhdan group isomorphic to its direct square*,
[DOI 10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080). Their theorem is stronger: their second group
contains every finitely presented group. Both proofs use the Steinberg group of a finitely presented ring isomorphic to
its square, but the rings are different. This package adds a second proof, with a different ring, and the
formalization in Lean.

Finitely generated groups isomorphic to their direct square are old: Tyrer Jones 1974, Meier 1982. For
finitely generated groups the step from the ring to the group is due to Chifan, Drimbe and Ioana,
[arXiv:2612.06551](https://arxiv.org/abs/2612.06551). For the weaker form, `G`
isomorphic to `G × H` with `H` nontrivial, Hirshon announced a finitely presented example in 1986 (a note added in proof,
J. Algebra 99, 232–238, reported in Zbl 0597.20027). We found no publication of it, and Hirshon lists the question as
open in 1992, 1994 and 2002.

## What this builds on

* **The question** is Problem FP2 of the list that Gilbert Baumslag, Alexei G. Myasnikov and Vladimir Shpilrain started. We do not know
  the year in which it was put there; the page was read on 16 December 2026. Francesco Fournier-Facio posed the weaker question of
  the Kourovka Notebook (edition of 2026), and Danuta Kołodziejczyk the one on weakly Hopfian groups (2014).
* **Wei Ji and Jiang Yang answered this before us.** Their Theorem A gives an infinite finitely presented group `G ≅ G × G`,
  and their Theorem B one that contains every finitely presented group. So their result is stronger than the one here. Two
  AI referees and two AI agents of this project read the paper, three of them all of it and one the proof of Theorem A, and
  found no gap. No human expert has checked it for us. It cites a theorem of Krstić and McCool (see below) that we know only
  through quotations. The answer does not depend on it: for rank at least 5 what is needed is proved here.
* **The two proofs side by side.** Both take a finitely presented ring `R ≅ R × R`, not zero, and then its Steinberg group:
  `St_4(R)` there, `St_5(R)` here. In both, a central element cuts `R` into two halves, and substitutions show that each
  half is `R` again. The rings are not isomorphic. Theirs is an algebra over the field with two elements, made from three
  commuting families of Leavitt relations and modelled on deleting the first digit of a binary sequence. In ours 2 is
  invertible, and it comes from a group of triangular matrices.
* **Finitely generated groups `G ≅ G × G` are old:** J. M. Tyrer Jones, *Direct products and the Hopf property*, J. Austral.
  Math. Soc. 17 (1974), 174–196, Theorem B; D. Meier, *Non-Hopfian groups*, J. London Math. Soc. (2) 26 (1982), 265–270. The
  background page of the World of Groups list says that the groups of Tyrer Jones are not finitely presented.
* **Near it:** G. Baumslag and C. F. Miller, *Some odd finitely presented groups*, Bull. London Math. Soc. 20 (1988), 239–244,
  have a finitely presented group that maps onto its direct square. R. Hirshon and D. Meier, *Groups with a quotient that
  contains the original group as a direct factor*, Bull. Austral. Math. Soc. 45 (1992), 513–520, treat related groups and list
  the question as open.
* **From a ring to a group:** I. Chifan, D. Drimbe and A. Ioana, [arXiv:2612.06551](https://arxiv.org/abs/2612.06551)
  (3 December 2026), Section 5, take a finitely generated ring isomorphic to its square and pass to 3 by 3 elementary
  matrices. They do not discuss finite presentation. The same step is used here, with Steinberg groups.
* **What is ours** is a second finitely presented ring `R ≅ R × R`, a written-out proof that the group is finitely
  presented for rank at least 5, and the proof in Lean. The idea for the ring is
  short: put one central element of order 2 of a group ring equal to -1, and another one splits the ring into two copies
  of itself.
* **The Steinberg group of a finitely presented ring is finitely presented.** In print this is due to S. Krstić and J.
  McCool, *Presenting GL_n(k<T>)*, J. Pure Appl. Algebra 141 (1999), 175–183, for rank at least 4. This package does not use
  their theorem. It proves what it needs, for rank 5: `steinberg_isFinitelyPresented` in `Main.lean`, from
  `WordGroup.steinbergFreeAlgebra_isFinitelyPresented` in `FreeRing.lean` (free rings) and
  `SteinbergGroup.ringMap_ker_isFinitelyNormallyGenerated_of_ker_eq_span` in `SteinbergQuotient.lean` (quotients). A proof
  in words, for rank at least 5, is Lemma 4 of the page named below.
* **It is not far from print.** Y. de Cornulier, [arXiv:math/0502140](https://arxiv.org/abs/math/0502140), has finitely
  presented groups with the centre and the automorphisms that this idea needs; they are variants of a group of H. Abels (1979). With
  this, the theorem of Krstić and McCool and the idea above, the answer takes about a dozen lines. The proof in this
  package uses neither of the two theorems.
* **An announcement of 1986.** R. Hirshon's paper *Finitely generated groups L with L ≈ L × M, M ≠ 1, M finitely presented*,
  J. Algebra 99 (1986), 232–238, has a note added in proof. According to the review (B. H. Neumann, Zbl 0597.20027) it
  promises such a group `L` that is itself finitely presented. As the title says, this is the weaker form `G ≅ G × H`, and
  not FP2. **We have not seen the note ourselves.** As another reader of the paper quotes it to us, it refers to an abstract in
  the Notices of the AMS, March 1986, with a presentation on 2 generators and 28 relations. We found neither this abstract
  nor any published presentation or proof. Hirshon still lists the question as open in 1992 (with Meier, p. 513), in 1994
  (J. Algebra 167) and, according to its review, in 2002 (*Misbehaved direct products*, Expo. Math. 20).
  Ji and Yang report that Hirshon recalls the question once more in 2020 (a chapter with the same title, De Gruyter, p. 85).

On 16 December 2026 we made about 60 web searches (web, arXiv, Zenodo, papers that cite the ones above) and looked into the
current Kourovka Notebook and into the public list of results of the [Nilradical](https://nilradical.ai/results/)
project, which has answered many Kourovka problems; 21.47 is not on it. These searches missed the
preprint of Ji and Yang, which we found later on the same day; so they were not complete. MathSciNet and Google
Scholar were not searched. Of the older papers we have read the one of Hirshon and Meier (1992); the others of Hirshon
and those of Tyrer Jones, Meier, Baumslag and Miller, Abels, and Krstić and McCool we know only through reviews,
quotations and extracts. Lean 4 and Mathlib, with the work of all their contributors, carry the formal proof. We claim no approval by
anybody cited here.

## The question

*Open problems in combinatorial group theory* (World of Groups), a list started by G. Baumslag, A. G. Myasnikov
and V. Shpilrain, section "Finitely presented groups",
[Problem FP2](https://shpilrain.ccny.cuny.edu/gworld/problems/probFP.html):

> Can a non-trivial finitely presented group be isomorphic to its direct square?

The answer is yes, first by Ji and Yang. This is what the package proves again, in Lean.

The answers to two weaker questions follow from it. The theorem of Ji and Yang covers
them too. R. Hirshon announced a finitely presented example of the weaker kind in 1986 (see below).

* *The Kourovka Notebook*, [arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300) (14 December 2026), Problem 21.47,
  posed by F. Fournier-Facio: "(Well-known problem). Does there exist a finitely presented group G such that
  G ≅ G × H for some non-trivial group H?" Take `H = G`. R. Hirshon called this "an unsolved problem which has been
  around for a long time" (J. Algebra 167 (1994), 284–290; quoted from
  [arXiv:2106.13567](https://arxiv.org/abs/2106.13567), Section 6.3).
* D. Kołodziejczyk, [arXiv:1411.1032](https://arxiv.org/abs/1411.1032), Problem 2: "Does there exist a finitely presented
  group which is not weakly Hopfian?" Not weakly Hopfian means `G = K ⋊ H` with `H` isomorphic to `G` and `K` not
  trivial. Problem 3 there, which also asks for a finite aspherical presentation, is not answered, and a group
  isomorphic to its square cannot answer it: it would contain `ℤ³`, but have cohomological dimension at most 2.
  **Problem 2 was answered earlier, by another group:** a proof in Lean by bufoproover, sent in by deetilya, was merged on Left to
  Solve on 9 December 2026 ([pull request 235154](https://github.com/lefttosolve2/open-math-agents/pull/235154), for
  [MathOverflow 283336](https://lefttosolve.com/p/mo-283336)). It has one finitely presented group `P` with homomorphisms
  `f, g : P → P` such that `g ∘ f` is the identity and `g` is not injective. An AI agent of this project read the statement and the end of
  the proof and did not run it.

## The statement

[`DirectSquare/Challenge.lean`](DirectSquare/Challenge.lean) states the result with Mathlib's own notions and
makes no definition: there is a group `G` with

1. `Group.IsFinitelyPresented G`: a surjective homomorphism from a free group on finitely many letters to `G`,
   whose kernel is the normal closure of a finite set;
2. `Nontrivial G`: two different elements;
3. `Nonempty (G ≃* G × G)`: an isomorphism from `G` to its direct square.

There is no difference from the printed question. The theorem says that such a group exists and not which one.

## The proof

    R has generators 1/2 and nine units  a, b, u, r, t, c, v, d, w

                               R
               y is central,  y·y = 1,  1/2 ∈ R
                               |
                cut with (1+y)/2 and (1−y)/2
                      /                 \
              y becomes 1            y becomes −1
              d ↦ d·d                d ↦ d·d·c
              this is R again        this is R again

**The ring** (`Relations`, `Letters`, `PresentedRing`). Think of upper triangular matrices of size 5 over `ℤ[1/2]`. The
letters `a, b, u` are three matrices with a single entry 1 above the diagonal, `(c, v)` and `(d, w)` belong to the fourth and fifth
column, and `r, t` are diagonal matrices that halve or double. So `t⁻¹ d t` is "half of `d`": its square is `d`. The ring
`R` has the generators `1/2` and these nine units, with 27 relations between them. One of them says that the
commutator of `u` and half of `c` is `-1`. Another one says that `u` and `d` commute, so the commutator

    y = [u, half of d]

satisfies `y·y = 1`. It can also be written as `[half of u, d]`, and comparing the two forms shows that `y` commutes
with all letters.

**The splitting** (`Split`). Replace `d` by `d·d` and `w` by `w·w`. All relations still hold, half of `d` becomes `d`, and `y`
becomes 1. Now replace `d` by `d·d·c` and `w` by `w·w·v`. Again all relations hold, but half of `d` becomes `d` times half of `c`, and `y`
becomes -1. This gives two surjective homomorphisms from `R` to `R`. Halving `d` goes back, up to the elements killed by `1+y`
or by `1−y`. So together the two maps are an isomorphism from `R` to `R × R`.

**`R` is not zero** (`Model`). It acts on the functions `f(p, q)` of two real variables: `a` multiplies by
`exp(2πip)`, `u` multiplies by `exp(2πiq)`, `b, r, t, c, v` change the variables, and `d, w` do nothing. Half of `c` moves `q` by
`1/2`, and `exp(2πi/2) = -1`.

**The group** (`Steinberg`, `SteinbergProduct`, `Main`). The Steinberg group of a product of two rings is the
product of their Steinberg groups. So `St_5(R) ≅ St_5(R × R) ≅ St_5(R) × St_5(R)`. It is not trivial, because the element
`x₁₂(1)` acts as an elementary matrix.

**It is finitely presented** (`WordGroup`, `FreeRing`, `SteinbergQuotient`). For the free ring on a finite alphabet, take
only the generators `xᵢⱼ(1)` and `xᵢⱼ(letter)` and finitely many relations. Longer words are iterated commutators, and the
relations of the Steinberg group follow for them by induction; each step needs a fifth index. Passing to a quotient by finitely many
relations of the ring adds finitely many relations of the group.

The [page of the written proof](https://github.com/SauersML/group-approximation/blob/main/research/fp-group-isomorphic-to-its-direct-square-proof.md)
has the same idea with a group of matrices in place of the 27 relations.

## Checking it

**This package has not been compiled yet.** Its first build under Lean 4.37.0 is pending.

`comparator-direct-square.json` names the compared theorem. The workflow `Palomar package` builds the package and
prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed). It compares the Challenge with
the Solution as the registry does, and checks every proof of the package again in Lean's kernel; Mathlib is not checked again. When the
commit message asks for it, it also runs the complete Palomar preflight. `DirectSquare/ModelTests.lean` shows what happens
without the words "nontrivial" and "finitely presented", and is not part of the statement. `Solution.lean` also contains the
weaker statement of Kourovka 21.47, which is not compared.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text, this file included. The AI systems
used are not named here. The written proof was first committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026 (commit
`729f7a5c6`). Four AI agents read it and found it correct; two of them supplied the proof of one lemma, on finite
presentation in rank 5. The proof in Lean replaces the group of matrices by the list of relations. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
