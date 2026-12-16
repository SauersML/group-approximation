# A nontrivial finitely presented group isomorphic to its direct square

There is a group `G`, not trivial, with finitely many generators and finitely many relations, that is
isomorphic to `G × G`. One can take the Steinberg group `G = St_5(R)` of a certain ring `R`, which has finitely
many generators and relations and is itself isomorphic to `R × R`.

A preprint by Wei Ji and Jiang Yang, "A universal finitely presented Kazhdan group isomorphic to its direct square"
([doi 10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080), registered 14 December 2026), probably
answers this question before us. We have not been able to read it yet.

## The question

*Open problems in combinatorial group theory* (World of Groups), a list started by G. Baumslag, A. G. Myasnikov
and V. Shpilrain, section "Finitely presented groups",
[Problem FP2](https://shpilrain.ccny.cuny.edu/gworld/problems/probFP.html):

> Can a non-trivial finitely presented group be isomorphic to its direct square?

The theorem answers it: yes. **This is all that the package claims.**

Two weaker questions follow from it. We do not claim to be the first to answer them, because an example of the
weaker kind was announced in 1986 (see below).

* *The Kourovka Notebook*, [arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300) (14 December 2026), Problem 21.47,
  posed by F. Fournier-Facio: "(Well-known problem). Does there exist a finitely presented group G such that
  G ≅ G × H for some non-trivial group H?" Take `H = G`. R. Hirshon called this "an unsolved problem which has been
  around for a long time" (J. Algebra 167 (1994), 284–290; quoted from
  [arXiv:2106.13567](https://arxiv.org/abs/2106.13567), Section 6.3).
* D. Kołodziejczyk, [arXiv:1411.1032](https://arxiv.org/abs/1411.1032), Problem 2: "Does there exist a finitely presented
  group which is not weakly Hopfian?" Not weakly Hopfian means `G = K ⋊ H` with `H` isomorphic to `G` and `K` not
  trivial. Problem 3 there, which also asks for a finite aspherical presentation, is not answered, and a group
  isomorphic to its square cannot answer it: it would contain `ℤ³`, but have cohomological dimension at most 2.

## What was known, and how much is new

* **Finitely generated groups `G ≅ G × G` are old:** J. M. Tyrer Jones, *Direct products and the Hopf property*, J. Austral.
  Math. Soc. 17 (1974), 174–196; another one is due to D. Meier (1982). The background page of the list says that the groups of Tyrer Jones are not
  finitely presented.
* **From a ring to a group:** I. Chifan, D. Drimbe and A. Ioana, [arXiv:2612.06551](https://arxiv.org/abs/2612.06551)
  (3 December 2026), Section 5, take a finitely generated ring isomorphic to its square and pass to 3 by 3 elementary
  matrices. They do not discuss finite presentation. The same step is used here, with Steinberg groups.
* **New, as far as we know, is the finitely presented ring.** The idea is short: put one central element of
  order 2 of a group ring equal to -1, and another one splits the ring into two copies of itself.
* **It is not far from print.** Y. de Cornulier, [arXiv:math/0502140](https://arxiv.org/abs/math/0502140), has finitely
  presented groups with the centre and the automorphisms that this idea needs; they are variants of a group of H. Abels (1979). S.
  Krstić and J. McCool (J. Pure Appl. Algebra 141 (1999), 175–183) proved that Steinberg groups of rank at least 4 over
  finitely presented rings are finitely presented. With these two theorems and the idea above the answer takes about a
  dozen lines. The proof in this package uses neither theorem.
* **An announcement of 1986.** According to its review (B. H. Neumann, Zbl 0597.20027), R. Hirshon's paper in J. Algebra 99
  (1986), 232–238, has a note added in proof that promises a finitely presented `G ≅ G × H` with `H ≠ 1` in a later
  publication. That would answer the weaker questions, not FP2. **We have not seen this note**, and we found no such
  publication. Hirshon calls the question unsolved in 1992 (with Meier) and in 1994.

On 16 December 2026 we made about 60 web searches (web, arXiv, Zenodo, papers that cite the ones above) and looked into the
current Kourovka Notebook. These searches missed the preprint named at the top. MathSciNet and Google Scholar were not searched. The
papers of Hirshon, Tyrer Jones, Meier, Abels, and Krstić and McCool we know only through quotations and extracts.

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

`comparator-direct-square.json` names the compared theorem. The workflow `Palomar package` builds the package and
prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed); when the commit
message asks for it, it also runs the complete Palomar preflight. `DirectSquare/ModelTests.lean` shows what happens
without the words "nontrivial" and "finitely presented", and is not part of the statement. `Solution.lean` also contains the
weaker statement of Kourovka 21.47, which is not compared.

## How it was made

Claude (Anthropic), working as Claude Code agents under the author's direction, found the argument and wrote the
Lean proof and all text, this file included. The written proof was first committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026 (commit
`729f7a5c6`). Four AI agents read it and found it correct; two of them supplied the proof of one lemma, on finite
presentation in rank 5. The proof in Lean replaces the group of matrices by the list of relations. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
