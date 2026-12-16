# The Brin–Thompson group 2V has Kazhdan's property (T)

AI agents, directed by Sauers, found the proof and wrote the Lean code and this text. No human expert has reviewed it.

M. G. Brin's group `2V` consists of the homeomorphisms of the square of the Cantor set that are locally given by
replacing a finite prefix on each of the two binary sequences. A discrete group has Kazhdan's property (T) when every
unitary representation with almost invariant unit vectors has a nonzero invariant vector. This package proves in Lean
that `2V` has property (T).

**State of the build.** The package builds under Lean 4.37.0. On 16 December 2026, in [run
49864275249](https://github.com/SauersML/group-approximation/actions/runs/49864275249) (commit `3bffdd466`), all files
compiled, the theorem was found to depend only on Lean's three standard axioms, and `leanchecker` accepted the 24 modules
other than the Challenge. Later commits change the texts and the proofs of three small lemmas that stand in both
`Challenge.lean` and `Defs.lean` (`prepend_append`, `exists_prepend`, `IsLocalReplacement.mul`). No definition and no
statement was changed.

## The question

R. Sauer and E. Schesler, with an appendix by F. Fournier-Facio, *Higher Brin–Thompson groups are Kazhdan*,
[arXiv:2610.09524v2](https://arxiv.org/abs/2610.09524v2) (10 October 2026), Section 1, Question 1.3:

> **Question 1.3.** Does the Brin–Thompson group 2V have property (T)?

The answer is yes.

What was known: Theorem 1.1 of that paper gives property (T) for `nV` for all sufficiently large `n`, without a bound
for `n`. The same question for `2V` is printed in Oberwolfach Report 8/2026, *Median Geometry and Applications*,
[doi:10.4171/OWR/2026/8](https://doi.org/10.4171/OWR/2026/8), p. 532, Problem 9 (Genevois), Question i): "Does 2V admit an action
with unbounded orbits on some median graph? Does it satisfy Kazhdan's property (T)?". M. C. B. Zaremsky's list *Some open
problems* (version of 8 October 2026, [archived copy](https://web.archive.org/web/20261130033414/https://zaremsky.github.io/open_problems.pdf)),
Section 2, Problem 7, asks about the Haagerup property and property (T) for `nV`, `n ≥ 2`. The update there says: "They have
property (T) (and are non-sofic!) for large enough n", and names arXiv:2610.09524. So it leaves the case `n = 2` open.
F. Fournier-Facio, X. Wu and M. C. B. Zaremsky, [arXiv:2603.24687v2](https://arxiv.org/abs/2603.24687v2) (2 April 2026),
p. 31, write: "as far as we know, the Haagerup and Kazhdan properties are open for 2V".
On 16 December 2026 version 2 was still the current version of arXiv:2610.09524, and Question 1.3 is printed there as a
question.

Sauer and Schesler also announce, on page 3 of that paper, property FW for `nV` for all `n ≥ 2`, in forthcoming work that builds
on a result of N. Matte Bon, V. Nekrashevych and T. Zheng. Property (T) implies property FW, so for `2V` property FW also follows
from the theorem of this package; the announced result is for all `n ≥ 2`.

O. Tanner, *Topological full groups*, PhD thesis, University of Glasgow, 2024, [theses.gla.ac.uk/84586](https://theses.gla.ac.uk/84586/),
p. 87, Question 4.5.3, asks: "Does 2V₂,₁ have the Haagerup property?" The group with these indices is `2V`. It is infinite, and an
infinite discrete group with property (T) does not have the Haagerup property. So the answer is no, and the same holds for the
question about the Haagerup property in Zaremsky's list, for `n = 2`. This step is not formalized here.

`2V` is the smallest case that can have property (T). The group `1V` is Thompson's group `V`. It is infinite and has the
Haagerup property (D. S. Farley, *Proper isometric actions of Thompson's groups on Hilbert space*, Int. Math. Res. Not.
2003, no. 45, 2409–2414, [doi:10.1155/S107379280321014X](https://doi.org/10.1155/S107379280321014X), with a corrigendum in
Int. Math. Res. Not. 2023, no. 3, 2698–2700), so it does not have property (T).

**A consequence, not formalized here.** Corollary A.5 of the same paper, in the appendix by F. Fournier-Facio, says: "If nV
has property (T), then it is not hyperlinear (in particular not sofic)." With the theorem of this package it follows that
`2V` is not hyperlinear and not sofic. That step is Fournier-Facio's. It uses Theorem A.4 there, which is Corollary D of
V. Alekseev, J. Liu and A. Thom, [arXiv:2609.37761](https://arxiv.org/abs/2609.37761). For soficity Sauer and Schesler note the same
step themselves, on page 4, from a criterion of OpenAI.

Searches on 15 and 16 December 2026 found no earlier answer. The first covered arXiv (all listings for "Brin-Thompson", "higher
dimensional Thompson", property (T) with Cantor sets, the Haagerup property with Thompson groups, and the papers of
R. Sauer), the versions of arXiv:2610.09524 and the papers that Semantic Scholar lists as citing it, zbMATH Open, Zenodo
and other records with a DOI, MathOverflow, several public lists of results found with AI, and general web searches. Of
the longer lists of hits only the newest were read. The newest arXiv papers of Sauer, Schesler, Fournier-Facio, Zaremsky,
Genevois, Matte Bon, Nekrashevych, Wu and Salo were looked at too, some of them only by title. Zaremsky's list was read in
its version of 8 October 2026, in an archived copy of 30 November 2026.

The second, on 16 December, was made by an AI agent that had not searched for this question before. It covered the web (nine
queries), arXiv (ten queries, the listings of that day in five subjects, and five days of math.GR), DataCite, OpenAlex with the
full texts it has, Crossref, HAL, zbMATH, MathOverflow and Mathematics Stack Exchange, GitHub, the Palomar registry (all of
math.GR and class 22D), public lists of results found with AI, and Tanner's thesis. The two papers that OpenAlex lists as citing
arXiv:2610.09524 (K. Ersoy, arXiv:2610.42140; C. Bruce and T. Takeishi, arXiv:2612.03189) use it only for large `n`.

Not searched: MathSciNet, Google Scholar, X, Zulip, other theses and unpublished work; nobody was asked. Files on Zenodo could
not be opened by our programs. One of them, M. Lupini, *Strong ergodicity of topological full groups on atomic orbits*
([zenodo.25150456](https://doi.org/10.5281/zenodo.25150456), 13 December 2026), was read in full on 16 December, in a copy sent to
us. It mentions Brin–Thompson groups, and property (T) in a theorem that it quotes, but says nothing on property (T) of these
groups. A search can miss work.

## What this builds on

This section names, for the question, for every definition and for every step of the proof, whose idea it is, where it is
printed, and whether the argument here is the same or only similar. The written proof does not
name the nearest printed arguments for its steps; they were looked up afterwards, for this section. All papers named here
were opened, except where it says otherwise.

**The question.** It is answered here as R. Sauer and E. Schesler print it (Question 1.3), but it is older. On page 3 they name the
places where property (T) of these groups was open before: A. Genevois's own list of questions (not opened), M. C. B. Zaremsky's
list (Problem 7), the Oberwolfach report (Problem 9, Genevois), and the paper of Fournier-Facio, Wu and Zaremsky. The question
about the Haagerup property is in Zaremsky's list and in O. Tanner's thesis.

**The group.** `2V` was introduced by M. G. Brin, *Higher dimensional Thompson groups*, Geom. Dedicata 108 (2004), 163–192,
[arXiv:math/0406046](https://arxiv.org/abs/math/0406046), Section 2. The same paper proves that `2V` is simple (Theorem 1) and
finitely generated (Proposition 6.2).

**Property (T).** It was introduced by D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
subgroups*, Funct. Anal. Appl. 1 (1967), 63–65 (not opened). The definition by Kazhdan pairs used here is that of
B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press, 2008, Definitions 1.1.1 and 1.1.3.

**The cases before.** Sauer and Schesler proved property (T) for `nV` for all sufficiently large `n` (Theorem 1.1 of their
paper). As far as we know, they were the first to show that groups of this family can have it. Their proof is a different one,
inspired, as they write, by M. Nitsche's argument for `Aut(F_n)`: it argues by contradiction, with a limit of affine isometric
actions. It is not used here. That `1V` does not have property (T) follows from Farley's theorem, quoted above (neither
that paper nor its corrigendum was opened). B. Hughes, *Local similarities and the Haagerup property*,
[arXiv:0804.0610](https://arxiv.org/abs/0804.0610), recovers that theorem by an extension of Farley's method (Theorem 1.1 with
Example 4.1).

**The steps of the proof.**

1. *Exchanges of two rectangles generate `2V`.* This is Brin's theorem: M. G. Brin, *On the baker's map and the simplicity of the
   higher dimensional Thompson groups nV*, Publ. Mat. 54 (2010), 433–439, [arXiv:0904.2624](https://arxiv.org/abs/0904.2624),
   Theorem 1. The main point, that the baker's map is a product of exchanges, is Lemma 1 there. M. Quick, *Permutation-based
   presentations for Brin's higher-dimensional Thompson groups nV*, [arXiv:1901.04409](https://arxiv.org/abs/1901.04409),
   Theorem 1.1, gives a presentation of `nV` on the exchanges, after work of C. Bleak and M. Quick on Thompson's group `V`. Its
   relation (4), that an exchange is the product of the exchanges of the matching halves, is used here. The Lean proof follows
   the same idea with its own computations. That finitely many exchanges are enough is known too: Sauer and
   Schesler, Lemma 5.1 (p. 15), give 28 exchanges that generate `2V`, by way of the three generators in Theorem 1.2 of Quick's
   paper. The proof here is another one.
   That a copy of the group inside one half, with little more, generates the whole group is an argument of F. Fournier-Facio, in
   the appendix of the paper of Sauer and Schesler (proof of Corollary A.5, pp. 24–25). There a copy of `nV` and two more elements
   generate `nV`. The written proof here argues in the same way, with one exchange in place of the two elements: correct the
   given element inside the copy so that it fixes a small set, and conjugate the result into the copy. It does not name
   Fournier-Facio for this; the credit is given here. The Lean proof reaches the statement by splitting exchanges.
2. *One short word runs an element in `2 ^ m` places at once.* The nearest argument in print is by J. Burillo and S. Cleary,
   *Metric properties of higher-dimensional Thompson's groups*, Pacific J. Math. 248 (2010), 49–62,
   [arXiv:0810.3926](https://arxiv.org/abs/0810.3926), proof of Theorem 5.1. They conjugate one element by the `n`-th power of the
   baker's map and get an element with about `2 ^ n` pieces and length at most `2n + 1`. It is the same idea, for one element that
   changes only one tape, and with another aim, distortion. Here it is needed for every element, also for those that
   change both tapes. That the baker's map moves one symbol from one sequence to the other is Lemma 8.1 of Brin's paper of
   2004, which calls it well known. J. Belk and C. Bleak, *Some undecidability results for asynchronous transducers and the
   Brin–Thompson group 2V*, [arXiv:1405.0982](https://arxiv.org/abs/1405.0982), Theorem 4.2, use the two sequences as the two halves
   of the tape of a Turing machine.
   That many commuting elements can be had at the price of a few was used for property (T) before, in similar ways: M. Kassabov,
   *Kazhdan constants for SL_n(Z)*, [arXiv:math/0311487](https://arxiv.org/abs/math/0311487), Corollary 5.6 (page 13) and the proof
   of Lemma 7.2 (page 17), for whole blocks of commuting elementary matrices, and Sauer and Schesler, Definition 2.3, where a product of two generators is conjugate
   to one of them.
3. *Many commuting copies give an estimate.* Similar, not the same: M. Kaluba, D. Kielak and P. W. Nowak, *On property (T) for
   Aut(F_n) and SL_n(Z)*, Ann. of Math. 193 (2021), 539–562, [arXiv:1812.03456](https://arxiv.org/abs/1812.03456), Lemma 3.6, and
   M. Nitsche, *A computer-free property (T) proof for high-rank Aut(F_n)*, Bull. London Math. Soc. 58 (2026), e70334,
   [arXiv:2312.13917](https://arxiv.org/abs/2312.13917), p. 5, use that commuting generators contribute with a favourable sign, and
   that there are more and more commuting pairs as the rank `n` grows. Here the group stays fixed, and it is the number
   of copies inside it that grows. The Bessel inequality for commuting
   involutions in this step is elementary. The averages of powers of an operator are those of the textbook proof of the
   mean ergodic theorem.
4. *The remaining errors are nearly orthogonal.* Similar, not the same: Sauer and Schesler, Lemma 3.4 (i) (p. 8), which is similar,
   as they write, to Lemma 2 of Nitsche's paper (p. 4). There, in a limit for `n → ∞`, elements that belong to disjoint sets of
   indices move the base point in perpendicular directions. Here `n = 2` is fixed, and there is a bound in place of the limit.
   Also similar: J. Dymara and T. Januszkiewicz, *Cohomology of buildings
   and of their automorphism groups*, Invent. Math. 150 (2002), 579–627, proved property (T) by near orthogonality of subspaces
   (not opened; described on pages 3 and 4 of the next paper). M. Ershov and A. Jaikin-Zapirain, *Property (T) for
   noncommutative universal lattices*, Invent. Math. 179 (2010), 303–347, [arXiv:0809.4095](https://arxiv.org/abs/0809.4095), and
   M. Kassabov, *Subspace arrangements and property T*, [arXiv:0911.1983](https://arxiv.org/abs/0911.1983), developed the method.
   These papers compare the spaces of vectors fixed by a few subgroups. Here only the displacements of one vector in `2 ^ r`
   places are compared.
5. *Halving the displacement again and again leads to an invariant vector.* This is a known argument. The nearest printed form
   we know is Theorem A.1 of B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*,
   [arXiv:0710.4593](https://arxiv.org/abs/0710.4593), p. 12. It says that a finitely generated group has property (T) if there
   are constants `D` and `λ < 1` such that, in every isometric action on a Hilbert space, each point `x` of energy `E` has a point
   of energy at most `λE` within `D√E`. (The energy is the sum of the squares of the distances from `x` to its images under the
   generators.) The paper calls the theorem a very weak version of some results of D. Fisher and G. A. Margulis. These two authors,
   *Almost isometric actions, property (T), and local rigidity*,
   [arXiv:math/0312386](https://arxiv.org/abs/math/0312386), Theorem 2.1 and page 9, iterate one fixed average of group elements in
   just this way. They start from property (T) and obtain the average; here the average is built by hand and
   property (T) is the result. In another form the argument is Lemma 3.3 of Y. Stalder, *Fixed point properties in the space of
   marked groups*, [arXiv:0803.2592](https://arxiv.org/abs/0803.2592), which, as it says there, was directly inspired by Lemma 6.3 of
   Y. Shalom, *Rigidity of commensurators and irreducible lattices*, Invent. Math. 141 (2000), 1–54. Stalder also points to
   Proposition 4.1.1 of N. J. Korevaar and R. M. Schoen, *Global existence theorems for harmonic maps to non-locally compact
   spaces*, Comm. Anal. Geom. 5 (1997), 333–387, page 382; Proposition 4.2.1 there, page 385, is nearer to this step. (Shalom's
   paper was not opened.)

**After the theorem.** The Lean statement answers Question 1.3 directly, so no further theorem is needed for the answer. That `2V`
is then not hyperlinear and not sofic is F. Fournier-Facio's Corollary A.5. It rests on a theorem of V. Alekseev, J. Liu and
A. Thom, *Spectral gap, internality of relative commutants, and non-hyperlinear groups*, arXiv:2609.37761, Corollary D (read as
quoted in the appendix, Theorem A.4).

**Where the argument came from in this repository.** Cheap copies of `2V` appear here first in a note on matrix models of `2V`
(commit `9b94f8744e`, 14 December 2026, 08:49 UTC). The first note on property (T) (`623d732485`, 10:46 UTC) takes its first half,
the smoothing of a vector in many cheap copies, from a second note on matrix models (`870d8b61d1`, 10:14 UTC). Sauers had suggested
the use of inexpensive replication. Cheap commuting copies are also the idea of a proof in this repository that a contracting group
need not be amenable (Kourovka Notebook, Problem 16.73(b); first committed on 16 December 2026 at 12:00 UTC, `48e75682a`). The agent
that found it had read pages of this repository on the price of copying a group inside itself, which have `2V` as an example. There
the copies are made in another way, with commutators.

**Lean.** The proof is written in Lean 4 and uses the library Mathlib, the work of many contributors, above all for groups,
inner product spaces, convex sets and compact spaces.

We claim no approval by anybody cited here.

## The statement

[`Brin2vKazhdan/Challenge.lean`](Brin2vKazhdan/Challenge.lean) states the result using only Mathlib and the definitions in
that file: `theorem hasPropertyT_brinTwoV : HasPropertyT brinTwoV`.

* `brinTwoV` is the subgroup of the permutations `f` of the square `Tape × Tape`, `Tape = ℕ → Bool`, such that every point
  lies in a rectangle `(p u, q v)`, with `p`, `q` finite words and `u`, `v` arbitrary tails, on which `f` is
  `(p u, q v) ↦ (a u, b v)` for some finite words `a`, `b`.
* `HasPropertyT G` says that there are a finite set `Q` of elements and an `ε > 0` such that every unitary representation
  of `G` on a complex Hilbert space with a unit vector moved by less than `ε` by each element of `Q` has a nonzero
  invariant vector.

Differences from the printed question, all explained in the header of the file: elements are permutations that are
automatically homeomorphisms; the local definition replaces Brin's pairs of patterns (the equivalence with tables on a
finite grid is proved in `Brin2vKazhdan/ModelTests.lean`); the group is discrete, so the Kazhdan set is finite; the Hilbert
spaces lie in Lean's first universe. No explicit Kazhdan pair is given, and nothing is said about `nV` for `n ≠ 2`.

## The proof

AI agents found this proof. The argument is that of the preprint *Kazhdan's property (T) for Brin's 2V*, written by an AI
research agent (`research/artifacts/problem-papers/rigidity.tex` in this repository, commit `eb396ee988` of 15 December 2026),
with some steps simplified for Lean. It was first committed here on 14 December 2026 at 18:40 UTC, as Section 6 of a longer
preprint (commit `b857da511c`). An earlier version, with the same plan but longer words and another proof of the local
contraction, is a [note](https://github.com/SauersML/group-approximation/blob/623d732485/research/artifacts/two-tapes-branches/kazhdan-angle.md)
committed the same day at 10:46 UTC.

1. `2V` is generated by finitely many exchanges of two rectangles (`Generate.lean`). Copies of these inside the half where
   the first sequence begins with `0`, and one more exchange, generate it too (`Generators.lean`).
2. An element can be run in `2 ^ m` disjoint places at once by a word of length `O(m + 1)` (`Copy.lean`, `Switches.lean`). The
   second sequence keeps the address meanwhile, as in the word that J. Burillo and S. Cleary used for one element.
3. A Bessel inequality for commuting involutions turns this into a bounded average that halves the displacement of every
   vector under the generators inside the half (`Hull.lean`, `Cesaro.lean`, `Bessel.lean`, `Local.lean`).
4. After many such steps, an average over `2 ^ r` conjugating elements makes the extra generator move the vector little as
   well; the errors this causes for the other generators are nearly orthogonal (`Spread.lean`, `Insertion.lean`).
5. Iterating gives an invariant vector near every nearly invariant one, with constants that do not depend on the
   representation (`Spread.lean`, `Solution.lean`).

Where Lean's proof differs from the preprint: finite generation is proved directly and simplicity of `2V` is not used; the
generation by one extra exchange is proved by splitting exchanges; step 3 uses averages and a Bessel inequality with errors
in place of projections; everything takes place in real Hilbert spaces, and the complex case is reduced to it at the end.

## Checking it

`comparator-brin-2v-kazhdan.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed), checks every module except the
Challenge again in Lean's kernel with `leanchecker` (Mathlib is not checked again) and, when asked
to, runs the complete Palomar preflight. `Brin2vKazhdan/ModelTests.lean` tries every definition on
known examples and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the preprint, the Lean statement, the Lean proof and this text.
Sauers posed the question to them and suggested the use of inexpensive replication. The AI systems used are not named here.
The Lean files on two-tape programs (`Rect.lean` to `Switches.lean`) are adapted from `GroupApproximation/TwoTapes` in this
repository (commit `bd15fe9de`), also written by AI agents. One separate AI agent reviewed the written proof and later compared
the Lean statement with the sources; another AI agent also compared the statement. Neither ran Lean. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
