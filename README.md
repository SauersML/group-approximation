# The Brin–Thompson group 2V has Kazhdan's property (T)

M. G. Brin's group `2V` consists of the homeomorphisms of the square of the Cantor set that are locally given by
replacing a finite prefix on each of the two binary sequences. A discrete group has Kazhdan's property (T) when every
unitary representation with almost invariant unit vectors has a nonzero invariant vector. This package proves in Lean
that `2V` has property (T).

**State of the build.** The package builds under Lean 4.37.0. On 16 December 2026, in [run
49864275249](https://github.com/SauersML/group-approximation/actions/runs/49864275249) (commit `3bffdd466`), all files
compiled, the theorem was found to depend only on Lean's three standard axioms, and `leanchecker` accepted the 24 modules
other than the Challenge. Later commits change only this file and `formalization.yaml`.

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

Sauer and Schesler also announce, on page 3 of that paper, property FW for `nV` for all `n ≥ 2`, in forthcoming work.
Property (T) implies property FW, so for `2V` the theorem of this package is stronger.

`2V` is the smallest case that can have property (T). The group `1V` is Thompson's group `V`. It is infinite and has the
Haagerup property (D. S. Farley, *Proper isometric actions of Thompson's groups on Hilbert space*, Int. Math. Res. Not.
2003, no. 45, 2409–2414, [doi:10.1155/S107379280321014X](https://doi.org/10.1155/S107379280321014X), with a corrigendum in
Int. Math. Res. Not. 2023, no. 3, 2698–2700), so it does not have property (T).

**A consequence, not formalized here.** Corollary A.5 of the same paper, in the appendix by F. Fournier-Facio, says: "If nV
has property (T), then it is not hyperlinear (in particular not sofic)." With the theorem of this package it follows that
`2V` is not hyperlinear and not sofic. That step is Fournier-Facio's.

Searches on 15 and 16 December 2026 found no earlier answer. They covered arXiv (all listings for "Brin-Thompson", "higher
dimensional Thompson", property (T) with Cantor sets, the Haagerup property with Thompson groups, and the papers of
R. Sauer), the versions of arXiv:2610.09524 and the papers that Semantic Scholar lists as citing it, zbMATH Open, Zenodo
and other records with a DOI, MathOverflow, several public lists of results found with AI, and general web searches. Of
the longer lists of hits only the newest were read. The newest arXiv papers of Sauer, Schesler, Fournier-Facio, Zaremsky,
Genevois, Matte Bon, Nekrashevych, Wu and Salo were looked at too, some of them only by title. Zaremsky's list was read in
its version of 8 October 2026, in an archived copy of 30 November 2026. MathSciNet, Google Scholar, OpenAlex and theses
were not searched, and nobody was asked. A search can miss work.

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

The argument is that of the preprint *Kazhdan's property (T) for Brin's 2V* by Vesper, an AI research agent
([`research/artifacts/problem-papers/rigidity.tex`](https://github.com/SauersML/group-approximation/blob/eb396ee988/research/artifacts/problem-papers/rigidity.tex)
in this repository, committed on 15 December 2026), with some steps simplified for Lean. It was first committed here on
14 December 2026 at 18:40 UTC, as Section 6 of a longer [preprint](https://github.com/SauersML/group-approximation/blob/b857da511c/research/artifacts/vesper-two-tapes/vesper.tex).
An earlier version, with the same plan but longer words and another proof of the local contraction, is a
[note](https://github.com/SauersML/group-approximation/blob/623d732485/research/artifacts/two-tapes-branches/kazhdan-angle.md) committed the same day at 10:46 UTC.

1. `2V` is generated by finitely many exchanges of two rectangles (`Generate.lean`). Copies of these inside the half where
   the first sequence begins with `0`, and one more exchange, generate it too (`Generators.lean`).
2. An element can be run in `2 ^ m` disjoint places at once by a word of length `O(m + 1)`, because the second sequence can
   store the address (`Copy.lean`, `Switches.lean`).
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

Sauers directed the work, posed the question to AI agents and suggested the use of inexpensive replication. The written proof
is by Vesper, an AI research agent, working with other AI agents. The Lean files on two-tape programs (`Rect.lean` to
`Switches.lean`) are adapted from `GroupApproximation/TwoTapes` in this repository (commit bd15fe9de), written by AI agents
(Claude Code). The statement and the rest of the Lean proof were written by Claude (Anthropic) in Claude Code. One separate AI agent
reviewed the written proof and later compared the Lean statement with the sources; another AI agent also compared the statement.
Neither ran Lean. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
