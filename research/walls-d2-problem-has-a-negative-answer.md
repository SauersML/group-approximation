---
rg: 2
id: walls-d2-problem-has-a-negative-answer
kind: claim
title: Some finite 3-dimensional complex that is cohomologically 2-dimensional is not homotopy equivalent to any 2-dimensional complex
distinct_from:
  relation-gap-exists-for-finite-presentations: that is the algebraic twin about numbers of relators; this is about homotopy types of complexes.
---

A finite connected CW complex `X` satisfies **D(2)** if `H_i(X~; Z) = 0` for `i > 2` and `H^3(X; M) = 0` for
every `Z[pi_1 X]`-module `M`. Wall asked in 1965 whether every such `X` is homotopy equivalent to a finite
2-complex.

**Statement.** No. Let `Gamma = <GL(2,3), t | t z t^-1 = x>` with `z = -I` and `x = diag(1,-1)`. There is a CW
complex `X` with one 0-cell, two 1-cells, two 2-cells and one 3-cell and with `pi_1(X) = Gamma` such that:
1. `X` satisfies D(2) and has the integral homology of a circle, and attaching one 2-cell to `X` gives a
   contractible complex;
2. `X` is not homotopy equivalent to any 2-complex, finite or infinite.

**Status (checked 2026-12-15).** Theorem A(a),(b) of an unrefereed preprint, cited in
`walls-d2-problem-has-a-negative-answer-citation`.

**Who was first.** The first counterexample is in a preprint of OpenAI, *A Counterexample to Wall's D(2)
Problem*, 6 October 2026, Theorem 1.1:
https://raw.githubusercontent.com/openai/math/main/preprints/A-Counterexample-to-Walls-D2-Problem-October-6-2026/wall-d2-counterexample.pdf
(SHA-256 `e34de3716e64bba49880fff61808d5065477785596703bc0debf2379ad246c0c`). Its example has infinite fundamental
group and is not homotopy equivalent to a finite 2-complex. It is unrefereed too. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one.
Its obstruction, Corollary 2.3, says: if `Y` is a finite connected 2-complex and `rho` a one-dimensional complex
representation of `pi_1(Y)` with `H_2(Y; C_rho) = 0`, then `rho` is trivial on every element of finite order.
With it, arXiv:2610.23637, Corollary B, turns the groups of `relation-gap-exists-for-finite-presentations` into
counterexamples with six cells. The example stated above is quoted because its proof uses neither of these
and it excludes infinite 2-complexes as well.

**More examples.** `weight-r-deficiency-r-groups-are-locally-indicable` gives a criterion that needs no
computation. It rests on the preprints behind the Whitehead conjecture.
