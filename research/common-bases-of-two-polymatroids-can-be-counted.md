---
rg: 2
id: common-bases-of-two-polymatroids-can-be-counted
kind: claim
title: "A randomized algorithm counts the common integer bases of two integral polymatroids of equal rank approximately in polynomial time, from questions for rank values, with the rank in binary (OpenAI)"
---

**ESTABLISHED (literature import)** by `common-bases-of-two-polymatroids-can-be-counted-citation`. The result is OpenAI's, not ours.

Let `E = {1, ..., n}` and let `r_1, r_2` be functions from the subsets of `E` to the nonnegative integers that are 0 on the empty set, nondecreasing and submodular, with `r_1(E) = r_2(E) = R`. Let `Z` be the number of vectors `x` of nonnegative integers with coordinates indexed by `E`, sum of all coordinates equal to `R`, and sum over `A` at most `r_i(A)` for every subset `A` and `i = 1, 2`.

**Theorem.** There is one randomized algorithm that, given `R` in binary, rational `e, f` in `(0,1)`, and the possibility to ask for the values `r_i(A)`, gives a rational number that lies between `(1-e) Z` and `(1+e) Z` with probability at least `1 - f`, and is 0 if `Z = 0`. In every run the number of questions and of other bit operations is at most a fixed polynomial in `n`, the length of the input `(n, R, e, f)` in
binary, `1/e` and `log(1/f)`.

**What it gives us.**

- *Tables.* The nonnegative integer matrices with given row sums and column sums are the common integer bases for two such functions, one from the rows and one from the columns: for a set `A` of entries let `r_1(A)` be the sum of the row sums over all rows that `A` meets, and `r_2(A)` the same for columns. For tables this was already in an earlier paper, also with an upper bound for each entry: OpenAI, [*An FPRAS for Cell-Bounded Contingency Tables*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-FPRAS-for-Cell-Bounded-Contingency-Tables-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.
  Without bounds on the entries one can also draw a table exactly uniformly at random, in expected time polynomial in the two dimensions and the binary length of the row and column sums: OpenAI, [*Exact Uniform Sampling of Contingency Tables with Arbitrary Margins*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-Uniform-Sampling-of-Contingency-Tables-with-Arbitrary-Margins-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1. OpenAI's list names Lean proofs of both ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/115.md), statement file `ContingencyTables.lean`), which we did not run.

- *Two matroids.* Rank functions of matroids are such functions `r_i`, and then `Z` is the number of common bases of two matroids of equal rank. This case is an earlier paper: OpenAI, [*Approximate counting of common bases of two matroids*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Approximate-counting-of-common-bases-of-two-matroids-September-23-2026/main.pdf), 23 September 2026, Theorem 1.1. It asks only whether a set is independent. Before, approximation within a factor exponential in the rank was known (Anari, Oveis Gharan and Vinzant). OpenAI's list names a Lean proof of it ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/114.md), statement file `CommonBasesFPRAS.lean`), which we did not run.
  Its Corollary 9.1 does the same for the common independent sets of two matroids, of a given size or of all sizes, and also draws one of them at random with a law close to the uniform one.

**What it does not say.** The answer is approximate, and the algorithm uses random bits. Its time grows with `1/e` itself, not only with the length of `e` in binary.

Source: OpenAI, *An FPRAS for Common Integer Polymatroid Bases with Binary Capacities*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/An-FPRAS-for-Common-Integer-Polymatroid-Bases-with-Binary-Capacities-October-5-2026
