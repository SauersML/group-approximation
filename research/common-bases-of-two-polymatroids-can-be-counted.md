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

- *Tables.* The nonnegative integer matrices with given row sums and column sums are the common integer bases for two such functions, one from the rows and one from the columns: for a set `A` of entries let `r_1(A)` be the sum of the row sums over all rows that `A` meets, and `r_2(A)` the same for columns. For tables this was already in an earlier paper of OpenAI, also with bounds on the entries.

**What it does not say.** The answer is approximate, and the algorithm uses random bits. Its time grows with `1/e` itself, not only with the length of `e` in binary.

Source: OpenAI, *An FPRAS for Common Integer Polymatroid Bases with Binary Capacities*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/An-FPRAS-for-Common-Integer-Polymatroid-Bases-with-Binary-Capacities-October-5-2026
