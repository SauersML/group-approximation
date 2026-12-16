---
rg: 2
id: ordered-matrix-removal-is-not-polynomial
kind: claim
title: "For some 66 by 66 matrix of zeros and ones the removal lemma for ordered copies has no polynomial bound (OpenAI)"
---
**ESTABLISHED (literature import)** by `ordered-matrix-removal-is-not-polynomial-via-openai`. The theorem is due to
OpenAI, [*Polynomial removal fails for ordered binary matrices*](https://github.com/openai/math/tree/main/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026), 25 September 2026.

**In plain words.** Take a small pattern of black and white squares and a huge black and white picture. The pattern occurs in the picture if one finds it on the crossings of some rows and some columns, in the right order but not necessarily next to each other. If one has to repaint many squares of the picture before the pattern is gone, then the pattern should occur very often. How often? It was conjectured: at least a fixed power of the part that has to be repainted. This is false for some pattern.

**Statement.** Let `H` be a `k` by `k` matrix of zeros and ones. A copy of `H` in an `n` by `n` matrix `A` is a choice of `k` rows and `k` columns, both in increasing order, on which `A` agrees with `H`. Let `N(A)` be the number of copies, and call `A` `e`-far if at least `e n^2` entries must be changed until there is no copy.

There is such an `H` with `k = 66` and the following property. For all `c, C > 0` there are `e`, `n` and an `n` by `n` matrix `A` of zeros and ones that is `e`-far and has `N(A) < c e^C n^132`.

More exactly, for `h = 1, 2, ...` there are examples with `n = (386h + 2) 2^h`, `e = (386h + 2)^(-2)` and `N(A) <= e 2^(-h) n^132`.

**History, as told in the paper.** Alon, Fischer and Newman raised the question. Alon, Ben-Eliezer and Fischer proved that there is some positive bound for each `H`. Alon and Ben-Eliezer asked for polynomial bounds, which they had for families that are closed under permutations of the rows (or columns). The conjecture for one matrix is in the first version of a survey of Gishboliner and Shapira. Alon and Ben-Eliezer had a polynomial bound for matrices that contain many copies of `H` without common entries; this does not settle the question, since changing entries can create new copies.
If the large matrix may have three symbols, it was known that there is no polynomial bound, already for a 2 by 2 pattern with two symbols and with the order of rows and columns ignored (Fischer and Rozenberg).

**What it gives us.** No page here depends on it yet.
