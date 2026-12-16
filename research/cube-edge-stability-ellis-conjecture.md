---
rg: 2
id: cube-edge-stability-ellis-conjecture
kind: claim
title: A set of 2^r vertices of the cube whose average boundary degree is less than one half above the minimum is a subcube up to an exactly determined error (Ellis's conjecture on almost isoperimetric sets)
artifacts: [research/artifacts/frankl/stability_q5.c, research/artifacts/frankl/subcube_correlation_q5.c, research/artifacts/frankl/subcube_correlation_anneal.c]
---
**Compared with the earlier papers.** Write δ for |A Δ S|/|A| with the nearest subcube S of the same size, and ε for the excess of |∂A|/|A| over its minimum.

- D. Ellis, *Almost isoperimetric subsets of the discrete cube* ([arXiv:1310.8179](https://arxiv.org/abs/1310.8179), version 2), Theorem 9 and Corollary 10: the exact bound δ log2(1/δ) <= ε, for sets whose size is a power of two and for ε below an absolute constant c that is not given. With the examples in Remark 4 there, this gives the exact value f(2^(-j)) = j 2^(-j) for all sufficiently large j. Conjecture 11 there asks for every j.
- D. Ellis, N. Keller and N. Lifshitz, *On the structure of subsets of the discrete cube with small edge boundary* ([arXiv:1612.06680](https://arxiv.org/abs/1612.06680), version 4), Theorem 1.5: for sets A of every size and with no condition on ε, |A Δ G| <= C (|∂A| - |∂L|), where L is the initial segment with |A| elements and G is a copy of L. For sets of all sizes this is of the right order; only the constant is open (Example 1.6 shows C >= 2, Conjecture 10.1 asks for C = 2). For a power of two it says δ <= Cε, which for small δ is weaker than Theorem 9 of Ellis, as they note after Example 1.6.
- New here: the exact value f(2^(-j)) = j 2^(-j) for *each* j >= 1, and the bound δ log2(1/δ) <= ε for *each* excess ε < 1/2, with no unspecified constant. For δ that is not a power of 1/2 this is a lower bound for f(δ), not its exact value (except that f = 1/2 between 1/4 and 1/2).
- Taken from Ellis: the last step, from "δ < 1/2 for some S" to "δ log2(1/δ) <= ε" (Remark 3 there). The new step is that ε < 1/2 forces a subcube at distance less than |A|/4.

The statements of both papers were compared in the arXiv versions named above, not in the printed ones.

Statement. Let A be a set of k = 2^r vertices of the n-cube, and let ∂A be the set of cube edges with exactly one end in A. By Harper's theorem |∂A| = k(n - r + ε) with ε >= 0, and ε = 0 exactly for r-dimensional subcubes.

**Theorem.** If ε < 1/2, there is an r-dimensional subcube S for which δ = |A Δ S|/|A| satisfies

    δ < 1/4   and   δ log2(1/δ) <= ε      (δ log2(1/δ) is read as 0 at δ = 0).

**Corollary (conjecture of Ellis).** For 0 < δ < 1 let f(δ) be the infimum of ε over all n and all A whose size is a power of two and which satisfy |A Δ C| >= δ|A| for every subcube C. Then

- f(2^(-j)) = j 2^(-j) for every integer j >= 1;
- f(δ) = 1/2 for 1/4 <= δ <= 1/2;
- f(δ) >= δ log2(1/δ) for 0 < δ <= 1/4.

There is no unspecified constant and no condition that ε or δ be small. The proof uses frankl-max-bias-bound-below-three-eighths, which rests on an exact finite check by a program (about 80 vertices, rational arithmetic, least positive margin about 0.0003); everything else is done by hand.

Ellis, Keller and Lifshitz (https://arxiv.org/abs/1612.06680) quote the result as Theorem 1.4 with the condition "δ < c" and say that this condition was conjectured to be unnecessary. Read literally for every δ < 1 that remark is false (see below); the conjecture of Ellis concerns only δ = 2^(-j).

Why the conjecture does not follow from these papers. The constant in Theorem 1.5 of Ellis, Keller and Lifshitz is C = 2^(6 * 2^360), a double exponential (Remark 9.1; they add that 2^360 can be reached). Even C = 2, which they conjecture (Conjecture 10.1), would give δ <= 2ε and so, with Remark 3 of Ellis, only the cases j >= 4. Keevash and Long (https://arxiv.org/abs/1703.10122) have an unspecified small constant, and the constants of Kahn and Park (https://arxiv.org/abs/1909.04274) depend on the codimension.

We found no later proof. Searched on 2026-12-16: arXiv and the open web, and the 72 papers that Semantic Scholar lists as citing the four papers above or two neighbouring ones, all by title and abstract and about 35 of them also by text. MathSciNet and Google Scholar were not searched.

How far the condition can be dropped. The inequality ε >= δ log2(1/δ) for sets at distance at least δ|A| from every subcube holds for all δ <= 1/4 and, because then δ log2(1/δ) <= 1/2, for all δ >= 1/2. For 1/4 < δ < 1/2 it is false: a path with four vertices has ε = 1/2 and distance at least |A|/2 from every subcube, while δ log2(1/δ) > 1/2. So the threshold 1/2 for ε is best possible: at ε = 1/2 the path has no subcube at distance less than |A|/2.

Reading for Boolean functions. Let F: {0,1}^n -> {0,1} take the value 1 on exactly a fraction 2^(-c) of all inputs, c an integer with 0 <= c <= n. Let s be the average, over the inputs with F = 1, of the number of single coordinates whose change turns F to 0. Then s >= c, with equality exactly for a conjunction of c literals. If s < c + 1/2, then F is a conjunction of c literals except on a set of inputs of size at most δ 2^(-c) 2^n, where δ < 1/4 and δ log2(1/δ) <= s - c.

Other graphs. If G is an induced subgraph of a cube (a grid, a product of trees, a torus (Z/2m)^n, any median graph or partial cube), then the inner edges of a set A of vertices of G are the same in G and in the cube. So a set of 2^r vertices of G with average inner degree above r - 1/2 agrees with an r-dimensional subcube of the surrounding cube up to δ 2^r vertices, with the same δ.

## Open

- Larger excess. We expect: for every A with |A| = 2^r there is an r-dimensional subcube S with |A Δ S| <= ε|A|. This would be sharp for two opposite subcubes of dimension r-1 and for many other sets. It holds for all subsets of the 5-cube (exhaustive check) and had no counterexample in short random searches in dimensions 6 and 7 (evidence only). The theorem gives it for ε < 1/2. One step of an induction is easy. Suppose some coordinate splits A into halves C, D of k/2 points each, and (r-1)-dimensional subcubes S_C, S_D miss at most λ(C) and λ(D) points of them, where λ(B) = e(|B|) - e(B). Then λ(A) = λ(C) + λ(D) + |C∖D| (C and D projected to the same cube), and the numbers of points of A outside S_C x {0,1} and outside S_D x {0,1} have average at most λ(C) + λ(D) + (1/2)|C Δ D| = λ(A), so one of the two subcubes works. Open is the case in which no coordinate halves A exactly: then sizes that are not powers of two appear.
- Correlation for every size. For every A and every r with 2^r >= |A|, is there an r-dimensional subcube that contains at least 2^d points of A, d being the average inner degree of A? Equivalently |∂A| >= |A| log2(2^n/M), where M is the largest number of points of A in an r-dimensional subcube; for r = n this is Harper's inequality. It holds for all subsets of the 5-cube with at most 16 points, and had no counterexample in the same searches (evidence only).
- Sizes that are not powers of two. Ellis, Keller and Lifshitz conjecture |A Δ G| <= 2(|∂A| - b(|A|)) for a copy G of an initial segment, b being the smallest boundary (their Conjecture 10.1). The argument here uses in an essential way that initial segments of complementary sizes in the r-cube have the same boundary.

## Attempts

- Earlier wording of the comparison with the literature, replaced on 2026-12-16 by the list at the top because it named no theorem of Ellis, Keller and Lifshitz for sets of every size:

  > Earlier work. Ellis (Almost isoperimetric subsets of the discrete cube, https://arxiv.org/abs/1310.8179) proved the lower bound δ log2(1/δ) for ε below an unspecified small absolute constant (Theorem 9) and gave the examples that show it is sharp at δ = 2^(-j). So the value f(2^(-j)) = j 2^(-j) was known for all sufficiently large j, as Ellis says there, and Conjecture 11 is that it holds for every j. New here is every j >= 1, with the explicit threshold ε < 1/2. The last step of the proof, from "δ < 1/2 for some S" to "δ log2(1/δ) <= ε", is Remark 3 of Ellis; the new step is that ε < 1/2 forces a subcube at distance less than |A|/4.
