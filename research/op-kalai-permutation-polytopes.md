---
rg: 2
id: op-kalai-permutation-polytopes
kind: claim
title: A centrally symmetric polytope in R^m that is unchanged by all permutations of the coordinates has at least 3^m faces
artifacts: [research/artifacts/op-convex/perm_check.py]
---
**Statement.** Let `m >= 2` and let `P ⊂ R^m` be a convex polytope with interior points such that `P = -P` and every permutation of the coordinates maps `P` to itself. Then `P` has at least `3^m` nonempty faces, `P` itself counted.

So Kalai's `3^d` conjecture ([[op-kalai-three-to-the-d-conjecture]]) holds for these polytopes. The bound is attained, for instance by the cube `[-1,1]^m` and by the cross-polytope.

**Why this is not a case of the theorem on mirrors.** The mirrors `x_i = x_j` have the line through `(1,…,1)` in common, so [[op-kalai-mirror-polytopes]] applies only if `P` has a further mirror that does not contain this line.

**The picture.** Each word of length `m` in the letters `a, b, c` cuts the coordinates into high ones, middle ones and low ones. There are `3^m` words, and we want a face for each. For the cube the word gives the face `x_i = 1` on `a`, `x_i = -1` on `c`, and `x_i` free on `b`. For a general `P` most words still have a face, but a word in which `a` or `c` has at least half of the letters may lose it. If this happens, then two profiles of `P` (how far `P` reaches in the direction of `k` high coordinates, as a function of the mean) are proportional. This forces extra faces for the words with the same three block sizes in which the large block is the middle one. Going through the six orders of the three block sizes, nothing is lost. An example is the prism over the section `Σ x_i = 0` of the cube: there every word in which `a` or `c` has at least half of the letters, and all three letters occur, has lost its face, and every word with the large block in the middle has three.

**What is proved, cited, open.** Proved here: the statement, in [[op-kalai-permutation-polytopes-proof]]; only the irreducibility of the reflection representation of the symmetric group, the theorem of Tietze and elementary facts are used. For the other groups that act irreducibly on a hyperplane see [[op-kalai-mirror-axis]]. Open: groups that act reducibly on the hyperplane, for example a product of two symmetric groups. Not treated: which of these `P` have exactly `3^m` faces.

**Earlier results.** For `m <= 4` the bound is known for all centrally symmetric polytopes (Sanyal–Werner–Ziegler, https://arxiv.org/abs/0708.3661). The theorems of Chambers–Portnoy (https://arxiv.org/abs/2211.09215) and Sanyal–Winter (https://arxiv.org/abs/2308.02909) need `m` perpendicular mirrors, or the locally anti-blocking property; a permutation invariant polytope need not have either. For `d = 5` and all centrally symmetric polytopes there is a manuscript of October 2026 by K. Kitamura with a Lean proof (https://github.com/KitaKen1/kalai-three-pow-five); there is a second proof by P. Wu and Q. Peng (https://doi.org/10.5281/zenodo.25255614). We have not checked them, and nothing here uses them. For central hyperplane sections of Hanner polytopes the bound is due to Wu and Peng (https://doi.org/10.5281/zenodo.24647765); their paper says nothing about other permutation invariant polytopes.

**Searched (2026-12-16):** as for [[op-kalai-mirror-polytopes]], with the words symmetric group and permutation invariant. We found no earlier answer.

**Examples checked by hand** (in the review): the cube and the cross-polytope, where every word has exactly one face; for `m = 4` the prism and the double pyramid over the image of the cross-polytope in the hyperplane `Σ x_i = 0`, both with exactly `81 = 3^4` faces, where the pairs `{1,2}` and `{2,3}` have no face and the pair `{1,3}` has three.

**Evidence.** `research/artifacts/op-convex/perm_check.py` counts, in exact arithmetic, the faces used in the proof (those over at most two rays) for 7668 random polytopes with `m = 3, 4, 5` (seed 1). The sum was never below `3^m`, and it was equal to `3^m` in 2216 cases. A pair without a face occurred 4084 times, and the surplus of Lemma 8 of the proof was always there. This is evidence, not part of the proof.

## Attempts

1. **The map `Θ` of [[op-kalai-mirror-polytopes-proof]] with the mean as an additional coordinate.** *Where it breaks:* the product `x_0y_0` of the means of the nearest point and of the normal can be negative, so there is no map to a simplex.
2. **One face for each word.** *Where it breaks:* it is false. For the prism in the picture the words with `a` or `c` in the majority have no face of their own. One has to compare the six orders of the same block sizes.
