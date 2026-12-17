---
rg: 2
id: peaks-of-a-random-labelling-repel-each-other
kind: claim
title: "Two peaks of a random labelling of the n by n square are almost always farther apart than a constant times n/(log n log log n), because labellings with one more peak are exponentially more numerous (theorem of Yitzchak Shmalo and of Alexander Russell, with another proof by counting)"
artifacts:
  - experiments/random-labelling-peaks/peaks.c
---

**Credit first.** The theorem for the square has two earlier sources. One is Yitzchak Shmalo, [Twin peaks of a random labelling are almost linearly separated](https://doi.org/10.5281/zenodo.24943930), 7 December 2026 (text also in [this repository](https://github.com/yspennstate/twin-peaks-random-labelling-separation)). The other is Alexander Russell, [Separation of two peaks on the square grid](https://github.com/AlexxRussell/open-math-research/tree/main/08-burdzy-twin-peaks-grid), dated 4 December 2026, revised on 5 December, public since 9 December. It has explicit constants and holds for every place of the highest label; by its own account the count behind it is proved in Lean. We name both and do not know who was first. The proof linked here was found on 16 December without knowledge of either. We claim no priority. Its Steps 1 and 3 are close to steps in Russell's note. Step 2, where the gain comes from, shares two things with that note: the path of earliest neighbours back to the peak, and the place where `log log n` is lost, the ranks between about `n` and `n log n`. The gain itself is found in another way: by reversing a stretch of that path, where Russell joins a far field to the peak by a new edge.

**In plain words.** Write the numbers from 1 to `n^2` at random into the fields of a square board. A field is a peak if its number is larger than those of all its neighbours. Usually there are very many peaks. Suppose there happen to be exactly two. Then they keep away from each other: their distance is almost the side of the board, up to logarithms. The reason is counting. A second peak far away makes it much easier to arrange the numbers, and two peaks close together help hardly more than one.

## Words

Read a labelling from the top label down: an *order* of the N vertices. A
peak is a *source*: a vertex with no earlier neighbour. Z_j = number of orders
with exactly j sources, Z_{<=j} = number with at most j, Z(x), Z(x,y) = number
with source set exactly {x}, {x,y}.

A labelling is a one-to-one map from the `N` vertices to `1, ..., N`. All labellings are equally likely, so probabilities are quotients of these counts.

## Theorem

Let D >= 2 and k >= 2 be fixed, and take the box [n]^D or the torus. There is
c = c(D,k) > 0 such that for large n, with
q = c n/log log n if D = 2 and q = c n/log n if D >= 3:

1. Z_k >= e^q Z_{<=k-1};
2. given exactly k peaks, the probability that some two of them are at distance
   <= c q/log n is at most e^{-q/3}.

For the square and `k = 2` this is Theorem 1.1 of Shmalo's paper (there with `p_2/p_1 >= exp(c n/log log n)` for the probabilities of two peaks and of one). For the torus that paper states the distance `c n/(log n)^2`. Its last remark says that its lemmas hold on every finite connected graph. By our reading they therefore also give `c n/(log n)^2` for boxes in dimension 3 and more and for a fixed number of peaks, although this is not written there. The `log log n` for the torus and for three or more peaks in the plane comes out of the counting proof; this is a remark, not a new idea.

## What it does not say

Burdzy asks whether the distance divided by `n` tends to 0. The theorem leaves that open, and Shmalo's paper says so. See `two-peaks-of-a-random-labelling-are-at-linear-distance`.

**Status (2026-12-17).** The proof here is by an AI agent in `peaks-of-a-random-labelling-repel-each-other-proof`, read line by line by a second AI agent, who found it correct. Shmalo's paper declares that proof and text were made with AI systems and checked by other AI agents. One of our agents read it once and found no gap; that is not a full check. Russell's note also names the AI systems it was made with; one of our agents read its proof of the bound once and found no gap. We did not run its Lean files. No human expert has looked at the proof here.
