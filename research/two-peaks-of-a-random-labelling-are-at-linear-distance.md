---
rg: 2
id: two-peaks-of-a-random-labelling-are-at-linear-distance
kind: claim
root: true
title: "If a random labelling of the n by n square has exactly two peaks, their distance is of the order of n (open; a question of Krzysztof Burdzy)"
artifacts:
  - experiments/random-labelling-peaks/peaks.c
---

**OPEN, as far as we know.** The distance is known to be at least of order `n/(log n log log n)`, by Yitzchak Shmalo. Whether the logarithms can go is not known.

**In plain words.** Write the numbers from 1 to `n^2` at random into the fields of a square board, and suppose that exactly two fields carry a number larger than all their neighbours. Are these two peaks far apart, at a fixed share of the side of the board, or can their distance be much smaller than the side?

## The question

Number 9 on Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php) (read on 17 December 2026; the page shows no date): under the condition that there are exactly two peaks, does their graph distance `rho_n`, divided by `n`, converge in distribution to 0? The title above states the answer "no" in the strong form that `rho_n/n` stays away from 0 with probability near 1. For the torus the question is in K. Burdzy and S. Pal, *Twin peaks*, Random Structures Algorithms 56 (2020), [arXiv:1606.08025](https://arxiv.org/abs/1606.08025), where the authors expect that it does not converge to 0.

## What is known

* Yitzchak Shmalo, [Twin peaks of a random labelling are almost linearly separated](https://doi.org/10.5281/zenodo.24943930), 7 December 2026: given two peaks, their distance is more than `c n/(log n log log n)`, except with probability `exp(-c n/log log n)`; for the torus `c n/(log n)^2`. The paper leaves the question open and says so.
* A second proof by counting, also for the torus, for boxes in higher dimension and for any fixed number of peaks: `peaks-of-a-random-labelling-repel-each-other`.
* In one dimension the labellings with given peaks can be counted: S. Billey, K. Burdzy, B. Sagan, *Permutations with given peak set*, J. Integer Sequences 16 (2013), Article 13.6.1.

## Small cases, counted exactly

`Z(x)` and `Z(x,y)` are the numbers of labellings whose peaks are exactly `x`, or exactly `x` and `y`. Program: `experiments/random-labelling-peaks/peaks.c`.

Z(0,w)/Z(0) on the torus. 4 x 4: 1.26, 1.26 at distance 2; 2.81 at 3; 4.68 at 4.
5 x 5: w = (1,1): 1.55, (0,2): 2.92, (1,2): 5.60, (2,2): 11.85.
On the 2 x 9 ladder the best pair has 78 times as many orders as the best single
source, and the mean over pairs is largest at distances 5 and 6.
Small cases only: they show the direction, they prove nothing about large n.

## What is missing

Here `N = n^2` is the number of vertices, `Z_1` and `Z_2` are the numbers of labellings with exactly one and exactly two peaks, a labelling is read from the top label down, and the peaks are then the sources.

It would be enough to have both
(A) Z_2 >= e^{cn} Z_1;
(B) for every delta an eps with: orders with two sources at distance <= eps n
    are at most e^{delta n} Z_1.
(A) and (B) with delta = c/2 give P(rho_n <= eps n) -> 0.

In the variables of Shmalo's paper both are statements about first-passage times. Give the
vertices weights w_v > 0 and let T^S_v be the least weight of a path from S to v,
both ends included. By Lemma 2.1 there the probability that all peaks lie in S is
H(S) = integral of exp(-sum_v T^S_v(w)) dw.

(A') By Lemma 2.2 of that paper, (A) holds if for a fixed share of the one-peak labellings
    some vertex b has s_b j_b >= c n N, where s_b is the size of its subtree in
    the earliest-neighbour forest and j_b the rank of its parent. Known today:
    c n N/log log n.
(B') Let Q be the least weight of a path from x to y, both ends included. Going
    first to y and then on gives T^x_v <= T^{x,y}_v + Q for all v, so
    H({x}) >= H({x,y}) E[ e^{-N Q} | all peaks in {x,y} ].
    So (B) holds if for all x, y at distance <= eps n
    P( N Q <= delta n | all peaks in {x,y} ) >= e^{-delta n}
    (then with 2 delta for delta). In words: two close sources are also close in
    passage time. The expected size of N Q at distance eps n is a constant that
    goes to 0 with eps, times n. We have no proof.

## Both statements in a sharper form

These use the lemmas on the page `labellings-with-few-peaks-grow-in-balance`.

(A'') (A) follows from: for some fixed `C, c > 0`, uniformly in the peak `x`, with probability at least `e^(-o(n))` a labelling whose only peak is `x` reaches distance `c n` from `x` within its first `C n` vertices. (Rank `C n` is reached before time `2 C n/N`, except with probability `e^(-c'' n)`; then item 4 there applies.) Known today: `C n log n` vertices are enough.

(B'') (B) follows from: for every `delta` there is an `eps` such that for all `x, y` at distance at most `eps n`, given that all peaks lie in `{x,y}`, the sum of `4 + 2 log(1 + N w_v)` over some path from `x` to `y` is at most `delta n`, with probability at least `e^(-delta n)`. This is item 3 there. A few large weights on the path do no harm. With weights of ordinary size on a shortest path of length `d` the sum is about `4 d log n`, and one is back at the known loss.

A possible way to (A''), only sketched, is a screening estimate: if the tip of a branch is behind both neighbouring tips by more than a constant times the distance between the branches, then its expected territory is at most half of the larger one of theirs. By the growth rule (item 5 there) such a branch should then fall further behind, and the number of long branches should stay bounded. We cannot prove the estimate, because we have no lower bound on how fast the growth goes sideways. That is also what is missing for (B''): **passage at a bounded cost in every direction**.

## Weaker conditions that would do

For the torus, with the notation of item 10 of `labellings-with-few-peaks-grow-in-balance`: let `f(z) = log(F(z)/H_{0})` and let `M(r)` be the maximum of `f` over all `z != 0` at distance at most `r`.

(C) "No" follows if there are `eta, eps > 0` with `M(eps n) <= (1 - eta) M(n)` for large `n`. For there are at most `N` near pairs per vertex, `F` and `H` differ by powers of `N`, and `M(n) >= c n/log n` is known. So the gain of close peaks only has to be smaller than the largest gain by a fixed factor; neither (A) nor (B) is needed in full.

(R) *Repulsion:* a peak feeds at least as much expected territory on the side away from the other peak as on the side towards it. By item 11 this would settle the case in which the peaks carry the two highest labels. For all pairs one would let the cluster of the higher peak grow first; then one needs in addition that the expected territory of the second peak stays at least `c N`. Neither is proved. (R) holds in every case on the tori 4x4, 4x6, 5x5, 3x8, 3x5 and 3x6, counted exactly.

(B''') (B) follows if there is a `C` such that for all `x, y'` at distance `2 <= d <= n/2` some neighbour `y` of `y'` closer to `x` has `s_y >= (d/n)^C N` with probability at least `(d/n)^C`, given that all peaks lie in `{x,y'}`. By items 1 and 8 each step towards `x` then costs `O(1 + log(n/d))`, in all `O(eps (1 + log(1/eps))) n` from distance `eps n`. No path and no winding is left in this condition. In a small simulation (`n <= 32`, not in this repository) the price of a step looked bounded at `d/n = 1/4`; at `1/8` it still grew a little, which decides nothing.

If (B) fails, some close peaks must stand back to back: at a share of at least about `1/log n` of the steps from distance `eps n` to 0, both peaks have almost no territory on the facing side. The conservation of territory alone does not exclude that.

## Attempts

1. *A fresh path is too dear.* Both logs come from the same place: a vertex moved
   from a typical rank to the front costs log N. In a typical order there should
   be, at scale r, long increasing chains with spacing about r, and raising such
   a chain costs only log(n/r)^2 per vertex. To use them one must steer a path
   along existing chains with total length O(distance). We could show chain
   lengths only up to powers of log n, and then nothing is gained.
2. *Two close arms.* If the two early clusters are long parallel arms eps n
   apart, moving the sources inside the clusters gains nothing: each source
   already sits in the middle of its cluster. So (B) must use the later growth
   as well, not only the early set.
3. *Cutting off a whole subtree.* Start the subtree D of a vertex at time 0
   instead of tau: gain e^{tau |D|}. We moved the times of D directly and then had
   to pay for every pair of neighbours, one in D and one not, whose order flips.
   That price came only from our set-up: Shmalo's Lemma 2.2 keeps the weights w and lets the
   times follow, and gets the full gain for nothing. What stays open is
   (A'): in the ranks between n and n log n the tree could split into so many
   branches that no single one has s_b j_b of order n N.
4. *A sign rule for the matrix Z(x,y).* If it had one positive eigenvalue, "no"
   on the torus would follow at once by Fourier. It is false: on the path with
   4 vertices the entries are 5, 5, 6 and there are two positive eigenvalues;
   on a cycle the mass sits near the antipode, so the second Fourier
   coefficient is positive.
5. *Regularity by going up through the scales.* Let `m(r)` be the length of a chain
   at scale `r` (natural: about `r`). If `m(r)` is much longer than the way across to
   the neighbouring chain, cutting it and feeding the far half from the
   neighbour should win. But the way across is itself made of chains of all
   smaller scales, so this gives `m(r) <= C (m(r/2) + m(r/4) + ...)` with a `C` we
   cannot push below 1 + small. The constant multiplies at every scale, and the
   bound is worse than the one with `log n`.
6. *A whole ring of sources.* If adding a ring of sources of radius `n/4` gained at
   most `e^{Cn}`, the first ring would be reached after `C n` vertices and (A) would
   follow. By our heuristics this is false: filling in sources at spacing `d` gains
   about `e^{cd}` for each of `n/d` sources, so `e^{cn}` for every dyadic `d` and
   `n log n` in the exponent in all. Only a bounded number of sources can be cheap.

7. *Winding paths.* By a sketch, (B'') comes down to a bound on the length of tree
   paths across a box. Items 6 and 7 of `labellings-with-few-peaks-grow-in-balance` give
   one without a logarithm, except at the largest scales. There a path that
   winds equally on many scales, like a Hilbert curve, is not excluded: a line
   cuts it into many pieces, but a few of them keep a fixed share of its length.
   Cutting with branches of smaller scales instead of fresh vertices gives
   `a(l) <= C a(r)` for the winding at scales `r < l` with a constant `C > 1`,
   which does not exclude slow growth.

8. *Mirrors.* On the torus put `K(w) = H({0,w})`. If `K` does not fall when `w`
   moves one step away from 0 in one coordinate (up to `n/2`), the answer is "no",
   with `P(rho_n <= eps n) <= C eps^2 + o(1)`: compare the `w` with both
   coordinates at most `eps n` with those with both at least `eps n`. It is enough
   that `K(w) <= C K(w')` for `w <= w' <= 2w + (1,1)` with a constant `C < 4`. The
   monotonicity holds in the six tori counted exactly (up to 25 vertices); it is
   open in general. For even `n` it is a statement about a mirror: in a graph made
   of two copies of `L` and some edges `v--v'` between a vertex and its copy, is
   `H({a,b}) <= H({a,b'})`? **For general graphs this is false.** Take
   `L` with vertices `a, b, 0, 1, 2`, edges `a-0, a-2, 0-1, 1-2, 1-b` and `m` more
   leaves at `0`, and join only `0` to its copy. Then `H({a,b'})/H({a,b})` is
   `183/80` for `m = 0`, about `0.983` for `m = 10`, and tends to `8/9`. The numbers
   were computed exactly by three separate programs. So a proof for the torus must
   use more than the mirror. The bunkbed conjecture for percolation failed in the
   same way (Gladkov, Pak, Zimin, [arXiv:2410.02545](https://arxiv.org/abs/2410.02545)).
9. *A walk of the second peak.* Fix `x`, and let `y, y'` be neighbours other than
   `x`. Exchange the places of `y` and `y'` in an order. This maps the orders with
   all sources in `{x,y}`, `y` a source, and `y'` first among the neighbours of `y`,
   one-to-one onto the orders with all sources in `{x,y'}` in which `y` is
   the first vertex, among the neighbours of `y'` other than `x`, whose only earlier
   neighbour is `y'`. If moreover `y` is the only earlier neighbour of `y'`, the image
   is the same set with `y` and `y'` interchanged. So the number of orders with all
   sources in `{x,y}` and `y` a source is a reversible measure for this walk: the
   second peak steps to its first neighbour if it is the only earlier neighbour of
   that one, and otherwise it stays. Without this condition the two directions
   differ: on the path 1-2-3-4 with `x = 1` there are 7 orders for the step from 4
   to 3 and 4 orders for the step back. A version without any condition, with both peaks at
   time 0, is item 10 of `labellings-with-few-peaks-grow-in-balance`. By the growth rule, the question
   becomes one of bias: does the second peak expect at least as much territory on
   the side away from `x` as on the side towards `x`? We have no bound on this bias.
10. *Carrying a peak along its own tree.* With the same weights,
   `H({x,b})/H({x,y})` is the expectation of `exp(U^{x,y} - U^{x,b})`, where `U^S` is
   the sum of all `T^S_v`. So for "no" it is enough that far sources serve about as
   well as near ones. But moving `y` along its tree stops helping when `y` is a
   centroid of its tree. Two peaks side by side in the middle, with one half of the
   square each, are both centroids. So one has to compare two different large-scale
   pictures; no small move will do.
11. *Reflection positivity.* The factor for a vertex on the mirror line is
   `1 - k h h'`: here `h`, `h'` and `k` are 1 if the vertex comes before its neighbours
   on the one side, on the other side and on the line, and 0 otherwise. The sign is
   wrong for reflection positivity, which would need models that favour peaks.

**Status (2026-12-17).** Open. Searched: Burdzy's page, this repository, a few web searches. A second AI agent read the reductions and agrees that (A) and (B) are enough. (A') and (B') use Lemmas 2.1 and 2.2 of Shmalo's paper; both were compared with the text in the paper's repository. The program was read, not run again. The lemmas behind (A'') and (B'') are on their own page with a proof, each read line by line by an AI agent who did not write it. A form of item 3 there was found by both agents separately. No human expert has looked at them. Attempts 5 to 7, attempt 10 and the screening estimate are heuristics. In attempts 8 and 9 the implication for the torus, the counterexample and the exchange of places were found by one AI agent and checked by a second and a third. The third also corrected the conclusion in attempt 9, where the condition on the step was missing, checked it exactly on four small graphs, and read attempts 10 and 11.
