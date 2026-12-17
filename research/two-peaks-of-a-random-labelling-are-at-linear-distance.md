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

Here `Z_1` and `Z_2` are the numbers of labellings with exactly one and exactly two peaks, a labelling is read from the top label down, and the peaks are then the sources.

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

## A lemma for (B): only a logarithmic cost has to be small

In the variables of Shmalo's paper let `E_S(w) = sum_v T^S_v(w)`, so `H(S)` is the integral of `e^{-E_S}`. For a vertex `g` let `k_g = 0` if `w_g < 1/N`, and `k_g = floor(log(N w_g)) + 1` otherwise. Let `cost(x,y)` be the least sum of `1 + k_g` over the vertices `g` of a path from `x` to `y`, both ends included.

**Lemma.** The part of `H({x,y})` that comes from weights with `cost(x,y) <= K` is at most `2 (8e)^K H({x})`.

*Proof.* Take a cheapest path `P` and its numbers `k_g`. Put `w'_g = e^{-k_g} w_g` on `P` and `w' = w` elsewhere. Then `w' < 1/N` on `P`. For given `P` and `k` this map is injective, and `dw = e^{sum k} dw'`. Lower weights lower `E`. From `x` one can first walk along `P` to `y`, which adds at most the weight of `P` to each passage time. So

    E_{x,y}(w) >= E_{x,y}(w') >= E_{x}(w') - N sum_P w' >= E_{x}(w') - |P|.

Hence this part is at most the sum over `(P,k)` of `e^{sum k + |P|} H({x})`, where `sum k + |P| <= K`. At most `4^j 2^j` pairs `(P,k)` have `sum (1 + k_g) = j`. Sum over `j <= K`. QED

(B'') So (B) holds if, for all `x, y` at distance `<= eps n`, given that all peaks lie in `{x,y}`, `cost(x,y) <= delta n` has probability at least `1/2` (then with `4 delta` for `delta`). A few large weights on the path do no harm. With weights of ordinary size on a shortest path of length `d` the cost is about `2 d log n`, which is the known loss. A chain of `m` vertices that takes time `t` in all costs at most `m (2 + log(1 + N t/m))`. What is needed is therefore a path of length `O(eps n)` made of long chains, that is, some regularity of the earliest-neighbour forest at scale `eps n`. We have no proof of that.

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

**Status (2026-12-17).** Open. Searched: Burdzy's page, this repository, a few web searches. A second AI agent read the reductions and agrees that (A) and (B) are enough. (A') and (B') use Lemmas 2.1 and 2.2 of Shmalo's paper, which this agent did not look up. The program was read, not run again. The lemma for (B) was found by two AI agents separately, each with a proof; the one given here was checked line by line by the agent who wrote the other. No human expert has looked at it. Attempts 5 and 6 are heuristics.
