---
rg: 2
id: two-peaks-of-a-random-labelling-are-at-linear-distance
kind: claim
root: true
title: "If a random labelling of the n by n square has exactly two peaks, their distance is of the order of n (open; a question of Krzysztof Burdzy)"
artifacts:
  - experiments/random-labelling-peaks/peaks.c
---

**OPEN, as far as we know.** The distance is known to be at least of order `n/(log n log log n)`, by Yitzchak Shmalo and by Alexander Russell. Whether the logarithms can go is not known.

**In plain words.** Write the numbers from 1 to `n^2` at random into the fields of a square board, and suppose that exactly two fields carry a number larger than all their neighbours. Are these two peaks far apart, at a fixed share of the side of the board, or can their distance be much smaller than the side?

## The question

Number 9 on Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php) (read on 17 December 2026; the page shows no date): under the condition that there are exactly two peaks, does their graph distance `rho_n`, divided by `n`, converge in distribution to 0? The title above states the answer "no" in the strong form that `rho_n/n` stays away from 0 with probability near 1. For the torus the question is in K. Burdzy and S. Pal, *Twin peaks*, Random Structures Algorithms 56 (2020), [arXiv:1606.08025](https://arxiv.org/abs/1606.08025), where the authors expect that it does not converge to 0.

## What is known

* Yitzchak Shmalo, [Twin peaks of a random labelling are almost linearly separated](https://doi.org/10.5281/zenodo.24943930), 7 December 2026: given two peaks, their distance is more than `c n/(log n log log n)`, except with probability `exp(-c n/log log n)`; for the torus `c n/(log n)^2`. The paper leaves the question open and says so.
* Alexander Russell, [Separation of two peaks on the square grid](https://github.com/AlexxRussell/open-math-research/tree/main/08-burdzy-twin-peaks-grid): the same order for the square, with explicit constants. Given two peaks with the highest label at `u`, the distance is at most `n/(40000 log n log log n)` with probability at most `exp(-n/(10000 log log n))`, for every `u` and `n >= exp(65536 e)`. The note is dated 4 December 2026, revised on 5 December, and public since 9 December; Shmalo's paper is dated 7 December. We name both and do not know who was first. By its own account the count behind this bound is proved in Lean; we did not run that. The note also says that the question stays open. It builds on earlier public notes by others at Left to Solve and names them; the edge identity from which its bound starts is credited there to qma951654-ctrl.
* From the same note: exact laws of the distance for squares up to side 8, with mean `0.7265 n` at `n = 8` (up to side 4 they were posted before by joe-salamy-2, as the note says). And an equivalent form of the question. Colour the square like a chessboard, and cut it into two connected parts `A`, `B` of at least two fields each, such that every edge between them goes from a white field of `A` to a black field of `B`. Choose such a cut with weight `p(A) p(B)`, where `p` is the probability that a random labelling of the part has one peak. In each part choose independently the place of the peak of a random labelling with one peak. Then `rho_n/n -> 0` exactly if the mean distance of the two chosen places, divided by `n`, tends to 0. We checked the count behind this, and the means, exactly on the squares of side 3 and 4.
* Another proof by counting, also for the torus, for boxes in higher dimension and for any fixed number of peaks: `peaks-of-a-random-labelling-repel-each-other`.
* In one dimension the labellings with given peaks can be counted: S. Billey, K. Burdzy, B. Sagan, *Permutations with given peak set*, J. Integer Sequences 16 (2013), Article 13.6.1.

## Small cases, counted exactly

`Z(x)` and `Z(x,y)` are the numbers of labellings whose peaks are exactly `x`, or exactly `x` and `y`. Program: `experiments/random-labelling-peaks/peaks.c`.

Z(0,w)/Z(0) on the torus. 4 x 4: 1.26, 1.26 at distance 2; 2.81 at 3; 4.68 at 4.
5 x 5: w = (1,1): 1.55, (0,2): 2.92, (1,2): 5.60, (2,2): 11.85.
On the 2 x 9 ladder the best pair has 78 times as many orders as the best single
source, and the mean over pairs is largest at distances 5 and 6.
Small cases only: they show the direction, they prove nothing about large n.

On the square there are 4.86 times as many labellings with two peaks as with one for
n = 3, and 21.83 times as many for n = 4 (our exact count; the two-peak totals for n = 4 and 5 were posted before by BillNDD, as Russell's note says). The [public notes on this problem](https://lefttosolve.com/p/burdzy-twin-peaks-grid) at Left to Solve give
79.9 for n = 5 (exact), and by simulation 278, 952, 4203 and 18571 for
n = 6 to 9 (nnkostov, 13 December 2026; for n = 3 that simulation gave 4.78). It looks
like (A) below, but it proves nothing.

Close pairs are rare in these sizes. The share of the labellings with two peaks whose distance is at most n/4 is 0.0068 for n = 8 (exact, from Russell's table), and by nnkostov's simulation 0.0004 for n = 10 and 0.00015 for n = 12. This points to "no" and proves nothing either.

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

## What a proof has to use

Two constructions in Russell's note limit what kind of argument can give (A) or the answer "no". They are written proofs there, not in Lean, and we have not checked them line by line.

* *Trees.* There are trees with all degrees at most 3, diameter of order `R` and about `R^2` vertices, for which labellings with two peaks are only `exp(O(R/log R))` times as numerous as those with one. So (A) fails for them. On two such trees joined by a path the two peaks are at distance `O(R/log R)`, except with probability `exp(-c R/log R)`.
* *Squares with holes.* For infinitely many `n` one can delete `o(n^2)` fields of the `n x n` square so that the rest is connected and the two peaks are at distance about `n/log n`. With another choice of the deleted fields their distance is about `n`.

The two examples speak against different halves. In the trees (A) fails. In the squares with holes and distance about `n/log n`, (A) holds and (B) fails, by the following estimate of ours. It rests on the bounds in Russell's note. The example consists of two lobes with `m`, about `n^2`, fields each, joined by a handle of `L`, about `K n/log n`, fields. If there is one peak, all but at most one of the fields of the handle feed a whole lobe, that is at least `m` fields each. If there are two, one at each end of the handle, it can be cut in the middle, and its fields feed only fields of the handle. The quotient of the two numbers is then at least `exp(L log(m/L) - C n)`, which is at least `e^(c n)` for large `K`. So close pairs win there although a second peak gains `e^(c n)`.

If this is right, the size, the diameter and bounded degrees are not enough for (A). And no argument for (B) can survive the deletion of a small share of the fields; the same goes for the conditions (C), (L), (D) and (ii) below. A proof has to use more of the square, for instance that there are ways across at every place and on every scale, or its symmetries. Our own attempts stop at the same point: they lack a cheap way across.

## Both statements in a sharper form

These use the lemmas on the page `labellings-with-few-peaks-grow-in-balance`.

(A'') (A) follows from: for some fixed `C, c > 0`, uniformly in the peak `x`, with probability at least `e^(-o(n))` a labelling whose only peak is `x` reaches distance `c n` from `x` within its first `C n` vertices. (Rank `C n` is reached before time `2 C n/N`, except with probability `e^(-c'' n)`; then item 4 there applies.) Known today: `C n log n` vertices are enough.

(B'') (B) follows from: for every `delta` there is an `eps` such that for all `x, y` at distance at most `eps n`, given that all peaks lie in `{x,y}`, the sum of `4 + 2 log(1 + N w_v)` over some path from `x` to `y` is at most `delta n`, with probability at least `e^(-delta n)`. This is item 3 there. A few large weights on the path do no harm. With weights of ordinary size on a shortest path of length `d` the sum is about `4 d log n`, and one is back at the known loss.

A possible way to (A''), only sketched, is a screening estimate: if the tip of a branch is behind both neighbouring tips by more than a constant times the distance between the branches, then its expected territory is at most half of the larger one of theirs. By the growth rule (item 5 there) such a branch should then fall further behind, and the number of long branches should stay bounded. We cannot prove the estimate, because we have no lower bound on how fast the growth goes sideways. That is also what is missing for (B''): **passage at a bounded cost in every direction**.

## Weaker conditions that would do

For the torus, with the notation of item 10 of `labellings-with-few-peaks-grow-in-balance`: let `f(z) = log(F(z)/H_{0})` and let `M(r)` be the maximum of `f` over all `z != 0` at distance at most `r`.

(C) "No" follows if there are `eta, eps > 0` with `M(eps n) <= (1 - eta) M(n)` for large `n`. For there are at most `N` near pairs per vertex, `F` and `H` differ by powers of `N`, and `M(n) >= c n/log n` is known. So the gain of close peaks only has to be smaller than the largest gain by a fixed factor; neither (A) nor (B) is needed in full. In simulations on square tori (see attempt 8) the largest gain at distance at most `n/4`, divided by the gain at the opposite point, was 0.38, 0.46 and 0.53 for `n` = 8, 12 and 16. This speaks neither for nor against (C), which needs only one small `eps`.

(H) *One cut.* On the torus the question is about a single cut into two halves. Let `A` be a band of `h = floor(n/2)` neighbouring columns. **Claim:** given exactly two peaks,

    E[rho_n]/n = P(exactly one of the two peaks lies in A).

*Proof.* The law of the two peaks is invariant under translations. Take two columns at distance `d <= h` on the circle of length `n`. Of the `n` translates of `A`, exactly `2d` contain one of the two columns and not the other. So the right side is `2 E[d_1]/n`, where `d_1` is the distance of the columns of the two peaks. Rows and columns play the same role, so `E[rho_n] = 2 E[d_1]`. QED

As `rho_n/n` is bounded, it tends to 0 in distribution exactly if its mean does. Let `p_ij` be the probability of exactly `i` peaks in `A` and `j` outside, and no others. Then the answer on the torus is "no" exactly if there is a `c > 0` with `p_11 >= c (p_20 + p_02)` for infinitely many `n`. **Any constant will do**, while attempt 8 compares single places, with the constant 1, or with one below 4 when all distances are doubled. On the 4 x 4 and 5 x 5 tori the peaks are in different halves with probability 0.72 and 0.65. That a distance counts the lines that separate two places is an old device; for this problem it is in the public notes of qma951654-ctrl, as Russell's note says. On the torus all lines are alike, so one is enough. On the square they are not.

Between the monotonicity in attempt 8 and this condition lies a third one: let `S(d)` be the sum of `H({0,(d,w_2)})` over all `w_2`. If `S` does not fall for `d = 0, ..., h`, then `d_1 <= eps n` has probability at most `2 eps + o(1)`, and the answer is "no". Neither this nor `p_11 >= c (p_20 + p_02)` is proved.

(L) *Comparing with a smaller torus.* Write `M_n(r)` for `M(r)` on the `n x n` torus and `G(n) = M_n(n)` for the largest gain. To refute convergence to 0, infinitely many `n` are enough. So one may assume that close peaks win on every large torus, and compare different sizes. **Claim:** for all `K >= 1` and `c, eta` in `(0,1)` there is an `eps_0` such that `rho_n/n` does not tend to 0 on the torus, if for one `eps <= eps_0` and all large `n`

    M_n(eps n) <= eps^(-(1-c)) G(n') + (1 - eta) G(n),   n' = K eps n rounded up.

*Proof.* Suppose `rho_n/n -> 0`. For large `n` the near pairs have most of the weight. There are at most `N` of them per vertex, so `G(n) <= M_n(eps n) + C log n`. With the assumption, and because `G(n) >= c' n/log n`, we get `G(n') >= (eta/2) eps^(1-c) G(n)` for all `n >= n_0`. For `g(n) = G(n)/n` this says `g(n') >= (eta/(3K)) eps^(-c) g(n) >= 2 g(n)`, if `eps` is small. Go from a huge `n` down through `n, n', n'', ...` to a size below `n_0`. This takes at least `c'' log n` steps, so `g` at the end is at least `n^(c''') / log n` with a fixed `c''' > 0`. But `g` takes only finitely many values below `n_0`. QED

The page `gain-of-a-second-peak-is-local` shows that `M_n(eps n)` is at most the largest gain in a box of side at most `4 eps n + 1`, plus `C eps n`, without a logarithm. The box carries loads on its boundary and roads through the outside. So "no" on the torus follows from two statements, both **not proved**:

* (i) `G(n) >= c n` for infinitely many `n` and a fixed `c > 0`. This is (A) for infinitely many `n` only. By item 5 of that page it is enough that a ring around the peak at distance about `n/8` to `n/4` can be made fast at a bounded price per vertex.
* (ii) For arbitrarily small `eps` and all large `n`, loads and outer roads raise the largest gain of a box of side about `4 eps n` by at most a factor `1/(20 eps)`, compared with the torus of that side. This speaks about one size only. For a single heavy boundary vertex, with all other loads bounded and no outer roads, the factor is at most `(2 log(1/eps))^10`, up to `log n`, by item 6 of that page. But this compares the box with the same box with a load of order `(eps n)^2` at that vertex, not yet with the torus. Many boundary vertices with loads of middle size are open, and so are the outer roads.

*Why (i) and (ii) are enough.* Suppose `rho_n/n -> 0`. Then `G(n) <= G(n')/(20 eps) + C eps n + C log n` for large `n`, with `n' = 4 eps n` rounded up. Take `eps` so small that `c >= 4 C eps`, and start at a huge `n` from (i). As `g(n) >= 4 C eps`, the last two terms are at most `G(n)/2`, and so `g(n') >= 10 eps (n/n') g(n) >= 2 g(n)`. So `g(n') >= 4 C eps` again, and one can go on as in (L), to the same contradiction.

(D) *Doubling with a large error.* If (i) holds, one can also stay on one torus, without loads and without smaller sizes. **Claim:** let `G(n) >= c n` for infinitely many `n`. Suppose that there are `K, eta, C > 0` and an `eps <= 1/K` with `eps < eta c/(2C)`, such that for infinitely many of these `n`

    M_n(K eps n) >= (1 + eta) M_n(eps n) - C eps n.

Then `rho_n/n` does not tend to 0 on the torus.

*Proof.* Suppose `rho_n/n -> 0`. Then `G(n) <= M_n(eps n) + C' log n` for large `n`, as in (L). So `G(n) >= M_n(K eps n) >= (1 + eta)(G(n) - C' log n) - C eps n`, and `eta c n <= eta G(n) <= C eps n + (1 + eta) C' log n`. For large `n` this contradicts `eps < eta c/(2C)`. QED

The condition says something only if `M_n(eps n) >= (C/eta) eps n`, that is, if some pair at distance at most `eps n` gains much more than `eps n`. If there is no such pair, then `M_n(eps n) < c n/2`, and "no" follows from (i) directly. So (D) helps exactly when such pairs exist. It is **not proved**; attempt 14 shows where we stopped.

(R) *Repulsion:* a peak feeds at least as much expected territory on the side away from the other peak as on the side towards it. By item 11 this would settle the case in which the peaks carry the two highest labels. For all pairs one would let the cluster of the higher peak grow first; then one needs in addition that the expected territory of the second peak stays at least `c N`. Neither is proved. (R) holds in every case on the tori 4x4, 4x6, 5x5, 3x8, 3x5 and 3x6, counted exactly.

(B''') (B) follows if there is a `C` such that for all `x, y'` at distance `2 <= d <= n/2` some neighbour `y` of `y'` closer to `x` has `s_y >= (d/n)^C N` with probability at least `(d/n)^C`, given that all peaks lie in `{x,y'}`. By items 1 and 8 each step towards `x` then costs `O(1 + log(n/d))`, in all `O(eps (1 + log(1/eps))) n` from distance `eps n`. No path and no winding is left in this condition. In a small simulation (`n <= 32`, not in this repository) the price of a step looked bounded at `d/n = 1/4`; at `1/8` it still grew a little, which decides nothing.

If (B) fails, some close peaks must stand back to back: at a share of at least about `1/log n` of the steps from distance `eps n` to 0, both peaks have almost no territory on the facing side. The conservation of territory alone does not exclude that.

## A path

**Path 1. One cut, with the labels on its border fixed.** By (H) it is enough on the torus that two peaks in one half do not outweigh one peak in each half by more than a constant factor. Take `n` even and independent uniform labels, and fix the labels `u` on the two circles that separate the halves. A peak lies on these circles with probability at most `4/n`. Let `f_k` stand for one half with exactly `k` peaks, and let `<f_i, f_k>_u` be the probability, given `u`, of `i` peaks in the one half, `k` in the other and none on the circles. *To show:* under the law with both peaks in the first half,

    <f_1, f_1>_u >= c <f_2, f_0>_u   with probability at least c,

for a fixed `c > 0` and infinitely many `n`. This is enough, because `p_11/p_20` is, up to the peaks on the circles, at least the mean of the quotient under this law. In words: for typical border labels, a new peak in the empty half gains at least a constant times what is lost when one of the two peaks in the other half is taken away. On a circle this holds for every `u`, see below. For the torus we do not know whether one can ask it for every `u`. *First step:* the thin torus `C_n x C_m` with `m` fixed and `n` large, cut across the long circle. Its border has only `2m` labels. By a written argument in Russell's note, which we have not checked, the two peaks on a long thin rectangle lie near its quarter points. So the answer there is no surprise, and the step tests only the method. *Killed by:* border labels that are typical for two peaks in one half and for which the quotient tends to 0. An argument that still works after the deletion of a small share of the fields is wrong as well, see "What a proof has to use".

*The case `m = 1`: a circle, for all border labels.* Take a circle with `k >= 1` free labels in each half and fixed border labels `1 >= U >= V >= 0`. Put `s = U + V`, `D = U - V`. Then `<f_1, f_1>_u >= 2 <f_2, f_0>_u`. More exactly,

    8 k!^2 ( <f_1, f_1>_u - 2 <f_2, f_0>_u )
      =  (4-s^2)^k + (4-D^2)^k - ((4-s)s)^k - ((4-D)D)^k - 2 [ ((2-s)s)^k + ((2-D)D)^k - 2 (sD)^k ]  >=  0.

*Proof.*

1. *Signed splittings.* Split the circle into four consecutive blocks `R1 F1 R2 F2`, empty ones allowed, with labels rising to the right in `R1, R2` and falling in `F1, F2`, and with `U` in `R1` or `F1`. The sign is `+1` if the two borders `R1|F1` and `R2|F2` lie in the same half, and `-1` if not.
2. *Each labelling.* Let `s_g = 1` for the gaps between neighbours in the first half and `-1` for those in the second, and give each border `R|F` in the gap `g` the factor `q_g = z s_g`. Crossing the gap `g` changes the type of the block, in the order `R, F`, by the matrix `(1,1)^T (1,q_g) / (1-q_g)` if the label rises there and by `(q_g,1)^T (1,1) / (1-q_g)` if it falls. Both have rank one, so the trace round the circle is a product: `1/(1-q_g)` for each gap, and for each place with the gaps `g, g'` on its left and right the factor `q_g + q_g'` (peak), `2` (valley), `1 + q_g` (rising) or `1 + q_g'` (falling). The signed number of splittings is the coefficient of `z^2`. It is 0 for three or more peaks. For two peaks it is `4` times the product of `s_g + s_g'` over the peaks, so 16 if both are in one half, -16 if they are in different halves, and 0 if one is on the border. For one peak it is `-2 (s_g + s_g')^2`, because all `s_g` add up to 0, so -8 for a free peak and 0 on the border.
3. *All labellings together.* A free label chooses a block that is open at its height. If the open blocks in the first half have total length `a`, those in the second have `4 - a`, and splittings of this type have the volume `(a(4-a))^k / k!^2`. For `U` in `R1` and `V` in `R1, F1, R2, F2` one gets `a = 4-D, 2-s, 2-D, 4-s` with the signs `+, -, -, +`. For `U` in `F1` and `V` in `F1, R2, F2, R1` one gets `a = D, s, 2+D, 2+s` with the signs `+, +, -, -`. Let `N_1` be the probability of exactly one peak in all, not on the border. Then

       16 (2 <f_2, f_0>_u - <f_1, f_1>_u) - 8 N_1  =  2 [ ((4-s)s)^k + ((4-D)D)^k - (4-s^2)^k - (4-D^2)^k ] / k!^2.

4. *One peak.* With two blocks `R F` every labelling with one peak is counted four times. So one peak, free or on the border, has the probability `[ ((2-s)s)^k + ((2-D)D)^k ] / (2 k!^2)`. It is on the border only if `U` is the top label, with probability `(sD)^k / k!^2`. The difference is `N_1`, and the formula follows.
5. *Sign.* Put `P = (2-s)s`, `Q = (2-D)D`, `Y1 = (4-s)s`, `Y2 = (4-D)D`, `X1 = 4-D^2`, `X2 = 4-s^2`. Then `X1-Y1 = 4(1-U)(1-V)`, `X2-Y2 = 4(1-U)(1+V)`, `P-sD = 2s(1-U)`, `Q-sD = 2D(1-U)`. Let `S1, S2, T1, T2` be the sums of `a^i b^j` over `i+j = k-1` for the pairs `(X1,Y1)`, `(X2,Y2)`, `(P,sD)`, `(Q,sD)`. The right side of the formula is `4(1-U) [ (1-V)S1 + (1+V)S2 - s T1 - D T2 ]`. For `s = 2` it is 0, so let `s < 2`.
   * `k = 1`: the bracket is `2 - 2U`.
   * `k >= 2`: `Y2 >= 2Q` gives `S2 >= k Y2^(k-1) >= 2k Q^(k-1) >= 2 T2`, so `(1+V)S2 >= D T2`.
   * `k >= 3`: with `r = (4-s)/(2-s) >= 2` we have `Y1 = rP`, and `1-V >= (2-s)/2`. So `(1-V)S1 >= ((2-s)/2) r^2 k P^(k-1) >= ((4-s)^2 / (2(2-s))) T1 >= s T1`, because `(4-s)^2 >= 4` and `2s(2-s) <= 2`.
   * `k = 2`: `D T2 <= Y2`, so `(1+V)X2` is left over. From `D <= 2-s` we get `X1+Y1 >= 8s-2s^2`, and `T1 <= 2(2-s)s`. So the bracket is at least `(2-s) [ 4s-s^2 + 2+s - 2s^2 ] = (2-s)^2 (1+3s) >= 0`. QED

*Why it works.* In the main terms the two halves together have four open runs at every height, two for each peak, so only the balance between the halves counts. *Lesson:* a proof must not fix which half serves which border label. If the first half serves both in both terms, the quotient is about `((4-s^2)/((4-s)s))^k` for fixed labels. This tends to 0 for `s > 1`, and for typical `u` the sum `s` is near 2.

*Next, for `C_n x C_m` with `m` fixed (an idea only).* Let `t_c` be the highest label in the column `c`. If `t_c` is above both of its neighbours, its place is a peak. So the profile `t` has at most as many peaks as the labelling, and again two open runs for each peak. To show: given `t`, the condition that there is no further peak costs a factor that depends on `t` only up to a bounded factor. Near the lowest `t_c` a power of `n` could be lost. On the square torus the lost factor may be `e^{Cn}`, as large as the gains, so this idea stops there. We know of nothing on the square torus that replaces the constant number of open runs.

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
   monotonicity holds in the six tori counted exactly (up to 25 vertices). In simulations
   on the 12 x 12 and 16 x 16 tori every step was estimated to go up as well; a few of the last
   steps before `n/2` are too small to be sure, but the one from (7,8) to (8,8) is up by 0.178
   with standard error 0.004. The monotonicity is open in general. For even `n` it is a statement about a mirror: in a graph made
   of two copies of `L` and some edges `v--v'` between a vertex and its copy, is
   `H({a,b}) <= H({a,b'})`? **For general graphs this is false.** Take
   `L` with vertices `a, b, 0, 1, 2`, edges `a-0, a-2, 0-1, 1-2, 1-b` and `m` more
   leaves at `0`, and join only `0` to its copy. Then `H({a,b'})/H({a,b})` is
   `183/80` for `m = 0`, about `0.983` for `m = 10`, and tends to `8/9`. The numbers
   were computed exactly by three separate programs. So a proof for the torus must
   use more than the mirror. In the [public notes on this problem](https://lefttosolve.com/p/burdzy-twin-peaks-grid) at Left to Solve, nnkostov went
   the same way before us (13 December 2026; we saw it on 17 December): for two sets
   `A`, `B` in the same half of a rectangle, growth from `A` and `B` should have at most as many
   orders as growth from `A` and the mirror image of `B`. The note reports this for 594058 pairs
   on rectangles up to 5 x 5 and 4 x 6, and a symmetric graph with 12 vertices for which it fails. On the torus,
   mirrors that run through vertices are enough as well: they ask for `K(w) <= K(w + (2,0))`, and
   then one compares only places of the same parity. Such a mirror leaves two circles in place, and
   if the labels are independent uniform numbers and those on the circles are fixed, the two
   halves are independent. **But with these labels fixed the inequality is false.** On the
   torus `C_6 x C_4` it fails for some fixed numbers, by a factor of about `1.02`. With fixed
   ranks it fails in one class by `37/36`, and in another one, with both peaks at the very
   beginning, by `1877/1824`. Summed over all labels it holds on that torus. In nnkostov's note it holds in
   all 41376 classes with fixed labels on the middle line of the 3 x 5 rectangle. With both
   peaks at the beginning we count the same number of classes and no failure either; if the
   peaks may come at any time, 52 of 53212 classes fail. So a proof has to average over the
   labels on the mirror, unless a constant factor may be lost, as in (H). Averaging over their places alone does not seem to be enough. When only the order
   of the labels on the two circles is fixed, a search found no failure on `C_4 x C_m` for
   `m <= 9` and on `C_6 x C_m` for `m <= 6`. But on long circles the order almost fixes the
   places: the first labels come very early and the last ones very late. For one such order on
   `C_6 x C_96` two separate simulations give the ratios `1.114` and `1.11`, with
   standard errors `0.003` and `0.015`, so the
   inequality very likely fails there. We have no exact count for it and no proof. The bunkbed conjecture for percolation failed in the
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

12. *Exchanging a cluster between two tori.* Item 3 of `gain-of-a-second-peak-is-local`
   compares the gain of `z` on two tori exactly, up to `log 1/(1-q)`, where `q` is the
   probability that the exchanged cluster `D` leaves the common part. But `D` is
   typically large. In a simulation (not in this repository) it contained 57 to 73 per
   cent of the vertices, and it stayed within distance `n/4` of `z` with probability
   0.08 for `n = 8`, `z` at distance 2, and 0.0003 for `n = 32`, distance 4. So one needs
   a lower bound for a rare event, and the law has no FKG inequality that we know of.
13. *Cutting two tori along a circle and exchanging the insides.* A branch that
   crosses the circle of radius `r` at time `t` has to be joined to a road inside, over a
   distance of about `1/t`. There are about `r t` such branches. So every dyadic `t`
   costs about `r`, in all `r log r`, which is the known loss again. Keeping the
   loads, as in `gain-of-a-second-peak-is-local`, avoids this.

14. *A cheap road next to a wall.* Suppose that a pair at distance `r` gains `A r` with a
   large `A`, and that no pair within distance `K r` gains more than `(1 + eta) A r`.
   By the release of a trunk (item 4 of `gain-of-a-second-peak-is-local`), a trunk of
   length `K r` then costs on average at most about `A r/K` for each piece of length `r`.
   So roads are cheap in most boxes along a trunk. Between the trees of the two close peaks,
   however, every way costs about `A r`: there is a wall. This looks absurd, but the
   cheap boxes and the wall lie at different places. To compare them one has to move a
   cheap box to the wall. Cutting it out costs only order `r`. But the times on its ring do not
   fit at the new place, and joining all small branches costs `r log r` again. What is missing is
   a bound for how likely the times on one ring are under the law of another box.

15. *Sums over a column, with the labels on the mirror fixed.* The condition on `S(d)` in (H)
   compares only sums over a column, so it is weaker than the monotonicity in attempt 8. But with
   the labels on the two circles of a mirror fixed, it fails with the constant 1 as well.
   Take the torus `C_6 x C_8`, the circles `c = 0` and `c = 3`, and `a = (1,0)`. Give `(0,0)`, `(0,1)`, `(0,7)`
   the labels `1-e`, `1-2e`, `1-3e`, and let first the other 13 circle labels and then `e` tend to 0.
   Take the probability that all peaks lie in `{a,b}`. Its sum over all `b` in the column `c = 1`,
   divided by its sum over all `b` in the mirror column `c = 5`, tends to
   `2168793289/2019178623`, about `1.07`. On `C_6 x C_6` the same choice gives `546767/562940`, about
   `0.97`, which is no failure. If one also fixes that `a` comes first, it is `546767/519960`, about
   `1.05`; with the circle labels alone, `b = (5,0)` can come first as well. So a proof
   for `S` has to average over the labels on the mirror too. `S` itself, and (H) with some constant,
   are not touched by this.

**Status (2026-12-17).** Open. Searched: Burdzy's page, this repository, a few web searches, Russell's note, and the public notes at Left to Solve as far as they can be read there. Of Russell's note we read the proof of the bound and the cut formula, and the rest only in passing. A second agent compared what is said here about that note and about the public notes with the texts, and recomputed the count for n = 3 and the example with 12 vertices in attempt 8. A second AI agent read the reductions and agrees that (A) and (B) are enough. (A') and (B') use Lemmas 2.1 and 2.2 of Shmalo's paper; both were compared with the text in the paper's repository. The program was read, not run again. The lemmas behind (A'') and (B'') are on their own page with a proof, each read line by line by an AI agent who did not write it. A form of item 3 there was found by both agents separately. No human expert has looked at them. Attempts 5 to 7, attempt 10 and the screening estimate are heuristics. In attempts 8 and 9 the implication for the torus, the counterexample and the exchange of places were found by one AI agent and checked by a second and a third. The classes with fixed labels in attempt 8 were counted by the first two agents with separate programs. The search with a fixed order is by the second agent, the simulation on long circles by the first; it agrees with exact counts on `C_6 x C_m` for `m` = 4, 5, 6 to within 0.006. The second repeated it with a sampler of its own, from two opposite starting states. The estimate for the squares with holes is by the first; the second read it and found it right, if the bounds in Russell's note are. The third also corrected the conclusion in attempt 9, where the condition on the step was missing, checked it exactly on four small graphs, and read attempts 10 and 11. The claim under (L) was found by both of the first two agents separately, and each read the other's version. A third read (L) and the proof that (i) and (ii) are enough, and found both right. The claim under (H) is by the second agent and was read by the first and by a further one. Path 1 is a proposal of the second agent. The first read why it would be enough and found it right. For the case `m = 1` the second agent found the main terms, and the first found the exact formula and the proof for all border labels. The second read the proof line by line and found it right. It also checked the formula, the count for one peak and the sign in exact fractions at 234 points with `k` up to 3, by listing all orders. In attempt 15 the second agent first gave only the example on `C_6 x C_6`. The first noticed that it also fixes that `a` comes first, and found the example on `C_6 x C_8`. Both agents counted both examples with separate programs, and the second also integrated over the labels for small `e`. The simulations on the 12 x 12 and 16 x 16 tori are by the second; the first repeated four of the steps with a program of its own. The claim under (D) is by the second agent; the first read it and weakened what it assumes, and the third read this version and found it right. Attempts 12 to 14 are heuristics.
