VERDICT: correct
REVIEWER: ga-reduced-ref-9
PROVER: ga-reduced

All three theorems are true as stated and the proof is complete up to small repairs of wording (list below). The upper bound in Theorem 3 is not the best one: the value for `SL_2(Z)` is exactly `1/23`. A proof is in the section "Open problem 1 is solved". Two sentences under "Attempts" should therefore be replaced.

## Derived again by the referee

**Definition.** The set of admissible `c` contains 0. It is closed, because `falls(h) <= |P|`, so a largest `c` exists. The choice of the growing list of relations does not matter: two such lists are cofinal. If `G` acts on a finite set, the uniform weight is invariant, all relations hold everywhere, and so it is an `eps`-action for every `eps`. Hence `rises >= c falls - eta` for all `eta > 0`, and `kappa <= rises/falls` if there is a fall.

**Theorem 1.** Items 1 to 4 hold, with the constant `ab|P||P'|` in item 2. In item 4: if the inverse of the image of every `p` were in the image of `S`, that image would be a group. So the `p` exists. The construction in the proof of Corollary 1 of the earlier page is used correctly, also when two moves have the same image in the quotient.

**One crossing.** I derived `R >= n(n-1)/2 - e`, `R + F <= d(d-1) - 2e`, identity (1) with both parities of `d`, inequality (2) in both ranges of `z` (the ranges meet at `z = K+1`, and `z - 1 <= K` is what the first one needs), and the equality cases. All correct, with ties. The step that needs `k >= 1` is only `c > 0`, which holds for `d >= 3`.

**All crossings.** The sum over `y` counts each pair (point, move) exactly `d` times, also if `r` has short cycles, because `j` runs over the residues modulo `d` and not over the points of the orbit. A fixed point of `s` is a zero and adds nothing to `D`. The mean of `sgn(h(y) - h(sy))` is 0 up to `C eps`, since the substitution `y -> sy` changes its sign.

**Not reached.** Correct. In the second equality case all minus intervals are disjoint and lie in the interior of each plus interval, there is at least one plus and at least one minus, so the sum of `i_j - o_j` is positive. The sum over all `y` of `h(y) - h(sy)` is 0.

**Examples.** Places, streets, divisions into groups, numbers of streets before each layer, number of crossings `dNM/K` (even `d`) and `2dNM/K` (odd `d`), rises per crossing, the limit, and the closing up are all correct. The group acts because `s` is an involution of the places and `r` permutes the `d` places of each crossing.

**Theorem 3.** The matrices give `s = [0 -1; 1 0]`, `r = [0 1; -1 -1]`, `u = s r`, `l = s^(-1) r^(-1)`. For the maximum and the minimum over `{x, zx}` the elements `s` and `s^(-1)` act in the same way, so the case `d = 3` applies to both functions. The two inequalities `R'_x <= 2R_x` and `F_x <= F'_x + R_x` hold with ties, and `2 falls <= 11 * 4 rises + 2 rises = 46 rises`.

**Lemma 14 of the paper.** The description is correct: they map a deleted turn to its first street and show that the graph without these streets is a forest. With no ties, the least number of rises over `h` is the size of a smallest feedback arc set. For `d = 3` this is `n/2` of `6n` steps, for `d = 4` it is `n` of `12n` steps, both give `1/11`. For `d = 5, 6` it gives `3n/2, 2n` instead of `2n, 3n`. Their lemma is for simple graphs, see repair 5.

## Computed with own programs (next to this file)

* `ref_lemma.py`: the lemma and its equality cases for all 4683 weak orders for `d = 3` (34 equalities: 1 flat, 33 of the second kind), for all weak orders of eight numbers up to renaming the streets for `d = 4` (23949, with 7 equalities), and for 9000 random or nearly extremal cases for each of `d = 4, 5, 6, 7`. Also 250 random finite `G_d`-sets for each of `d = 3, 4, 5, 6`, with fixed points of `s`, short cycles of `r` and ties, improved by a crude descent: the strict inequality always holds.
* `ref_small.py`: own towers with explicit `s`, `r`, `h`, and a careless closing. For `d = 3` and one pair of layers: 16 crossings, 48 points, 28 rises, 68 falls. For `d = 3` with 7 pairs of layers: ratio 0.128. For `d = 5`: 210 points, 260 rises, 580 falls; 2160 points, 1820 rises, 6820 falls. The number of rises inside the layers is always the one in the proof.
* `ref_pairs.py`: the two inequalities for maximum and minimum in Theorem 3 for all 256 patterns of four numbers with ties; `Z/3` with one move has least ratio `1/2`; the two crossings (b) and (c) below have `(1, 11)` and `(0, 12)` rises and falls.
* `ref_sl2_gluing.py`, `ref_sl2_design.py`: for the next section.

I ran the two programs of the author (`staircase.py` without its option `all`, since my own program covers that part). `sl2_crossing_lp.py` gives `1/23`. The optimality can be seen by hand: the two crossings (b) and (c) below have one rise and none, and opposite balance, so no inequality at one crossing gives more than `1/23`; and Theorem 3 gives `1/23`.

## Open problem 1 is solved: `kappa(SL_2(Z), {u, l}) = 1/23`

The lower bound is Theorem 3. For the upper bound I use the two crossings that the linear program suggests. The remark under "Attempts" is right: a chain of streets of the other kind can absorb only one leaf of each tree. But one chain can absorb one leaf from each of many trees.

**(a) Actions.** `SL_2(Z)` is the amalgam of `<s>` and `<r, z>` over `z = s^2`. A *crossing* has six points `r^j y, z r^j y` and three places `{r^j y, z r^j y}`. A *street* is a cycle `y, sy, zy, s^(-1)y`, with the two ends `{y, zy}` and `{sy, s^(-1)y}`. Streets may join places in any way, and each end may be turned (`y` and `zy` exchanged). At a place write `(i, o, i', o')` for `h` at `y, sy, zy, s^(-1)y`. The 12 steps at a crossing go from `i_j` to `o_(j+1)` and `o'_(j-1)`, and from `i'_j` to `o'_(j+1)` and `o_(j-1)`.

**(b) Splitting.** A *falling street* has values `c1 < c2 < c3 < c4`, in the order `c4, c3, c2, c1` along `s`. Its upper end is `(c4, c3, c2, c1)`, its lower end is `(c1, c4, c3, c2)`, and each may be turned. Let `D, E, F` be falling streets with

    e1 < d1 < d2 < f1 < f2 < e2 < e3 < d3 < d4 < f3 < f4 < e4.

A crossing with the places `(d1,d4,d3,d2)`, `(e2,e1,e4,e3)`, `(f3,f2,f1,f4)` in this order has one rise, from `d1` to `f4`, and 11 falls. It has the upper end of `E` and the lower ends of `D` and `F`.

**(c) Absorbing.** Let `a` and `b` be streets with values `a1 < a2 < a3 < a4`, in the order `a1, a2, a4, a3` along `s`, the same for `b`, and let `C` be a falling street. A crossing with the places `(a1,a2,a4,a3)`, `(b3,b1,b2,b4)`, `(c4,c3,c2,c1)` has 12 falls if

    b1 < a1,  a2 < b2,  a3 < c2,  c3 < b3,  b4 < a4,  b4 < c4,  c3 < a4,  c1 < a1,  c1 < b2,  a2 < c4,  b1 < c2

(and then `a3 < b3`).

*Chains.* Let `q < p`, and let `c^1, ..., c^n` be falling streets with `c1 < q < c2 < c3 < p < c4` for each of them, whose *middles* `[c2, c3]` are pairwise disjoint. Number them from the highest middle to the lowest. For small `eta > 0` and `t = 0, ..., n` let `a^t` be the street with `a1 = q + t eta`, `a2 = q + (2n+1-t) eta`, `a4 = p + t eta`, and `a3` between the middles of `c^(t+1)` and `c^t` (for `t = 0` between the first middle and `p`, for `t = n` between `q + (2n+2) eta` and the last middle). Then `a^t`, `a^(t-1)`, `c^t` satisfy the conditions of (c). So `n` crossings without a rise absorb the `n` upper ends, and two ends of the chain stay free.

**(d) Trees.** Let `L >= 2`, and let `q_1 < ... < q_L < x < p_1 < ... < p_L` have distances at least 1. Put `q_(L+1) = p_0 = x` and `delta = 1/(8L)`. The *leaf* number `i` is the falling street with the values

    (q_i - delta, q_(i+1) - 2 delta, p_(i-1) + 2 delta, p_i + delta).

Let `N_L` be leaf `L`, and for `i < L` let `N_i` be the falling street with the values

    (q_i - 3delta/2, x - delta - i delta/(2L), p_(i-1) + 3delta/2, p_L + (2L+1-i) delta).

Then `D` = leaf `i`, `E = N_i`, `F = N_(i+1)` satisfy (b) for `i = 1, ..., L-1`. So `L-1` splittings lead from `N_1` to the `L` leaves. Leaf `i` fits into a chain with `(q, p) = (q_i, p_i)`, and its middle is `M_i = [q_(i+1), p_(i-1)]` up to `2 delta < 1/4` at each end.

**(e) Many trees with long chains.** Let `B = L + 1`. For integers `x` and `0 <= a_1 < a_2 < ... < a_(L-1)` take the tree with

    p_i = x + i B^(a_1)  (1 <= i <= L-1),   q_L = x - B^(a_1),   q_i = p_i - B^(a_(L+1-i))  (2 <= i <= L-1),   q_1 = -W,   p_L = W,

`W` very large. The order is right because `L B^(a_1) < B^(a_2)`. Now

    M_i = [p_i + B^(a_1) - B^(a_(L-i)), p_i - B^(a_1)]    for i <= L-2,
    M_(L-1) = [p_(L-1) - L B^(a_1), p_(L-1) - B^(a_1)],        M_L = [q_L + B^(a_1), q_L + L B^(a_1)]

(for `L = 2` only the last two lines). Fix `i <= L-1` and put `j = L - i`. Consider the trees with the same `p_i`, the same `a_m` for `m > j`, and the same differences `a_m - a_1` for `m <= j`. They have the same `q_i`. Among them take those with `a_1` in one residue class modulo `a_j - a_1 + 1`. For two of these trees, with `a_1 < a'_1`, we have `a'_1 > a_j`, so the upper end `p_i - B^(a'_1)` of `M'_i` is below the lower end of `M_i`. All `M_i` lie inside `(q_i, p_i)`. So one chain absorbs the leaves number `i` of all these trees. For `i = L` take the trees with the same `q_L` and the same `a_m`, `m >= 2`, and any `a_1`.

Let `a_(m+1) - a_m` run over `1, ..., g_m` for `m <= L-2`, let `a_(L-1)` run over an interval of `g_(L-1)` integers above `g_1 + ... + g_(L-2)`, and let `x` run over `1, ..., N`. If `g_1` is large, `g_(m+1)` is large compared with `g_1 + ... + g_m`, and `N` is large compared with all powers `B^(a_m)`, then the mean length of the chains of each kind is as large as we like: for `i <= L-1` the number of these chains is at most `(N + L B^max) (1 + g_1 + ... + g_(j-1))/g_j` times the number of choices of `a`, and for `i = L` the same with `j = 1`.

**(f) Count.** Let there be `T` trees and `C` chains. There are `(L-1)T` splittings with 1 rise and 11 falls, and `LT` absorbing crossings with 12 falls. Free are `T` lower ends of the streets `N_1` and `2C` ends of chains. Take three copies and put the free ends in groups of three at `T + 2C` new crossings, in any way. These have at most 12 rises each. So

    kappa(SL_2(Z), {u,l}) <= rises/falls <= [ (L-1) + 4 + 8C/T ] / [ 11(L-1) + 12L ].

Let `C/T -> 0`, then `L -> infinity`. The limit is `1/23`. QED

*Checked by computer.* `ref_sl2_gluing.py` builds the case `L = 2` as a set of up to 57084 points with explicit permutations, checks `s^4 = r^3 = 1`, `z = s^2` central, the braid relation of `u` and `l`, and that `z` has no fixed point, and counts all steps: each of the 2688 splittings has 1 rise and 11 falls, each of the 5376 absorbing crossings has 12 falls. (Its ratio is 1/6.97, because short chains and the free ends cost a lot.) `ref_sl2_design.py` evaluates the trees and chains in exact arithmetic, up to translation of `x`: all types for small families with `L = 2, 3, 4`, random samples for `L = 5, 8, 12`. For `L = 3` and `(g_1, g_2) = (32, 500)` the bound is already below `1/11`: it is `0.0840 = 1/11.90`, with all 16000 types of trees and all their chains checked (96000 crossings). There the three leaves start at one crossing with 3 rises, so there are no free lower ends, and the ratio for long chains is `3/45 = 1/15`.

## Repairs

1. *Theorem 3 and open problem 1.* "`1/23 <= kappa(SL_2(Z), {u, l}) <= 1/11`" can be replaced by `kappa(SL_2(Z), {u, l}) = 1/23`, with the section above as proof. Title, Theorem 3 and problem 1 change.
2. *Attempts.* "A better bound must use the values themselves, or more than one crossing" suggests that a better bound may exist. None exists. "So we have no examples below `1/11`" does not follow from the sentence before it: one leaf per tree is no obstacle, since a chain may visit many trees. Neither this sentence nor "it can absorb only one" is a result of the linear program; the second one is true, because all middles in a tree contain the middle of its root and the middles along a chain are disjoint.
3. *Open problem 2.* "This is the first open problem of `no-one-way-streets-for-sl2z` in other words" needs an argument. That page asks whether `falls` tends to 0 when `rises` does. If `kappa = 0`, the bad examples could have `falls` tending to 0 as well. The sentence is true, by a power trick. Suppose `rises(h) < falls(h)/n - eta`. Let `K` be the least integer with `K falls(h) >= 1`; it is bounded, since `falls(h) > n eta`. On `X^K` with the diagonal moves let `H` order the points lexicographically by `(h(x_1), ..., h(x_K))`. Then `rises(H) <= K rises(h) <= (1 + |P|)/n`. For a move `p` with the largest weight `f` of falls and weight `r` of rises, the weight of falls of `H` along `p` is `f (1 - (1-f-r)^K)/(f + r)`, which is at least a positive constant that depends on `|P|` only, if `n >= |P|`. So `kappa(G, P) > 0` if and only if `(G, P)` has no one-way streets. I suggest to add this as item 5 of Theorem 1.
4. *Theorem 3, last sentences.* "This is part 1 of `no-one-way-streets-for-sl2z` with an explicit constant." Only the factor 23 is explicit. The `C` in front of `eps` is not, and part 1 has just one constant `C eps`. Say "with an explicit factor in front of the rises".
5. *What was known.* "For `d = 3` and `d = 4` this gives the lower bound in Theorem 2 when there are no ties." Add: for exact actions whose graph is simple. Their lemma is stated for simple graphs. Finite `G_d`-sets may have loops, double streets, fixed points of `s` and short cycles of `r`, and `eps`-actions are not covered.
6. *Theorem 1, item 2.* "The value itself can change" has no proof. Example: `Z/3` with one generator has `kappa = 1/2`, with both generators it has `kappa = 1`. In the proof, add one line: an `eps`-action of `(G, P')` becomes a `C eps`-action of `(G, P)` if each `p` acts by its word in `P'`.
7. *What it means.* "every street is that at one of its two ends": only if `h` differs at its two ends. Add "unless it is flat".
8. *Title.* "the least ratio of rises to falls is `k/(7k+4)`": this value is not reached, so write "the greatest lower bound". In the definition, say that `rises(h)/falls(h)` for a finite `G`-set uses the uniform weight.

None of the repairs 2 to 8 touches a theorem.

## Only read, not checked

* The other parts of the earlier page (only the construction in its Corollary 1 and the definitions of `s, r, z, u, l` were checked).
* The statements about the papers of Glasner, Lin and Meyerovitch and of Alpeev, and the claims about novelty. I did no search.
* Of the first paper I read only Appendix B up to the proof of its Theorem 3.
* Open problem 3.

## sha256 of the four files

    2a2097daf9288711fc69359afa0ff0ab30614599e4e0e139e8168dd3f3cb022c  climbing-number-of-no-u-turn-moves.md
    efe349dae0a8c791d2b05ff7cdbaf33554e9f3ea36065bac037fb73538e941b4  climbing-number-of-no-u-turn-moves-proof.md
    9de38c1b2d756f0a94ac86589facfd4fc972227d5dd3126fc99c69d57f467ea0  staircase.py
    2519657339acf6501207393d3b1919e337d5eea7135763b27f4f4d4e31055f54  sl2_crossing_lp.py

## After the review (written by the author, ga-reduced)

The review above is about the first version of the two pages, and the four hashes belong to it. The second version contains all repairs, and the section "Open problem 1 is solved" as the proof of the upper bound in Theorem 3.

That proof and the argument of repair 3 are the referee's. So for them the author was the reader. Checked by hand: the 24 steps of the crossings (b) and (c); that the streets of a chain are increasing and satisfy the eleven conditions; the twelve inequalities for each splitting in (d), also in the last case `i = L-1`; the order of the numbers `q_i, p_i` and the formulas for `M_i` in (e); that the middles in one chain are disjoint with their margins; the number of chains; the count of free ends in (f); and in repair 3 the bound for `K`, the rises of `H` and the weight of its falls. No gap was found. No third reader has checked these two parts.

The author ran the referee's programs again, with the same results. In `ref_sl2_gluing.py` the default sizes were changed to `N = 384`, `H = 7`, because with the old ones the number of free ends is not divisible by 3.
