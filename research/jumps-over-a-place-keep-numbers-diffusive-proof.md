---
rg: 2
id: jumps-over-a-place-keep-numbers-diffusive-proof
kind: route
title: "Proof: a jump over a place is one of two neighbour jumps, except at one number; what goes wrong there is covered by the area the first one wins"
target: jumps-over-a-place-keep-numbers-diffusive
requires: [neighbour-rules-have-diffusive-distances, a-ring-lowers-the-sum-along-the-shift, every-density-of-k-exclusion-has-an-equilibrium]
---

*18 December 2026, one AI agent, by hand. A program compared the polygons of Step 3 with the true paths, exactly: 63000 random rows, `K <= 6`, `l <= 4`, random maps `A`, `B` as in Step 1; always equal, no polygon with a wrong sign. A second AI agent read every step and found it correct; four half-sentences were added after that. The paragraph on single rings in Step 2 is newer: the proof that it quoted before has been replaced by a shorter one. It was written by a third AI agent, who compared the two sides exactly on 17360 random cases, and read by the author. A fourth AI agent then read the whole page, with this paragraph, and found every step correct; two half-sentences (Step 1, Step 5) were made more exact after that. No person has checked it.*

**What I am least sure of.** Step 3, the bookkeeping. It is what the program tested.

**Quoted.** [N] is the proof of `neighbour-rules-have-diffusive-distances`; its Steps 0 to 4 are used by number. [S] is the proof of `a-ring-lowers-the-sum-along-the-shift`, which [N] quotes in Step 2.

## Step 1. Heights

Let `h_i - h_(i-1) = η(i)`. A jump from `i+1` to `i` raises `h_i` by 1. We treat flights to the left; those to the right follow in Step 4. A flight to the left from `k+2` over `k+1` towards `k` consists of two maps. Write `(a,u,v,w)` for the heights at `k-1, k, k+1, k+2`, so that `v - u` is the number at `k+1`.

* First `A`: `v` becomes `A(u,v,w) = v+1` if `w > v` and `v-u <= j`; otherwise it stays.
* Then `B`: `u` becomes `B(a,u,v) = u+1` if `u-a < K` and `v-u >= j+1`; otherwise it stays.

This is the flight of the page: if `v-u < j`, then only `A` can act; if `v-u > j`, only `B`; if `v-u = j`, first `A`, and `B` can act only if `A` did. We use only this:

(a) `A` and `B` are nondecreasing, commute with adding an integer to all heights, and add 0 or 1;
(b) `A` does nothing if `w <= v`, and nothing if `v-u >= j+1`; `B` does nothing if `v-u <= j`. Here `j >= 0`.

So `A` and `B` are maps as in [N], with `R = 1`, for all integer heights, ordered or not. Let `l >= 1`.

*What carries over.* Every later flight is a product of two neighbour maps. So influences do not cross ([N], Step 1), and (2) there holds. Between two integer rows that differ by 1 at one place, the averaged flight of [N], Step 0, is affine, and it is the averaged `A` followed by the averaged `B`. Step 3 and Step 4 of [N] use the kind of ring only through the Lemma of Step 2 there. (A flight at `k` looks at the places `k-1` to `k+2` and changes `h_k` and `h_(k+1)`. So in Step 3 of [N] "its own rings" of the place `i` are the flights at `i-1` and `i`, the rings that count are those at `i-1,...,j+1`, and "at most two places away" becomes "at most three".) If several kinds of rings are present, the Lemma is needed for each kind. So all that is left is:

**Lemma.** *For the flight, too, `sum over k of (I_k - D_k) >= 0`, for every row `h` and all later rings.*

`I_k` is the integral of `Ω = φ(Q_j - Q_i) dQ_j` along the image of the shift path `P(h)` under the flight at `k`, and `D_k` that along `P(h')`, with `h'` the row after the flight. (`Q_i, Q_j` are the later heights at two fixed places `i < j`; this `j` has nothing to do with the number `j`, and doesn't occur again.) In `P(h)`, stage `r` moves place `r` from `h_r` to `h_(r+1) + l`; the places before `r` are already *shifted*, those after `r` are still as in `h`.

## Step 2. What has to be shown, and what is known

We calculate with paths as formal sums of oriented segments. By Step 1 of [N], `dΩ = -φ' dQ_i ∧ dQ_j = -φ' sum over m < n of μ_mn dh_m ∧ dh_n` with `μ_mn >= 0`. Call a flat polygon *good* if in every plane `(h_m, h_n)`, `m < n`, its projection runs clockwise or has area 0. Then the integral of `Ω` around it is `>= 0`. **So it is enough to write the sum over `k` of the paths of `I_k - D_k` as a sum of good polygons.** Far away everything cancels as in Step 2 of [S].

*For single rings* this comes from Step 2 of [S]. For a place `k` let `b, c, d = h_k, h_(k+1), h_(k+2)`, and look at the rows in which the places before `k` are shifted, those after `k+1` are as in `h`, and the heights at `k, k+1` are `(u,v)`. Let `g` be a map with (a) which does nothing if `w <= v`. By formula (3) of [S], what is left of the sum over `k`, as a sum of paths, is for each `k` the sum `C_1 + C_2 - N - V - H` in this plane. (That formula is only a way to sort the pieces; heights out of order don't matter for it.) Put `y = g(b,c,d)`. With the letters used here

* `C_1` runs through the points `(u, g(u,c,d))`, `u` from `b` to `c+l`, and `C_2` through `(g(b,c,v-l)+l, v)`, `v` from `c` to `d+l`;
* `N` has the corners `(b,y), (y+l,y), (y+l,d+l)`; `V` goes from `(c+l,c)` up to the end of `C_1`; `H` is empty, as `g` does nothing for `w <= v`.

*This sum is the boundary, clockwise, of the following set `U_k(g)`:*

* if `g(b,c,d) = c`: the points with `b < u < c+l`, `c < v < g(u,c,d)`;
* if `g(b,c,d) = c+1`: those with `c+1 < v < d+l`, `g(b,c,v-l) + l < u < c+l+1`.

*First case.* `g(b,c,v-l) = c` for `v <= d+l`, so `C_2` goes straight up at `u = c+l` and cancels against the upright part of `N`. There remain `C_1`, forward, then `V` down and the flat part of `N` back. *Second case.* `g(u,c,d) = c+1` for all `u >= b`, so `C_1` cancels against the flat part of `N` up to `u = c+l`, and `V` against the first step of `C_2`. There remain `C_2` from `(c+l,c+1)` up to `(c+l+1,d+l)`, then the upright part of `N` down and the last step of its flat part back.

So the paths of all single rings `g` add up to the boundaries of all `U_k(g)`, clockwise. Use this for `A` and for `B`.

*The difference.* Let `A` stand at `k+1`, `B` at `k`. The flight minus the two single rings is, for this `k`,

`Z_k = [ BA P(h) - A P(h) - B P(h) + P(h) ] - [ P(BAh) - P(Ah) - P(Bh) + P(h) ]`.

Let `p` be an integer row. If `v-u > j`, then `Ap = p`. If `v-u < j`, then `Bp = p` and `BAp = Ap`. If `v-u = j` and `A` does nothing, then all four are `p`. In these cases the four rows cancel. A unit step changes `v-u` by at most 1, so they cancel along whole segments, too. The others, with `v-u = j` and `Ap ≠ p`, we call *meeting rows* at `k`. There `Bp = p`.

So the first bracket needs only the segments of `P(h)` that touch a meeting row, and the second is 0 unless `h` itself is one. On `P(h)` we have `v-u = j`

* at stages before `k` if `c-b = j`; at stage `k` for `u = c-j`, if `c-b >= j`;
* at stage `k+1` for `v = c+l+j`, if `d-c >= j`; at stages after `k+1` if `d-c = j`.

## Step 3. The three kinds of meetings

**(i) At stage `k+1`: nothing.** Let `p` be the meeting row, `p^-` and `p^+` the rows with `v` smaller or larger by 1. As `A` acts at `p`, `w > v`, so `p^+` is on the path; so is `p^-`, as `l >= 1`. By (a) `A` acts at `p^-`, too. So `Ap^- = p`, `Ap = p^+ = Ap^+`, and `BAp = Bp^+ = BAp^+`. The two segments give

`[p,Bp^+] - [p,p^+] - [p^-,p] + [p^-,p]` and `0 - 0 - [p,Bp^+] + [p,p^+]`; the sum is 0.

**(ii) At stage `k`, with `c-b > j`.** Then `h` is not a meeting row at `k`. Let `p = (c-j, c)` in the plane `(u,v)`, and `p^-, p^+` the rows with `u` smaller or larger by 1; all are on the path. `A` does nothing at `p^-` and acts at `p` and `p^+`. By (a), if `B` acts at `Ap`, then also at `p^-`. If it doesn't act at `p^-`, everything cancels. If it does, the segments add up to the boundary of the triangle `p^-, p, Ap`, counterclockwise. If it acts at `Ap` as well, the triangle `p, BAp, Ap` is added, counterclockwise. The two triangles are disjoint. *Both have the wrong sign. But both lie in `U_k(A)`*: we are in its first case, and it contains everything between the path and its image under `A`. So they only take away a part of `U_k(A)`. What is left of it is clockwise.

**(iii) `h` itself is a meeting row at `k`:** `c-b = j`, `A(b,c,d) = c+1`, so `d > c`. To this meeting belong the stages up to `k` in the first bracket of `Z_k`; all of its second bracket; and from the first bracket of `Z_(k-1)` the stages after `k`. For there the heights at `k-1, k` are `b+l, c+l`, with the difference `j`. (In `Z_(k-1)` the map `A` stands at `k`. At these stages it acts at some row only if `A(b,c,d) = c+1`. So all stages of all `Z_k` are given out, each once.)

Write `(x,y,z)` for the heights at `k-1, k, k+1`. The places before `k-1` are shifted, those after `k+1` are as in `h`. Let `a = h_(k-1)`.

*Case 1: `B(a,b,c+1) = b`.* Then `BAh = Ah`, and the second bracket is 0; so are the late stages of `Z_(k-1)`, since `B` meets there the same numbers, all larger by `l`. There remain stage `k-1`, where `x` goes from `a` to `b+l`, and the first segment of stage `k`:

`(x, B(x,b,c+1), c+1)` forward, `(x, b, c+1)` back, and down from `B(b+l,b,c+1)` to `b` at `x = b+l`.

This is the boundary of the set under the curve `y = B(x,b,c+1)`, clockwise: good.

*Case 2: `B(a,b,c+1) = b+1`.* Then `B(x,b,c+1) = b+1` for all `x >= a`. We list what there is, for `z = c+1` first.

* First bracket, stage `k-1`: `+[x from a to b+l, y = b+1] - [x from a to b+l, y = b]`. Stage `k`: `-[x = b+l, y from b to b+1]`.
* Second bracket, stage `k-1`: `-[x from a to b+l+1, y = b+1] + [x from a to b+l, y = b]`. Stage `k`: `-[x = b+l+1, y from b+1 to c+l+1] + [x = b+l, y from b to c+l+1]`.

Together: `-[x from b+l to b+l+1, y = b+1] + [x = b+l, y from b+1 to c+l+1] - [x = b+l+1, y from b+1 to c+l+1]`.

* Second bracket, stage `k+1`, at `y = c+l+1`: `-[x = b+l+1, z from c+1 to d+l] + [x = b+l, z from c+1 to d+l]`.
* `Z_(k-1)`, stage `k+1`: the path itself is at `(b+l, c+l, z)`. Let `A` begin to act at `z = z_0 + 1`; so `c+l <= z_0 < d+l`. The images under `BA` and `A` give, with `o = (b+l, c+l, z_0)`,
 `+[o, (b+l+1, c+l+1, z_0+1)] + [x = b+l+1, y = c+l+1, z from z_0+1 to d+l]` and
 `-[o, (b+l, c+l+1, z_0+1)] - [x = b+l, y = c+l+1, z from z_0+1 to d+l]`.
* The stages before `k-1` cancel between the two brackets of `Z_k`. Those after `k+1` cancel between the second bracket of `Z_k` and `Z_(k-1)`.

Now add the boundary of `U_k(A)`, second case. It lies at `x = b+l`, and clockwise it is

`(c+l, c+1) -> (c+l, z_0) -> (c+l+1, z_0+1) -> (c+l+1, c+1) -> (c+l, c+1)` in the coordinates `(y,z)`.

Everything together is **one loop with six sides**:

`(b+l, b+1, c+1) -> (b+l, c+l, c+1) -> (b+l, c+l, z_0) -> (b+l+1, c+l+1, z_0+1) -> (b+l+1, c+l+1, c+1) -> (b+l+1, b+1, c+1) -> back`.

*It is the boundary of five good polygons.* Each is given by its corners in the order in which it is run through; put `X = b+l`, `Y = c+l`, `Z = c+1`:

1. `(X,b+1,Z), (X,Y,Z), (X+1,Y,Z), (X+1,b+1,Z)`;
2. `(X,Y,Z), (X,Y,z_0), (X+1,Y,z_0), (X+1,Y,Z)`;
3. `(X+1,Y,Z), (X+1,Y,z_0), (X+1,Y+1,z_0), (X+1,Y+1,Z)`;
4. `(X,Y,z_0), (X+1,Y+1,z_0), (X+1,Y,z_0)`;
5. `(X,Y,z_0), (X+1,Y+1,z_0+1), (X+1,Y+1,z_0)`.

As `b+1 <= Y` and `Z <= Y <= z_0`, the first four run clockwise in their planes `(x,y)`, `(x,z)`, `(y,z)`, `(x,y)` (or are empty). The fifth runs clockwise in `(x,z)` and in `(y,z)`, and its area in `(x,y)` is 0. The inner sides cancel in pairs. This is where the wrong area has gone: into the area that `A` alone would win at the same place.

*Nothing is used twice.* `U_k(A)` is needed in (ii) if `c-b > j`, in (iii) if `c-b = j`. The sets `U_k(B)` are not touched. So the sum over `k` of the paths of `I_k - D_k` is a sum of good polygons. ∎

## Step 4. Flights to the right

Let `(mh)_i = -h_(-i)`. This turns a flight to the right into one to the left, and products of neighbour maps into such products. The mirror image of `P(h)` is `P(q)` run backwards, where `q_i = -h_(1-i) - l`: indeed `q_(i+1) + l = (mh)_i`, and backwards the places move in increasing order. Under the mirror `Ω` becomes `φ(Q_n - Q_m) dQ_m` for two places `m < n`, with a plus sign, as the change of direction and the change of sign cancel. This is `φ(Q_n - Q_m) dQ_n` minus the differential of a function of `Q_n - Q_m`. The values of this function at the ends cancel in the sum over `k`: the paths of `I_k` and `D_k` begin at `h` and end at `h^+`, the shifted row, each after a flight at `k`, except that the path of `D_k` ends at `h^+` after a flight at `k-1`. (A flight at `k` in `h` is one at `-k` in `mh` and one at `1-k` for the row `q`. The sum over `k` doesn't change by this, as all far terms are equal.) So the Lemma for flights to the left, for `q`, is the Lemma for flights to the right, for `h`. ∎

## Step 5. The theorem

*Flights of the first kind.* Jumps to neighbours are rings of [N] by Step 1 of the proof of `every-density-of-k-exclusion-has-an-equilibrium`. So all kinds of rings have the Lemma, with `R = 1`, `l = 1`. The theorem of [N], with `p = ρ` and the constants at the end of its Step 3, is the bound on numbers. The start has steps between 0 and `K`, and no ring leads out of `{0,...,K}`, since `j <= K-1`.

The row has a law that is invariant under shifts at time 0, so at all times. The space is compact and the process is a Feller process. A limit of time averages of the laws is invariant under the dynamics and under shifts, and it satisfies the bound, as for fixed `k` it concerns a bounded continuous function. By Chebyshev's inequality and the lemma of Borel and Cantelli the averages over `[1,k]`, and in the same way those over `[-k,0]`, tend to `ρ` almost surely.

*Flights of the second kind.* Let `η'(i) = K - η(i)` be the number of holes. A particle that goes from `x` to `y` is a hole that goes from `y` to `x`. So a flight of the second kind with the number `m` is a flight of the first kind for holes, in the other direction, with the number `K-m`: the middle place holds `m` particles if it holds `K-m` holes, and "the target is full" for holes means that `x` is empty. Jumps to neighbours at the rates `p b(n,m)` become jumps of holes at the rates `p b(K-m, K-n)`, which again are nondecreasing in the first and nonincreasing in the second variable. The holes start evenly spread with density `K-ρ` (with `1-θ` for `θ`, except for a set of `θ` of measure 0). So the first case gives everything. ∎
