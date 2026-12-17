# What the run has to show, for every degree from 5 to 64
Filed on 17 December 2026 (time and hash in the stamp file next to this one), before the parameter run and before the run that counts.
The lemma on several partners and the energy bound behind section 2 have been read by two AI agents who had no part in them; both found them
correct. The author of the bounds has checked this text. A second program is to be written from this text alone.

## 0. What a pass proves, and what not
A pass proves inequality (I) below for the degrees 5 to 64. The other degrees need no run of this kind:
* d = 3: proof by hand (pages of 17 December). d >= 65: five blocks of degrees with exact formulas (own page).
* d = 4: proof by hand (own page: theta(0) = .1862 as a closed formula, C(0) = .1944 with b = 3/m and th = 1/5).
The theorem on the full deck needs besides: the lemma on several
partners (behind section 2), the formula for h (section 1), and the frame proof. These are read by people and agents, not by the program.

## 1. The card: a lower bound for h(u)
d >= 3, D = d-1, l2 = 1 - 2 sqrt(D)/d, V = 2 l2. h(u) = entropy rate (natural logarithm) of one card on the d-regular tree given the
paths of the blockers; every other place is free with chance u, else blocked; every link rings at rate 1/d and exchanges the contents
of its ends. Known: h(0) = 0, and h does not fall when u grows.

*Heights.* Fix an end of the tree: every place has one parent (height +1) and D children (height -1). H(x) = D^height(x).
p has height 0, c is a child of p. At time 0 the places p and c are free, all others free with chance u, independently.
X_p, X_c = places at time tau of what lay at p and at c at time 0.
*Holes.* At first hole 1 = p, hole 2 = c. A ring is *visible* if one end is a hole, the other end o is not a hole, and o is blocked at
that moment. Then that hole moves to o. Only the first two visible rings before tau count.
*The function l.* Parameters: tau > 0, a whole number n >= 1, and any real numbers l0, k1, k2. [0,tau] is split into n equal cells. For a
ring at time s let s' be the MIDPOINT OF ITS CELL. (Allowed, since l may be any function of the blockers' paths.) For a time s let a = (1 + e^{-2s/d})/2, and for numbers g1, g2 > 0
    r(s; g1, g2) = log( (a g1 + (1-a) g2) / ((1-a) g1 + a g2) ).
No visible ring: l = l0. After the first one, at time s: l = l1 = k1 r(s'; g1, g2) with g_i = H(hole i) after the move. After the second:
l = k2 r(s'; g1', g2') + (1-k2) l1, with the new values g', and s' still belongs to the time s of the FIRST visible ring.
*Bound.* With A(l) = l + 1 - e^{-l} and B(l) = l - 1 + e^l, for every choice of the parameters
    h(u) >= J(u) := (uD/d) E[ A(l) H(X_p) - B(l) H(X_c) ].
The program has to give a certified lower bound J_(u) <= J(u). How it treats rings that are not visible is its own business, as long as
every such history is bounded from the safe side. Three things that are easily forgotten:
* After a visible ring the two holes have a common neighbour. A card that left one hole can enter the OTHER one through it.
* "This place has changed its content" and "the card is behind this place" are not independent.
* After q rings that were not visible at most q places outside the holes are known to be free. Every other place is fresh (free with chance u)
  or known to be blocked.

## 2. The energy: a lower bound C(v)
G(t) = 1 - (1 + (D-1)t)^{-1/(D-1)},  G1 = G(1),  rho = int_0^1 (1-G)^d dt = (1 - D^{-2/(D-1)})/2.
    q_k = binom(D,k) (1-G1)^{D-k} int_0^1 ( G1^k - (G1-G(t))^k ) dt,  0 <= k <= D            (sum over k: 1-G1)
    P(n,K) = binom(d,n) int_0^1 ( G1^n - (G1-G(t))^n ) dt · (coefficient of z^K in (sum_k q_k z^k)^{d-n}),  0 <= n <= d
(sum over n, K: 1-rho).
In words: every place has a random time in [0,1] and enters a set R at its time if no neighbour has entered before. P(n,K) is the chance that a
place of the d-regular tree is not in R, has n neighbours in R and K places of R at distance 2. Given n and K: m1 ~ Bin(n,1/2), m2 ~ Bin(K,1/2), independent; m = m1+m2, c = m1 + (2d/D) m2.
Parameters: th with 0 <= th < 1 + l2/2 and kap := th²/(2 l2) < 1, and any numbers b = b(m1,m2) >= 0. With w = 1 + n/d - kap:
    Pi = sum P w = 1 - kap (1-rho),      M = (1/Pi) sum P w (1+b)/(1+b(m+1)),      Gam = (1/Pi) sum P w b c,
    Lam = (2 + l2 - 2 th)/(2 l2) + 2 rho,      A_v = M + v(1-M),
    C(v) = (1/(2 l2)) · Pi (1-A_v) / ( Lam + Pi A_v Gam ).
Mass that is cut off in a sum has to be counted in M with the value 1 (this is b = 0). For fixed parameters C(v) falls in v.

## 3. The inequality
Grid: cells of width w = 1/500, u_i = i w. h_0 = 0, h_i = max(h_{i-1}, certified lower bound at u_i). Let
    T_j = w · sum over i >= j of max(0, 1 - h_i/V).
The sum ends at the first i with h_i >= V, and there has to be one with u_i <= 1. As h does not fall, T_j is an UPPER bound for
theta(v) = int_v^1 max(0, 1 - h(u)/V) du at v = u_j.
**(I)  C(u_{j+1}) > T_j   for every j >= 0 with T_j > 0.**
theta and C fall in v, so (I) gives C(v) > theta(v) for all v up to the first point where T = 0. All other layers have theta = 0 and are
covered by L >= k l2/20.

## 4. Errors that count
* Every integral over ring times is replaced by a sum over time cells in which EVERY factor is bounded from the safe side on the whole cell.
  No midpoint rule for an integral, no extrapolation. Or by a linear system with constant coefficients on each cell, entries >= 0 off the
  diagonal, whose solution is bounded from both sides. (The midpoints in section 1 belong to the definition of l; they are no error.) A term with parts of different sign: each part gets its own bound and its own weight.
* Rounding: intervals with outward rounding, or exact fractions, or a proved bound for the total rounding error, which is then subtracted.
* sqrt(D), logarithms and exponentials: bounds from both sides.
* The parameters (tau, n, l0, k1, k2 for each cell in u; th and b for each j) may be found in any way, in floating point. They are written to
  a file BEFORE the run that counts. The certified run only reads them.

## 4a. The choices, filed with this text
* Range: d = 5, 6, ..., 64. Cells in u of width 1/500. n = 20 time cells for l.
* Window: tau, l0, k1, k2 are searched for at u = 1/500 and at every 10th grid point u = 0.02, 0.04, ..., linear in between, written with 6
  decimals. The value h_i = max(h_{i-1}, certified J, u_i ((d-2)/d) log D) may be used; the last one is J for tau -> 0, l0 = log D.
* Energy: kap = 0.03 + 0.04 i, i = 0..14 (th = sqrt(2 l2 kap)), and for x = exp(-6.6 + 0.13 i), i = 0..44,
      b(m1,m2) = max(0, (sqrt(m/(x c)) - 1)/(m+1))  for m >= 1,   b = 0 for m = 0 and where a sum is cut off.
  For each j the best of these 15 x 45 pairs counts. Every pair gives a valid bound, so this is no search after the fact.
* Order: (1) this text is filed. (2) The programs are finished; their hashes are written down. (3) The parameter run. Its output is hashed.
  (4) The run that counts, once, for all 60 degrees.
* Known before filing: ONE trial. To measure the time, d = 16 was run as a whole, twice, with an earlier version of the program: it passed, smallest
  margin 0.0064 at v = 0. So d = 16 is no blind test. No other degree was run with this program. Older programs in floating point
  gave margins of 3 percent or more at 5 <= d <= 20 and at d = 25, 30, 40, 50.
* Two places in that earlier version were found unsafe by reading (the weight of an old link, twice). They are repaired before step (2).

## 5. Passed
* *Degree d passes* if (I) holds for all j with certified numbers. Print: smallest margin C(u_{j+1}) - T_j, and its j.
* *The run passes* if all 60 degrees pass in ONE run with the filed grid, the filed rules and the filed parameters.
* If a degree fails, the run has failed. That is written down first. A changed grid, rule or parameter is a new filing with a new run, and
  both results are reported together.
* The step sum of section 3 decides. No interpolation and no unequal split of the time are used to rescue a degree afterwards.

## 6. The second program (d = 5, 16, 64)
By somebody who has not seen the first one, from this text.
* Section 2: both programs print certified bounds for rho, Pi, M, Gam and C(v) at v = 0, 0.1, 0.3 with the filed parameters. The intervals
  have to meet, and none may be wider than 10^{-5}.
* Section 1: the second program gives its own certified lower bound for J, and (I) has to hold with it as well. In addition it simulates the
  process of section 1 at u = 0.05, 0.1, 0.2, 0.3, 0.4: the simulated J may not lie below a certified bound of either program by more
  than 4 standard errors.
* The law P(n,K): the second program simulates the random set of section 2 on a large piece of the tree, from the words alone, and compares the
  means of n, K, n², nK, K² (on the event that the place is not in R) with the formula. Each has to agree within 4 standard errors.
* If the two disagree, nothing has passed until the reason is found.

## 7. Outside this range
No trend is used anywhere. The degrees 3, 4 and from 65 on have their own proofs, see section 0 (3 and 65 on read by an outsider, 4 not yet). If one of these falls, the range of the
run has to be extended, by a new filing.
