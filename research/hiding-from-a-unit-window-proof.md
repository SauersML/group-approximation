---
rg: 2
id: hiding-from-a-unit-window-proof
kind: route
title: A lattice permutation, a staircase, and the average over all windows
target: hiding-from-a-unit-window
requires: []
---
The big square is [0,m] x [0,m]. A window that sticks out of it can be pushed back and then sees at least as much, so for parts 1 and 2 we only look at windows [s,s+1] x [t,t+1] with 0 <= s, t <= m-1.

## 1. m² squares with one of the two properties

Number the columns i = 0,...,m²-1 of width 1/m, and the rows in the same way. Write i = qm + r with 0 <= q, r < m and put a square of side 1/m into column i and row

    π(i) = (m-1-q) + rm.

This is a permutation of 0,...,m²-1. (For m = 2 it is 1,3,0,2, the pinwheel; for m = 3 it is 2,5,8,1,4,7,0,3,6.)

**(a) The squares in m consecutive columns have rows that differ pairwise by at least m.** Let the columns be n,...,n+m-1 with n = qm + r. The columns up to qm+m-1 have the rows (m-1-q) + ρm with r <= ρ < m, the others the rows (m-2-q) + ρm with 0 <= ρ < r. In increasing order the second kind comes first, and neighbours differ by m or m+1.

**(b) No window sees more than 1/m².** Let s = (n+σ)/m with a whole number n and 0 <= σ < 1. The window sees the part 1-σ of the width of column n, all of the columns n+1,...,n+m-1, and the part σ of column n+m. (If σ = 0, column n+m is not needed.) In the same way let v(y) be the part of the height of row y that the window sees: with t = (k+τ)/m it is 1-τ for y = k, 1 for k < y < k+m, τ for y = k+m, and 0 for all other rows. If some rows differ pairwise by at least m, the sum of v over them is at most 1: if one of them is strictly between k and k+m, all others have v = 0; otherwise only k and k+m count. The area seen, in units of 1/m², is

    (1-σ) [ v(π(n)) + ... + v(π(n+m-1)) ] + σ [ v(π(n+1)) + ... + v(π(n+m)) ],

and by (a) both brackets are at most 1.

So |E| = 1 and ω(E) = 1/m² for the union E of the closed squares.

**With (C) alone.** The squares in the columns i and i+1 both have a side on the line x = (i+1)/m. Join these two sides by a segment on this line, for each i. The union is connected, and neither |E| nor ω(E) changes.

**With (L) alone.** Replace each square by a square of side w < 1/m with the same lower left corner. The projections of the small squares to each axis are disjoint, so each line meets at most one of them. The proof of (b) stays the same, with one change: for s = (n+σ)/m the window sees the part σ' = min(σ/(mw), 1) less of the square in column n, and exactly the part σ' of the square in column n+m, because this square begins at distance exactly 1 to the right of the other one. The same holds for the rows. So ω(E) = w² and |E| = m² w².

## 2. 2m-1 squares with both properties

Let 0 < w <= 1/m. Take squares S_0,...,S_{2m-2} of side w. The lower left corner of S_0 is (0,0), and we go from one lower left corner to the next by the steps (w,1), (1,w), (w,1), (1,w), and so on. After 2m-2 steps we are at (m-1)(1+w) <= m-w in both coordinates, because mw <= 1. So all squares lie in the big square.

*Segments.* If the step from S_i to S_{i+1} is (w,1), then the upper right corner of S_i lies on the vertical line through the lower left corner of S_{i+1}, at distance 1-w below it. Join the two corners by a vertical segment. For a step (1,w) join them by a horizontal segment in the same way. The union E is connected.

*Lines.* Going from the lower left end of E to the upper right end, squares and segments follow each other, each beginning in the point where the one before it ends, and each lies in the closed upper right quadrant at its beginning. So for a vertical line the pieces that it meets are consecutive, and each two consecutive ones meet on it in their common corner; so the line meets E in an interval. The same holds for horizontal lines.

*Windows.* Let S_i have the lower left corner (x,y). S_{i+2} has the lower left corner (x+1+w, y+1+w). If a window [s,s+1] x [t,t+1] sees a part of S_i of positive area, then s < x+w, and it does not reach S_{i+2} or any later square. So it sees at most two squares, S_i and S_{i+1}. Let the step between them be (w,1). If the window sees a part of S_{i+1}, then t+1 > y+1. It sees the part min(1,(t-y)/w) of the height of S_{i+1} at most, and at most the part 1 - min(1,(t-y)/w) of the height of S_i. So together it sees at most w². The step (1,w) is the same with x and y exchanged.

So ω(E) = w² and |E| = (2m-1) w².

## 3. The average over all windows

Let E have the properties (C) and (L), and let a, b <= m be the lengths of its projections to the horizontal and the vertical axis; they are intervals. Let Q = [0,1] x [0,1] and W_z = z + Q. The window W_z meets E exactly if z lies in E - Q = {e - q}.

**|E - Q| = |E| + a + b + 1.** First let E' = E + [-1,0] x {0}. Every row of E is an interval and becomes longer by 1, so |E'| = |E| + b. The projection of E' to the horizontal axis has length a+1.

*Every column of E' is an interval.* The column of E' at x consists of all heights y of points of E in the strip T = [x,x+1] x R. Suppose that E has points p and q in T, p above and q below the height y0, but no point of T at height y0. As E is connected, it has a point at height y0, outside T, say to the right of T. By (L) it has no point at height y0 to the left of T, or in T. Let z = (x+1,y0). So E misses the horizontal ray from z to the left. If E also misses the vertical ray from z upwards, then these two rays separate p from q, because the open upper left quadrant at z contains p and not q; this is impossible as E is connected. So E has a point above z on the vertical line through z, and in the same way one below z. By (L), z is in E, a contradiction. If the point at height y0 lies to the left of T, take z = (x,y0) and the ray to the right.

So adding {0} x [-1,0] makes every column of E' longer by 1, and |E - Q| = |E'| + (a+1) = |E| + a + b + 1.

**The inequality.** By Fubini, the integral of |E ∩ W_z| over all z is |E| |Q| = |E|. The integrand is at most ω(E), and it is 0 outside E - Q. So

    |E| <= ω(E) ( |E| + a + b + 1 ) <= ω(E) ( |E| + 2m + 1 ). ∎
