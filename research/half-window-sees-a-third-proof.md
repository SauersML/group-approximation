---
rg: 2
id: half-window-sees-a-third-proof
kind: route
title: Find the centre, count the tails, and look through three windows or through the middle one
target: half-window-sees-a-third
requires: []
---
## 0. Notation and three simple facts

The big square is B = [-1,1] x [-1,1], O = (0,0). E is compact, connected and meets every horizontal and vertical line in an interval or not at all. ω is the largest area of E in a window. We assume **ω < 1/2** and show **|E| <= 3ω**; this is the theorem.

For 0 <= l, h <= 1 let W(l,h) = [-l, 1-l] x [-(1-h), h]: the window that reaches l to the left of O, 1-l to the right, h up and 1-h down.

The axes cut B into four closed corner cells SW, NW, NE, SE. They are windows. Let S, N, K, M be the areas of E in SW, NW, NE, SE; each is at most ω. If E has no point in one of the four open cells, the other three windows contain E up to area 0 and we are done. **So let E have points in all four open cells.**

**(Q) Four quadrants.** If z is not in E, one of the four open quadrants with corner z contains no point of E.
Proof. E misses one of the two horizontal rays from z and one of the two vertical ones, say the left and the lower one. The two rays together with z separate the open lower left quadrant at z from the rest of the plane. As E is connected, it misses this quadrant, or lies in it and misses the other three. ∎

By (Q), O is in E. Let {x : (x,0) in E} = [-j,k] and {y : (0,y) in E} = [-i,t]. So j, k, i, t in [0,1] say how far the axes belong to E to the left, right, down and up.

In each cell we describe a point by its distances (x,y) from the vertical and from the horizontal axis. The horizontal axis belongs to E up to a distance a and the vertical one up to b: (a,b) = (j,i) in SW, (j,t) in NW, (k,t) in NE, (k,i) in SE. If a point of E in the cell has x <= a, its column contains (x,0), so E contains the whole segment from the point to the horizontal axis; we say the column is *anchored*. If y <= b, the row is anchored.

**(F) Filling.** If (x,y) is a point of E in a cell, then E contains the rectangle [0,min(a,x)] x [0,min(b,y)] of this cell.
Proof. If one side of the rectangle is 0, it is a part of an axis and belongs to E by the choice of a and b. Otherwise let z be in its interior. The four open quadrants at z contain O, the point (x,y), the point (a,0) and the point (0,b). By (Q), z is in E, and E is closed. ∎

**(T) Tails.** All points of E to the left of x = -j lie on one side of the horizontal axis. The same holds to the right of k, above t and below -i, with the axes exchanged where necessary.
Proof. Let p above and q below the axis be points of E to the left of -j. Take z = (-s,0) with s > j and z to the right of p and of q. Two of the quadrants at z contain p and q, the other two contain points of E in the open cells NE and SE. By (Q), z is in E, against the choice of j. ∎

So the *left tail* (the points left of -j) lies in SW or in NW, and similarly for the right, top and bottom tail. If the left tail lies in SW, then all points of E in NW have x <= j, and all columns of E in NW are anchored. If a tail is empty we may say that it lies in either cell.

**(P) Parts of anchored rows.** An anchored row of E in a cell is an interval [0,p] with p <= 1. The part of it with x <= r is at least r times its length, and at least r/p0 times its length if p <= p0 and r <= p0. The same for columns.

A point (x,y) of E in a cell is *far* if x > a and y > b. If SW has far points, then the left and the bottom tail lie in SW. So far points occur in no cell, in one cell, or in two opposite cells.

We write NE(x <= r) for the area of the part of E in NE with x <= r, and so on.

## 1. No far points

Every point of E now has an anchored row or an anchored column.

**Claim.** If j < 1/2 and SW has a point of E with x > j and y > 1/2, then |E| <= 3ω.

Proof. The left tail lies in SW. As there are no far points, all its points have y <= i. Let y3 be the supremum of their y; then 1/2 < y3 <= i. By (F), SW contains A = [0,j] x [0,y3]. All points of E in NW have x <= j. So W(j,1) gives

(1) N + NE(x <= 1-j) <= ω.

If NE has no points with x > 1-j, then N + K <= ω and |E| <= 3ω. So let NE have such points, and let F1 = NE(x > 1-j) be their area. By (1), N + K <= ω + F1.

*The points of SE with y > i* have x <= 1-j. For let (x,y) be such a point with x > 1-j. It is not far, so x <= k, and by (F) SE contains [0,1-j] x [0,i]. Then W(j,0) sees area at least j y3 + (1-j) i >= 1/2, a contradiction. The other rows of SE are anchored. So

(2) SE(x <= 1-j) >= (1-j) M.

(a) *k < 1-j.* The points of NE with x > 1-j lie in the right tail, so the right tail is in NE, and the points of SE have x <= k. The window W(1-k,0) contains all of SE and also A, because 1-k > j. So M + j y3 <= ω. The points of NE with x > 1-j lie in anchored rows of length at most 1, so F1 <= jK <= jω. Hence |E| <= S + M + (N+K) <= ω + (ω - j y3) + (ω + jω) <= 3ω.

(b) *k >= 1-j.* All columns of NE and SE with x <= 1-j are anchored. With (2) and (P), SE has area at least (1-h)(1-j)M in x <= 1-j, y <= 1-h, for each h in [0,1].

(b1) *All points of NE with x > 1-j have y <= t.* Let u be the supremum of their y. These points lie in anchored rows, so F1 <= jK <= jω, and also F1 <= ju. By (F), NE contains [0,1-j] x [0,u]. Let h = min(u, 1-y3). The window W(j,h) contains A, so

    j y3 + (1-h)(1-j) M + (1-j) h <= ω,

(3) M <= ω - X,   X = [ j(y3-ω) + (1-j)h(1-ω) ] / [ (1-j)(1-h) ].

If h = u, then X >= u(1-ω) >= ju >= F1. If h = 1-y3, then y3 = 1-h, and

    [ j(1-h-ω) + (1-j)h(1-ω) ] - jω(1-h) = j(1-2ω) + (1-2j)h(1-ω) >= 0,

so X >= jω >= F1. In both cases M + N + K <= ω - X + ω + F1 <= 2ω, and |E| <= 3ω.

(b2) *Some point of NE has x > 1-j and y > t.* It is not far, so x <= k. The top tail lies in NE, so the points of NW have y <= t, and N <= jt. By (F), NE contains [0,1-j] x [0,t]. As in (b1), now with h = min(t, 1-y3), we get (3). If h = t, then X >= t(1-ω) >= jt >= N. If h = 1-y3, then X >= jω as before; and N <= jω, because N + (1-j)t <= ω by (1), so N = (1-j)N + jN <= (1-j)jt + j(ω - (1-j)t) = jω. In both cases M + N <= ω, and |E| <= 3ω. ∎

By symmetry the same holds in each cell, for rows and for columns: if a < 1/2 and the cell has a point of E with x > a and y > 1/2, or if b < 1/2 and it has a point with y > b and x > 1/2, then |E| <= 3ω. **So assume now that there are no such points.** Then the middle window W(1/2,1/2) sees at least a third of E in every cell:

- If the cell has a point of E with x > 1/2 and y > 1/2, then a >= 1/2, since for a < 1/2 the point is excluded; in the same way b >= 1/2. By (F) the middle window sees 1/4 in this cell, and the area of E in the cell is at most ω < 1/2 < 3/4.
- Otherwise the points of E in the cell are of three kinds. Those with x, y <= 1/2 are seen. Those with y > 1/2 have x <= 1/2, hence x <= a (else a < 1/2 and the point is excluded), so their columns are anchored and moving them by 1/2 towards the horizontal axis gives points of E that are seen. Those with x > 1/2 can be moved by 1/2 towards the vertical axis in the same way. So the second and the third kind have at most the area that is seen, each.

So ω >= |E|/3.

## 2. Far points in exactly one cell

Let the cell be SW. The left and bottom tails lie in SW. So in NW all points have x <= j and all columns are anchored; in SE all points have y <= i and all rows are anchored. By (F), SW contains A = [0,j] x [0,i]. NE has no far points. We show

    N + M + K <= 2ω;   with S <= ω this gives |E| <= 3ω.

Write j' = 1-j and i' = 1-i. The windows W(j,1) and W(0,i') contain all of NW and all of SE, respectively. So

(4) N + NE(x <= j') <= ω   and   M + NE(y <= i') <= ω.

Let G be the area of E in NE with x > j', y > i', and H the area with x <= j', y <= i'. Adding, N + M + K <= 2ω + G - H. If NE has no points with x > j' and y > i', we are done. Assume that it has some.

**(α)** *Suppose k < j' and NE has a point with x > k and y > i'.* Its row is anchored and the right tail lies in NE. So the points of SE have x <= k, the columns of SE are anchored, and M <= ki. Let y* > i' be the supremum of y over the points of NE with x > k. By (F), NE contains [0,k] x [0,y*]. The points of NE with y > y* have x <= k < j'. So

    N + NE(y > y*) + k y* <= ω   (window W(j,1)),
    NE(y <= y*) + ((1-y*)/i) M <= ω   (window W(0,y*), where 1-y* < i).

The sum is N + K + M + k y* - M (i-1+y*)/i <= 2ω. As M <= ki, this gives N + K + M <= 2ω - k(1-i) <= 2ω.

**(β)** *Suppose t < i' and NE has a point with y > t and x > j'.* This is (α) after reflection in the diagonal through SW and NE.

**(γ)** *Otherwise.* Let (x,y) be a point of E in NE with x > j', y > i'. If x > k, then k >= j' as (α) is excluded, and if y > t, then t >= i'. So in all cases k >= j', t >= i', and by (F) NE contains [0,j'] x [0,i']. So H = i'j', while G <= ij.

If i + j <= 1, then ij <= i'j' and G <= H, and we are done. Let i + j > 1. The window W(j,i') contains A and [0,j'] x [0,i'], so

    ω >= ij + i'j' = 1/2 + (1/2)(2i-1)(2j-1).

As ω < 1/2, one of i, j is smaller than 1/2 and the other is larger. By reflection let **i < 1/2 < j**. The window W(j,i') also sees at least i'N in NW, as the columns there are anchored. So

(5) i'N <= ω - ij - i'j' < (1/2)(1-2i)(2j-1).

Let x° > j' be the supremum of x over the points of E in NE with y > i'.

(γ1) *x° > k.* Then NE has a point with x > k and y > i'; the right tail lies in NE, M <= ki, and by (F) NE contains [0,k] x [0,i']. So ki' <= K <= ω and M <= iω/i'. With (5), N + M <= [ ω(1+i) - ij - i'j' ] / i'. This is at most ω if 2iω <= ij + i'j'. That holds, because 2iω < i and ij + i'j' - i = (1-2i)(1-j) >= 0. So N + M + K <= 2ω.

(γ2) *x° <= k.* By (F), and as t >= i', NE contains [0,x°] x [0,i']. The points of NE with x > x° have y <= i'. The window W(1-x°,1) sees NE(x <= x°), and all of NW except the part L with x > 1-x°. The window W(0,i') sees SE and NE(y <= i') >= x° i' + NE(x > x°). Adding,

    N - L + M + K + x° i' <= 2ω.

It remains to show L <= x° i'. In NW the rows with y <= t are anchored and have length at most j, so at most the fraction (x°-j')/j of their area belongs to L. The rows with y > t >= i' have together height at most i, and in L width at most j-(1-x°) = x°-j'. So L <= (x°-j')(N/j + i). By (5), N/j <= (1-2i)(2j-1)/(2i'j) <= 1-2i, as 2i' >= 1 and 2j-1 <= j. So L <= (x°-j')(1-i) <= x° i'. ∎

## 3. Far points in two opposite cells

Let the cells be SW and NE. The left and bottom tails lie in SW, the right and top tails in NE. By (F), SW contains A1 = [0,j] x [0,i] and NE contains A2 = [0,k] x [0,t]. In NW all points have x <= j, y <= t, in SE all have x <= k, y <= i; all rows and columns there are anchored, N <= jt and M <= ki. As S, K <= ω, it is enough to show N + M <= ω.

*Let i + t <= 1.* The window W(1,t) contains NW ∩ E and A1, and W(0,t) contains SE ∩ E and A2. So N + ij <= ω and M + kt <= ω, and

    N M <= (jt)(ki) = (ij)(kt) <= (ω-N)(ω-M),

that is ω(N+M) <= ω². *If j + k <= 1,* use W(j,1) and W(j,0) in the same way.

*Let i + t > 1 and j + k > 1.* For 1-k <= l <= j and 1-i <= h <= t the window W(l,h) sees the area l(1-h) in A1 and (1-l)h in A2, together 1/2 - (1/2)(1-2l)(1-2h). As this is smaller than 1/2, (1-2l)(1-2h) > 0 for all these l and h. So either all l and h allowed are smaller than 1/2, or all are larger. After a half turn of the picture we may assume the first: j < 1/2 and t < 1/2. Put q = 1-i < t. The window W(j,q) contains A1, sees the area (1-j)q in A2, and at least (1-j)M in SE. So

    M <= (ω - ij)/(1-j) - q = ω - [ j(i-ω)/(1-j) + q ].

As i-ω > 1/2-q, the bracket is larger than j(1/2-q)/(1-j) + q = [ j/2 + (1-2j)q ]/(1-j) >= j/2 >= jt >= N. So N + M <= ω. ∎

## 4. The examples

Use the coordinates of the claim page, the big square [0,2] x [0,2] and the window [s,s+1] x [t,t+1]. We may take 0 <= s, t <= 1, because a window that sticks out of the big square can be pushed back and then sees at least as much.

*Three squares.* The window sees

- (1/2-s)(1/2-t) + t/2 = 1/4 - s(1/2-t) if s, t <= 1/2;
- 1/4 if s <= 1/2 <= t;
- (1-s)t <= 1/4 if t <= 1/2 <= s;
- (1-s)/2 + (s-1/2)(t-1/2) <= 1/4 if s, t >= 1/2.

So it never sees more than 1/4, and the total area is 3/4. The two segments make the set connected. The column x = 1/2 and the row y = 3/2 meet the set in three pieces, square, segment, square, each touching the next, so in one interval. Every other line meets one square only, or one segment only, or a square and an end of a segment on its side.

*Pinwheel.* Put s = s'/2, t = t'/2 with s', t' in [0,2]. In units of 1/4 the window sees 1 - s't' if s', t' <= 1; 1 - s'(2-t') if s' <= 1 <= t'; 1 - t'(2-s') if t' <= 1 <= s'; and 1 - (2-s')(2-t') if s', t' >= 1. So it never sees more than 1/4, and the total area is 1.

The smaller squares with side 1/2 - δ have disjoint projections to both axes, so every line meets at most one of them. The four formulas stay true in units of (1/2-δ)², if we now put s' = min(1, s/(1/2-δ)) for s <= 1/2 and s' = 1 + min(1, (s-1/2)/(1/2-δ)) for s >= 1/2, and t' in the same way; for the window loses of one square exactly what it gains of the square that begins at distance 1 from it. So a window sees at most the area of one square, a quarter of the total. This is the example without connectedness.

For the example with connectedness only, join the original squares by the segments from (1/2,1) to (1/2,3/2), from (1,3/2) to (3/2,3/2) and from (3/2,1) to (3/2,1/2). The set is connected and exactly a quarter is seen. The rows with 1 < y < 3/2 meet it in two pieces, the first segment and the third square.
