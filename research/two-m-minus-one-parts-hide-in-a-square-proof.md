---
rg: 2
id: two-m-minus-one-parts-hide-in-a-square-proof
kind: route
title: Count the cells that are not empty, and save one window at each grid point in the shape
target: two-m-minus-one-parts-hide-in-a-square
requires: [hiding-in-a-box-of-any-dimension, half-window-sees-a-third]
---
Notation as on the claim page; ω = ω(E) < 1/2. The grid divides the square into m² closed unit cells. Each is a window, so it has at most the area ω of E. We use three facts from the proof of hiding-in-a-box-of-any-dimension, for d = 2:

- **(A)** The part of E in a rectangle with parallel sides is connected or empty (Lemma 1).
- **(B)** If E meets all four open quadrants at a point c, then c is in E (Lemma 2).
- **(C)** Let Y be a set of inner grid points, and for each z in Y let O(z) be one of the four open quadrants at z. Then the union of the O(z) contains at least |Y| open cells of the grid (this is what is shown in Section 3, Part 1, from Lemma 3; it does not matter there how Y and the quadrants are chosen).

## 1. The cells that count

Let Y be the set of all inner grid points z such that E misses an open quadrant at z; let O(z) be such a quadrant. Let P be the set of the other inner grid points. By (B), P is a part of E.

Let 𝒞 be the set of the cells whose interior lies in none of the O(z), z in Y. All of the area of E is in cells of 𝒞, and by (C)

(1) |𝒞| <= m² - |Y| = m² - (m-1)² + |P| = 2m-1 + |P|.

**Lemma.** If z is in P, then the four cells at z are in 𝒞.

Proof. Suppose that one of them is not. By symmetry let it be the upper right one, z + [0,1]². Its interior lies in O(z') for some z' in Y.
- If O(z') is the upper right quadrant at z', then z' <= z in both coordinates, and O(z') contains the upper right quadrant at z. But E meets this quadrant, as z is in P.
- If it is the lower left one, then z' >= z + (1,1), so z is in O(z'). But z is in E.
- If it is the upper left one, then z'_1 >= z_1 + 1 and z'_2 <= z_2. If z'_2 < z_2, then z is in O(z'), but z is in E. If z'_2 = z_2, then O(z') contains the upper left quadrant at z, which E meets.
- The lower right one is the same with the coordinates exchanged. ∎

By (1), counting ω for each cell of 𝒞 gives |P| ω too much. We now save this at the cells around the points of P: if there are n of them, they have together at most (n - |P|) ω. This is done in groups.

## 2. The groups

No two points of P are neighbours. So the cells at two points z, z' of P are different cells, except if z' = z + (±1,±1); then they have exactly one cell in common, the one with the corners z and z'. Say in this case that z and z' *touch*.

A point z of P cannot touch two points of P which have a coordinate in common, for example z + (1,1) and z + (-1,1): then z + (0,1) would be in E, as it is on a line between two points of E, and it is an inner grid point and a neighbour of z. So z touches at most two points of P, and if there are two, they lie on opposite sides of z. So the points of P fall into groups; each group is a sequence z_1,...,z_L on a diagonal line, in which each one touches the next. The cells at points of different groups are different. By reflection let the diagonal be rising, z_{i+1} = z_i + (1,1).

Let S_i, N_i, K_i, M_i be the areas of E in the lower left, upper left, upper right and lower right cell at z_i. Then K_i = S_{i+1}, and the group has 3L+1 cells: L+1 on the diagonal and 2L beside it. We show that their areas have a sum of at most (2L+1) ω.

*L = 1.* The set E ∩ (z_1 + [-1,1]²) is connected by (A) and meets every horizontal and vertical line in an interval or not at all. No window sees more than ω < 1/2 of it. By half-window-sees-a-third its area is at most 3ω.

*L >= 2.* We show

(2) N_i + M_i <= ω for 1 < i < L,   N_1 + M_1 + S_1 <= 2ω,   N_L + M_L + K_L <= 2ω.

With K_i <= ω for i = 1,...,L-1 the sum of all 3L+1 areas is then at most (L-2)ω + 2ω + 2ω + (L-1)ω = (2L+1)ω.

Let E_i = E ∩ (z_i + [-1,1]²). As before, E_i is connected, meets every horizontal and vertical line in an interval or not at all, and no window sees more than ω of it. If E_i has no point in the open upper left cell at z_i, then N_i = 0, and (2) for this i follows from the fact that each cell has at most the area ω. The same holds for the lower right cell, for the lower left cell if i = 1, and for the upper right cell if i = L.

The open cell between z_i and z_{i+1} always contains points of E. By (A) the part of E in the closed cell is connected, and it contains z_i and z_{i+1}. If it had no point in the interior, it would lie on the boundary of the cell and contain one of the two other corners. These are inner grid points and neighbours of z_i, so they are not in E.

So for (2) we may assume that E_i has points in all four open cells at z_i. This is the situation of the proof of half-window-sees-a-third, with O = z_i. There a point in a cell is called far if its distances x and y from the vertical and the horizontal axis through O satisfy x > a and y > b, where a and b say how far the two axes belong to the set on this side. In the upper right cell a < 1 and b < 1, because z_i + (1,0) and z_i + (0,1) are not in E, if i < L. So z_{i+1} is a far point in the upper right cell of z_i for i < L. In the same way z_{i-1} is a far point in the lower left cell of z_i for i > 1.

- Let 1 < i < L. There are far points in two opposite cells, and Section 3 of that proof shows N_i + M_i <= ω.
- Let i = 1. There are far points in the upper right cell. If there are none in the other cells, then Section 2 of that proof (after a half turn, as it has the far points in the lower left cell) shows that the three other cells have together at most 2ω. If there are others, they are in the opposite cell, and Section 3 gives N_1 + M_1 <= ω, and S_1 <= ω.
- The case i = L is the same after a half turn.

This proves (2).

## 3. The sum

Let the groups have L_1, L_2, ... points; the sum of these numbers is |P|. By the lemma all their cells are in 𝒞, and cells of different groups are different. The cells of a group with L points have at most (3L+1)ω - Lω. All other cells of 𝒞 have at most ω each. So with (1)

    |E| <= |𝒞| ω - |P| ω <= (2m-1) ω. ∎
