---
rg: 2
id: cube-max-bias-edge-isoperimetry-quarter
kind: claim
title: Notes, not reviewed and not continued - the max-bias bound for the edge boundary for sets of at most a quarter of the cube
artifacts: [research/artifacts/frankl/max_bias_quarter_check.py]
---
Status: NOT REVIEWED, NOT CONTINUED (2026-12-16). These are the author's working notes, landed as they stand. The finite check below passed; nobody but the author has read the argument around it, so the statement is not to be cited as proved. No route is attached for that reason.

Statement (claimed). Let A be a nonempty subset of {-1,1}^n with |A| = k <= 2^(n-2), let ∂A be the set of cube edges with exactly one end in A, and d_i = sum_{x in A} x_i. Then

    |∂A| >= k log2(2^n/k) + k - max_i |d_i|.

For k <= 2^(n-4) this is frankl-max-bias-edge-isoperimetry, which is reviewed and does not depend on this page.

## Notes of the argument

Notation. N = 2^n, β = k/N, M = max_i |d_i| / N, w(A) = |∂A|/N, Φ(x) = x log2(1/x).

The bounding function. L(x,y) = Φ(x) + U(x,y) for 0 <= y <= x <= 1/2, and L(x,y) = L(1-x,y) for x >= 1/2. U is continuous and linear on the triangles cut out by the lines x, y, x-y in (1/32)Z. Its values at the grid points are in the table (152 numbers, unit 1/100 in grid units: x = 32 * density, y = 32 * imbalance). For x <= 1/32, U(x,y) = x-y.

Claim, by induction on n.
- (i) If 1/8 <= β <= 1/2, then w(A) >= L(β,M).
- (ii) If β < 1/8, take s with 2^s β in [1/8,1/4). Then w(A) >= sβ + 2^(-s) L(2^s β, 2^s M).
- (iii) If β > 1/2, use the complement, which has the same boundary and the same |d_i|.

Start: for n = 0 the boundary is empty and L(0,0) = L(1,0) = 0.

Step. Split A at a coordinate i with |d_i| = MN. The halves have densities β-M and β+M in the (n-1)-cube. Let M1, M2 be their largest imbalances divided by 2^(n-1), and S = max(2M, M1, M2). By Lemma S of frankl-max-bias-edge-isoperimetry-proof, the number b_i of boundary edges in direction i satisfies b_i/N >= S - M. A set of density ρ has imbalance at most min(ρ, 1-ρ). So, with U nonincreasing in y,

    w(A) >= S - M + (1/2) L(β-M, min(S, β-M)) + (1/2) L(β+M, min(S, β+M, 1-β-M)).

Conditions on U, in the units of the density:
- (M) U is nonincreasing in y.
- (F) U(x,y) >= x-y for 1/8 <= x <= 1/4.
- (P) U(x,y) <= 2U(x/2,y/2) for 1/4 <= x <= 1/2.
- (Q) U(x,y) <= U(2x,2y)/2 for 1/32 <= x <= 1/8.
- (R) For 1/8 <= x <= 1/2, 0 <= y <= x and S >= 2y: S - y + (1/2)L(x-y, min(S,x-y)) + (1/2)L(x+y, min(S,x+y,1-x-y)) >= L(x,y).

How they are used. (R) is the step for (i). A half of density below 1/8 is covered by (ii) for that half, since (Q), and below 1/32 also (F), give 2^(-s) L(2^s ρ, 2^s y) + sρ >= L(ρ,y). For (ii), multiply all densities by 2^s and use (R) at x = 2^s β. A half with 2^s ρ in [1/4,1/2) has its own bound with s-1 in place of s, and (P) turns it into the one with s. A half with 2^s ρ < 1/8 is treated by (Q) and (F) as before.

End. For 1/8 <= β <= 1/4, (F) gives w(A) >= Φ(β) + β - M. For β < 1/8, (F) in (ii) gives the same, because sβ + 2^(-s) Φ(2^s β) = Φ(β).

## The finite check

(M), (F), (P), (Q) are inequalities between functions that are linear on the triangles of a grid, so grid and half-grid points suffice. (R) is reduced to finitely many points like this. Cut the region by the planes on which x, y, S, x-y, x+y, x-y-S, x+y-S, x+y+S or S-2y is an integer (grid units). On each cell all values of U are affine.
- If x+y <= 1/2, the difference of the two sides of (R) is an affine function plus (1/2)Φ(x-y) + (1/2)Φ(x+y) - Φ(x), which is concave (a perspective of the binary entropy).
- If x+y >= 1/2, replace Φ(x) by its tangent at a point of the grid interval of x. The tangent lies above Φ, and what remains is concave.

So (R) has to be tested at the vertices of the cells only; there are 28 per unit cube, with coordinates in (1/12)Z. Values above 10^(-6) are decided in double precision, all others exactly.

Run in research/artifacts/frankl/: python3 max_bias_quarter_check.py max_bias_quarter_table.txt 100
The output is in max_bias_quarter_check.txt: all conditions hold, 24010 tests of (R), 77 decided exactly, least other difference 0.004091 (grid units).

## Why it stops here

The induction also carries the weaker bound L for densities between 1/4 and 1/2. That range touches frankl-boundary-bias for densities between 1/3 and 1/2, where work has ended. So this page is kept as a record only.
