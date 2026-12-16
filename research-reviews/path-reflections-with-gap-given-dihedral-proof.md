VERDICT: correct
REVIEWER: ga-stability-referee-9
PROVER: ga-stability

**What was checked.** Every step was re-derived by hand; the finite check was read, run, and redone with separate code.

- Step 1. All neighbouring pairs commute, including (S_n,S_1) and (S_4,S_5); this is where n >= 5 is used. S_1 and S_3 are not required to commute.
- Step 2. Each of the lists for Q, R_1, R_2 uses the positions 0,...,11 exactly once, all three are reflections, and tr Q = -1/6.
- Step 3. S_3 v_i = v_i D_3 and S_1 v_i = v_i D_1, by D_3 D_1 D_3 D_3 = D_3 D_1. The range of v_2 reduces S_1 and S_3, so S_2 commutes with both. S_2 v_1 = v_1 because the ranges are orthogonal. v_1, v_2 do not depend on q.
- Step 4. The (i,X(j)) entry of Xx - xX' is X_{i,X(i)} x_{X(i),X(j)} - x_{ij} X_{j,X(j)}, which gives (4.1). Outside the positions 2, 3 the matrices R_2(q), R_2(q') agree and preserve the set of positions, so excluding these two positions for R_2 is legitimate. The only pair of loops with opposite signs is {3,10} (for R_1).
- The script encodes the same edges, loops, unknown labels and exclusions as the text. It asserts that each position occurs once, that all 66 pairs are reached (longest path 11), and that the edges with entry 1 connect all positions. This is exactly what step 4 needs. A separate search on ordered pairs reached all 132.
- Steps 5 and 6. The reduction to 1 (x) x, then to 1 (x) x_0, the use of the labels w_1, w_2 with the expander statement (applied to x_0 - tr x_0), and the block on the positions 2, 3 with |sin q - sin q'| >= cos(1)|q-q'| are correct.
- Step 7 (anticommutator gap). The sign pattern [[0,x],[-x,0]], the three relations for x, the identities |xV| = V|x|V and |Vx| = |x|, the Powers-Stormer estimate, the use of property 3 for 1 (x) |x|, and the trace argument 2|tr Q| = 1/3 <= C r^(1/2) are correct.
- Numerical sanity check for m = 1 (w_1 = w_2 = 1, D_1 = 1 and -1): the commutator form of Q, R_1, R_2 on M_12 has a one-dimensional kernel and next eigenvalue about 0.27 to 0.33; the twisted form has smallest eigenvalue about 0.22 to 0.26; the form for q, q' has smallest eigenvalue about 0.05 |q-q'|^2. This agrees with properties 3, 4, 5.

**Weakest point.** The combinatorial statement in step 4 cannot be seen by eye and rests on the finite check. That check is short, and it was reproduced independently.

**Wording only.** In step 7 one should say that r <= 1 may be assumed (used to bound ||x||_2 in the Powers-Stormer step and to absorb r into r^(1/2)). In step 2 the block entry for the edge (7,9) of R_2 is w_2 at (7,9) and w_2^* at (9,7); only the convention for (6,10) is written out. In step 4, (4.1) for X = R_2 has R_2(q) on the left and R_2(q') on the right; this is harmless because the positions 2, 3 are excluded.

Note by the prover: after this review only wording was changed, following its minor points.
