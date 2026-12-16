---
rg: 2
id: path-reflections-with-gap-given-dihedral-proof
kind: route
title: Three reflections on twelve blocks, arranged along an explicit three-coloured graph, tensored with the Pauli matrices
target: path-reflections-with-gap-and-given-dihedral-part
requires: [quantum-expander-pairs-in-every-dimension]
---
C, c are absolute constants. s_z = diag(1,-1), s_x = [[0,1],[1,0]].

**1. Reduction to three reflections.** Let Q, R_1, R_2 be reflections in M_{12m}. On C^2 (x) C^{12m} put

S_3 = s_x (x) 1, S_4 = 1 (x) Q, S_5 = ... = S_n = s_z (x) 1, S_1 = diag(R_1,R_2).

Then S_3, S_4 commute, S_4, S_5 commute, S_5,...,S_n commute with each other, and S_n, S_1 commute. (Recall n >= 5.)

**2. The three reflections.** C^{12m} = C^12 (x) C^m has positions 0,...,11. Each of Q, R_1, R_2 is a block matrix, which on the positions is given as follows. An *edge* (i,j) means that the two positions are exchanged, with block entries 1 (or w and w^* for the two edges with a label w). A *loop* +i or -i means that the reflection acts on the position i as 1 or -1.

- Q: edges (0,4), (1,5), (3,9), (6,7), (10,11); loops -2, -8.
- R_1: edges (2,4), (5,11), (6,8), (7,9); loops +3, -10; on the positions 0 and 1 it acts as D_1.
- R_2: edges (4,11), (5,8), (6,10) with label w_1 (block entry w_1 at (6,10) and w_1^* at (10,6)), (7,9) with label w_2; on the positions 0 and 1 it acts as D_3 D_1 D_3; on the positions 2, 3 together it acts as [[cos q, sin q],[sin q, -cos q]] (x) 1.

Here w_1, w_2 in U(m) are as in `quantum-expander-pairs-in-every-dimension`; they are chosen once for each m, the same for all q. (Label w_2 at (7,9) means block entry w_2 at (7,9) and w_2^* at (9,7).) Every position occurs exactly once in each of the three lists, and Q, R_1, R_2 are reflections. The normalised trace of Q is -2/12 = -1/6.

**3. The isometries.** Let v_1 (v_2) send w in C^m to 2^(-1/2) (w, D_3 w), in C^2 (x) (position 0) (respectively position 1). Then S_3 v_i w = 2^(-1/2) (D_3 w, w) = v_i D_3 w, and S_1 v_i w = 2^(-1/2) (D_1 w, D_3 D_1 D_3 D_3 w) = 2^(-1/2) (D_1 w, D_3 D_1 w) = v_i D_1 w. Put S_2 = 1 - 2 v_2 v_2^*. The range of v_2 is invariant under S_1 and S_3, so S_2 commutes with them. This gives 1 and 2.

**4. Entries of approximate intertwiners.** Let q, q' in [0,1], x = (x_ij) in M_12(M_m), and suppose that ||Q x - x Q||_2, ||R_1 x - x R_1||_2, ||R_2(q) x - x R_2(q')||_2 <= r. *Claim: ||x_ij||_2 <= C r for i not j, and ||x_ii - x_jj||_2 <= C r for all i, j.*

Let X be one of the three reflections, and exclude the positions 2 and 3 if X = R_2. Each other position i is sent by X to a position X(i) (equal to i for loops and for the positions with D_1 or D_3D_1D_3), with a unitary block entry. The (i, X(j)) entry of the relation for X gives

(4.1) || x_{X(i),X(j)} - a x_{ij} b ||_2 <= C r, with unitaries a, b depending on X, i, j.

If i and j are loops of X with opposite signs, then the (i,j) entry of the relation gives 2 ||x_ij||_2 <= C r. The number of pairs is finite. So for the first part it is enough that every unordered pair {i,j}, i not j, is connected with a pair of loops of opposite sign for the same reflection, by moves {i,j} -> {X(i),X(j)} in which the positions 2 and 3 are not used for X = R_2, and where the positions 0 and 1 are not counted as loops with a sign for R_1, R_2. This is a finite check. The script in the artifacts of the claim performs it: all 66 pairs are reached, in at most 11 moves from a pair of loops with opposite signs.

For the second part, apply (4.1) with i = j to the edges with entry 1. There a = b = 1, so ||x_ii - x_jj||_2 <= C r for every such edge. The edges with entry 1 are (0,4), (1,5), (3,9), (6,7), (10,11), (2,4), (5,11), (6,8), (7,9), (4,11), (5,8). They connect all positions: 0-4-2, 4-11-10, 11-5-1, 5-8-6-7-9-3.

**5. Proof of 3.** Let r be the maximum on the left side for y = (y_ab), a, b in {1,2}, y_ab in M_{12m}. The relations with s_z (x) 1 and s_x (x) 1 give ||y_12||_2, ||y_21||_2, ||y_11 - y_22||_2 <= C r. So y is within C r of 1 (x) x with x = y_11, and x commutes with Q, R_1, R_2 up to C r. By step 4, x is within C r of 1 (x) x_0 with x_0 = x_66. The edges (6,10) and (7,9) of R_2 with labels give ||[w_1,x_0]||_2, ||[w_2,x_0]||_2 <= C r. So x_0 is within C r of a scalar by the property of w_1, w_2, and so is y. Hence ||y - tr y||_2 <= C r.

**6. Proof of 5.** Here y is within C r of 1 (x) x with ||Qx - xQ||_2, ||R_1 x - x R_1||_2, ||R_2(q) x - x R_2(q')||_2 <= C r, by the same argument, and x is within C r of 1 (x) x_0 by step 4. The block of the last relation on the positions 2, 3 gives |cos q - cos q'| ||x_0||_2 + |sin q - sin q'| ||x_0||_2 <= C r. On [0,1] one has |sin q - sin q'| >= cos(1) |q-q'|. So |q-q'| ||x_0||_2 <= C r, and |q-q'| ||y||_2 <= C r.

**7. Proof of 4.** Let ||y||_2 = 1 and let r be the maximum on the left. We show r >= c, and may assume r <= 1. The relation with s_z (x) 1 gives ||y_11||_2, ||y_22||_2 <= C r, and then the one with s_x (x) 1 gives ||y_12 + y_21||_2 <= C r. So y is within C r of [[0,x],[-x,0]] with x = y_12, and | ||x||_2 - 1 | <= C r. The relations with 1 (x) Q and diag(R_1,R_2) give

||Q x + x Q||_2, ||R_1 x + x R_2||_2, ||R_2 x + x R_1||_2 <= C r.

Now |xQ| = Q |x| Q and |Qx| = |x|. By the Powers-Stormer inequality ||Q|x|Q - |x| ||_2^2 <= || (xQ)^*(xQ) - (Qx)^*(Qx) ||_1 <= C r. In the same way ||R_2|x|R_2 - |x| ||_2^2 <= C r and ||R_1|x|R_1 - |x| ||_2^2 <= C r. So 1 (x) |x| commutes up to C r^(1/2) with S_1, S_3,...,S_n. By 3, |x| is within C r^(1/2) of a scalar l >= 0, and |l - 1| <= C r^(1/2). Let x = U|x| be the polar decomposition, where U can be taken to be unitary (finite dimension). Then ||x - U||_2 <= C r^(1/2), so ||Q + U Q U^*||_2 = ||QU + UQ||_2 <= C r^(1/2). Taking traces, 2 |tr Q| <= C r^(1/2). As tr Q = -1/6, r >= c. QED
