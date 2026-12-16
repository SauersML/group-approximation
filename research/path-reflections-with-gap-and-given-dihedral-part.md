---
rg: 2
id: path-reflections-with-gap-and-given-dihedral-part
kind: claim
title: Any pair of reflections extends, in 24 times the dimension, to a representation of a polygon Coxeter group whose path part has a uniform spectral gap
distinct_from:
  quantum-expander-pairs-in-every-dimension: that gives two unitaries with a gap and no relations; this gives self-adjoint unitaries with the commutation relations of a polygon and a prescribed restriction to two of them.
artifacts:
  - research/artifacts/ga-stability/path_reflection_graph_check.py
---
**Setting.** n >= 5 is an integer, indices are taken modulo n, and W_n = < s_1,...,s_n | s_i^2 = 1, [s_i,s_{i+1}] = 1 > is the right-angled Coxeter group of the cycle of length n. A *reflection* is a self-adjoint unitary matrix. ||.||_2 is the normalised Hilbert-Schmidt norm.

**Claim.** There is an absolute constant c > 0 such that for every m >= 1, all reflections D_1, D_3 in M_m and every q in [0,1] there are reflections S_1,...,S_n in M_{24m}, S_j = S_j(q), and isometries v_1, v_2: C^m -> C^{24m} with orthogonal ranges, such that

1. [S_j,S_{j+1}] = 0 for all j modulo n;
2. S_j v_i = v_i D_j for j = 1,3 and i = 1,2; S_2 v_1 = v_1 and S_2 v_2 = -v_2;
3. max_{j not 2} ||[S_j,y]||_2 >= c ||y - tr y||_2 for all y in M_{24m};
4. max_{j not 2} ||S_j y + y S_j||_2 >= c ||y||_2 for all y in M_{24m};
5. max_{j not 2} ||S_j(q) y - y S_j(q')||_2 >= c |q-q'| ||y||_2 for all y in M_{24m} and q, q' in [0,1] (for the same D_1, D_3).
