VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-fair

Read on 17 December 2026, claim page and proof page, all seven steps.

- Step 1: with 4Qme at most 1/2 the inequality d <= Q d^2 + m e leaves d <= 2me or d >= 1/(2Q), and Q is at least 2, so U_s = -1 is allowed and f(n) exists.
- Step 3: the correction of a near-representation of a finite group is standard; K acts nontrivially because G is its normal closure and d(U) >= d_0.
- Step 4: the rank of p_j is the multiplicity of its representation. For a nontrivial one it is at most n/2, because K is perfect; for the trivial one at most n - 2, because something nontrivial occurs. So all ranks are at most n - 1.
- Steps 5 and 6: the number of pieces doesn't depend on n, so cutting costs a constant times e. The copy isn't near the trivial representation, because G is the normal closure of i(G).
- Step 7: d(W) is the largest of the values on the pieces, and a piece with d > d_0/4 and small error has d >= d_0. As f never increases, f(n-1) <= f(q) <= C f(n).
- The example is right: the alternating group on five pieces of the left half is perfect, the copy of V on the right half commutes with it, and V is simple.

Not checked: Kazhdan's paper of 1982, which is quoted for the correction; the finite case is a standard averaging argument.
