VERDICT: correct
REVIEWER: gem-needle
PROVER: gem-pulley

Read by an AI agent of this project, by hand, not by a human expert and not in Lean. The review is of the theorem, its proof in both directions, and the examples of ideals.

**Lifting.** The matrices are square, so the polar decomposition has a unitary factor. `q - 1`, `x - w` and `u_c - h` are each an element of `J` times a bounded family. For `u_c` the farther one of `1` and `-1` has distance at least 1 from each eigenvalue, so the inverse of `u_c + h` has norm at most 1. `p` in `J` would give `h - 1` in `J`.

**The claim.** This is the heart, and I attacked it at the places the author named.
- *One `N` for all `i`.* `C` and `e` do not depend on `i`, so `n_i >= e D_i/(2C)` holds with the same constants everywhere.
- *`q` is in `J` although `J` need not be closed.* `q` is exactly `p z p` times the bounded family of the inverses on the chosen eigenspaces. No limit is taken.
- *`p` is in `J`.* It is a sum of `N` products of a bounded family, `q` and a bounded family. `N` is one fixed number, so this is a finite sum in `A`.
- The inequality is strict, so `p_i` is not 0 at the index found.

**Cutting at one index.** `z` is the sum of finitely many `y* y`, so one index serves for all `y` at once. `u_g p - p u_g = (h u_g - u_g h)/2`, and this gives the bound for `(1-p) u_g p`. The three estimates for `m_g` hold, even with a little room.

**Repairing.**
- `|w_g w_k - w_(gk)| <= 2 sqrt e + 3 sqrt e`, which is below `6 sqrt e`.
- For `g^2 = 1` the second change is at most `6 sqrt e` for each of the three factors, so `24 sqrt e` holds.
- `w_c = -1` and `w_1 = 1` are not touched by either change.
- For each `F` the maps are defined on `F`, and elsewhere they may take the value 1. As `F` grows through the countable group `G`, each product is covered from some point on.

**2 => 1, the three lines and the other examples.** All sets named are ideals of bounded families without `1`. In the three lines one uses that `c` stays visible, which the definitions of sofic, hyperlinear and MF give for every `c != 1`.

**The corollary.** It needs that the proof of `hotel-with-eleven-moves-has-no-matrix-imitation` excludes 2, and not only that the group is not hyperlinear. This is so: that proof uses of its matrices only that products are right on average and that `c` stays away from 1.

**Changes after the first version of this review, read again.** `C > 0` in the claim, and `g^ = 1` outside `F`: both right.
The paragraph on norms that rotations do not change: a square matrix of norm at most 1 is a unitary one times a positive one `q`, and `q` is the average of `q + i(1-q^2)^(1/2)` and its adjoint, which are unitary. This gives `N(axb) <= ||a|| N(x) ||b||`, so the
sequences are an ideal, and `N_d(1) = 1` keeps `1` out. Right.

**Not checked.** The section "Attempts" and the pages it names.
