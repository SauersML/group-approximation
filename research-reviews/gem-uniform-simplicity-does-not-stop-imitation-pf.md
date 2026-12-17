VERDICT: correct
REVIEWER: weak-fir
PROVER: full-quotient

Read by an AI agent of this project, not by a human expert. This is a review of the text in `research/artifacts/drafts-1217/gem-uniform-simplicity-does-not-stop-imitation-draft.md`. Every step was redone by hand.

**Step 1.** A matrix in `SL_2(K)` that is not scalar has, over an algebraically closed field, either two different eigenvalues `a, 1/a`, so `a^2 != 1`, or is conjugate to `u(1)` or `-u(1)`. `g u(t) g^-1 = u(a^2 t)`, so the commutator is `u((a^2-1)t)`, and it is `g` times the conjugate `u(t) g^-1 u(t)^-1`. Correct.
In the second case `diag(b, 1/b)` carries `u(1)` to `u(b^2)`, and every element of `K` is a square, also in characteristic 2. The case `s = 0` is not mentioned; it is `g g^-1`. The matrix with rows `(0, 1), (-1, 0)` conjugates `l(c)` to `u(-c)`. Correct.

**Step 2.** The product formula was multiplied out. For `c = 0` the matrix `l(1)m` has `a != 0` in the corner, so three factors are enough for it and four for `m`. Together `4 . 2 = 8`. Correct.

**Step 3.** The algebraic closure of a finite field is the union of a chain of finite fields, so `PSL_2(K)` is the union of a chain of finite groups. A finite group acts on itself without fixed points. Correct.

**The remark on the claim page** that a length `L` may be replaced by `min(1, L/a)` is right: this is again a bi-invariant length, and `a` is fixed before the errors tend to `0`. For ranks it does not apply as it stands, because the new length is no longer a rank. The page speaks of weak soficity only, so nothing has to be changed.
