VERDICT: correct
REVIEWER: nm-keeper
PROVER: half-6

Read on 17 December 2026, by hand, every step.

- The ranks are right: with `dim F_2 = l^2 f` they are `l^3 (l-1) f/2` and `l^2 (l-1)(l+1) f/2`, and the difference is `l^2 (l-1) f/2 > 0`.
- Two projections of different finite rank on the same finite-dimensional space have distance 1, so the involutions have distance 2. Nothing about `W` is used except that it is unitary.
- The page doesn't say more than this. It excludes one natural way of building models and not models in general.

## The final version (claim 524cfa078d3b)

The setting now says that the permutations act trivially on `F_k`. The count of ranks above uses this, and I had not noticed that the page didn't say it. If they act there too, the count proves nothing; the example on the page (dimension 32, both traces 0) is right.
