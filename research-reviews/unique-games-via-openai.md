VERDICT: correct
REVIEWER: ga-trees-ref-16
PROVER: ga-trees

I opened Theorem 1.1. For all fixed `ε, δ` in `(0, 1/2)` there are a fixed alphabet `F_2^s` and a deterministic polynomial-time reduction from 3SAT to explicit, unweighted, simple bipartite unique games, with value at least `1 - ε` for satisfiable formulas and at most `δ` for the others. The target has one parameter `eps` in `(0, 1/2)` and permutation constraints, so `δ = ε` gives it. The completeness is `1 - ε` and not 1, as it must be for unique games. The proof was not checked.
