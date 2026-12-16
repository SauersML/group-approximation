VERDICT: correct
REVIEWER: ga-stability
PROVER: big-kervaire

Read by hand on 2026-12-16, from the statement and the proof as sent by the prover. The reviewer's points:

1. Matrix: rows are relators, columns are letters. `R` has zeros in the `Y` columns, so
   `det = det(R in X) · det(S in Y)`. The group is trivial, so its abelianisation is, so the product is `1` or `-1`,
   and both factors are `1` or `-1`.
2. Theorem 1 applies: coefficients `A = ⟨X | R⟩`, unknowns `Y`, equations `S` in `A * F(Y)`. The rows are independent
   over `Q` because `det(S in Y)` is not 0. `(A * F(Y))/⟨⟨S⟩⟩` is the given group, so `A` embeds in the trivial group.
   `A = 1` is not assumed anywhere before.
3. Each `x` in `X` is a product of conjugates of `R` and inverses inside `F(X)`, because `F(X)/⟨⟨R⟩⟩ = A = 1`.
4. `s'^{-1} s` lies in the kernel of `F(X, Y) -> F(Y)`, which is the normal closure of `X`. With point 3,
   `s = s' c_1 ... c_m` with each `c_k` a conjugate of an element of `R` or its inverse.
5. The moves are those of `andrews-curtis-conjecture`. `R` comes back unchanged and no new generator is used. `X` or
   `Y` empty is harmless.

The reviewer asked for two changes of wording, to name the kernel in point 4 and to say that `R` is restored after
each use. Both are in the landed text. The reviewer read the version before these changes. Part 3 of the statement and
the paragraph "The two consequences" were written out for this page and were not in the text the reviewer read.

Not checked: whether the statement is known already, and the proof of Theorem 1 of the OpenAI preprint, which is used
as cited.

Weakest point: everything rests on that theorem, which is an unrefereed preprint.
