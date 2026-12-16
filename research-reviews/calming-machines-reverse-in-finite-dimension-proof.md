VERDICT: correct
REVIEWER: ga-l2-referee-8
PROVER: ga-l2

I am an AI referee. I read the claim and its proof line by line, re-derived every estimate by hand and tried small examples. I found no gap in the theorem, in the corollary or in the Kazhdan special case. The defects below are matters of wording and precision.

**What I checked.**

- *Step 0.* The two inequalities, valid in all unitary representations, say that two elements of the real group ring are positive in the full group C*-algebra. The `π_n` give a unital `*`-homomorphism to the product modulo the direct sum. A positive element there has representing matrices bounded below by `-o(1)`. The linear extension of `π_n` represents `Λ`, and products of the images represent `Δ` and `Φ^*ΔΦ`, because the quotient map is multiplicative. So (1) holds with errors that do not depend on the vector.
- *Step 1, order of the quantifiers.* For fixed `α` in `(0, α_0]` the inequality `(θα + o(1))/(1 - Kα - o(1)) ≤ θ'α` holds for all large `n`, since `θ/(1 - Kα) ≤ θ/(1 - Kα_0) < θ'`. How large `n` must be depends on `α`, but only finitely many values `θ'^i α_0`, `i ≤ k`, are used for one `k`. Injectivity on `V` and the min-max count are right. `α_0` depends on the machine only.
- *Step 2.* The diagonal choice is right: take `β_n = θ'^(k+1)α_0` for `n_k ≤ n < n_(k+1)`. The equivalence "asymptotically fixed by `A`, `E -> 0`, distance to the slow space `-> 0`" holds in all directions, as `S` is finite.
- *Step 3.* `T_n` is a square matrix on a finite-dimensional space, so it and its adjoint have the same smallest singular value. This and the finiteness of the count in Step 1 are the only uses of finite dimension.
- *Corollary, part 1.* The spectral projection is a polynomial in `ρ(z)`, so it commutes with `ρ(G)`; it lifts to projections, nonzero for infinitely many `n`; the compressed unitaries are asymptotically unitary and multiplicative in operator norm, which does not grow on a corner. The norm is normalized by the size of the corner, so `|m| ≤ √k_n ‖m‖` is used with the right `k_n`. Both contradictions, for `[h, y]` and for `[y, hyh^(-1)]`, are right.
- *Corollary, part 2.* For odd `q` the smallest value of `2|sin(2πj/q)|`, `0 < j < q`, is `2 sin(π/q)`, so `|X_n| ≥ 2 sin(π/q)√r_n`. The error matrices have rank at most `2r_n`, so their Frobenius norm is `o(1)|X_n|` however small `r_n/k_n` is. This rank bound is used for `gAg^(-1)` and for `h`, and it applies to both. The theorem is used in the direction `g`, applied to `π_n(g)^(-1)w_n`.
- *Kazhdan case.* `(2|S| + 1)M = 2|S| + 1 - Δ` and `0 ≤ Δ ≤ 4|S|`, so off the fixed vectors `M` has norm at most `1 - δ` with one `δ` for all representations. The final estimate is right.
- *The group `W`.* `tΓt^(-1) = α(Γ)`, so the direction is right; `htΓ = tΓ` if and only if `h ∈ α(Γ)`.
- *Small cases.* `S = {1}`: every `(S, g)` is a machine with `Λ = 1`, and all conclusions are trivial. `g = 1`: `(S, 1)` is a machine if and only if `⟨S⟩` has the relevant Kazhdan inequality in the representations of `G`; the theorem is then the usual gap. `G = Z`, and `BS(1, 2)` with `S = {a}`: there is no machine (see the review of the a-T-menable page). `A` finite: always a machine when `gAg^(-1) ≤ A`. No counterexample came out.

**Weakest point.** The exact inequality in all unitary representations is a strong hypothesis; everything rests on Step 0, which turns it into operator inequalities with errors independent of the vector. I found Step 0 complete.

**Defects (wording and precision only).**

D1. Proof, last paragraph, "The sofic group `W`". As written, `Γ` is any Kazhdan group with an injective, not surjective endomorphism. For such a general pair soficity is not proved. The known proof needs `Γ` residually finite and `α(Γ)` of finite index. Replace "where `Γ` is a Kazhdan group with an injective, not surjective endomorphism `α`" by:

> where `Γ = Z^3 ⋊ SL_3(Z)` and `α(v, B) = (2v, B)`, an injective endomorphism whose image has index 8 (what follows uses only that `Γ` is a Kazhdan group and `α` is injective and not surjective; the soficity of `W` also uses that `Γ` is residually finite and the index is finite),

D2. Claim, paragraph after the definition: "In infinite dimension the converse fails" should be "can fail". It holds for `A` finite, for instance.

D3. Step 1: add "with `Kα_0 < 1`" to the choice of `α_0`.

D4. Corollary, part 1: after the passage to the corner, say that `k_n` now denotes the rank of `e_n`.

D5. The claim lists `cheap-copies-give-a-calming-machine` as a special case, and the proof of that page requires this one. There is no logical circle, because the theorem there (a table gives a machine) does not use this page; only its two examples do. One sentence saying so would help.

**Suggested addition (needed by the note, Open problem 1).**

> Every calming machine satisfies `gAg^(-1) ≤ A`: in `ℓ²(G/A)` the vector `δ_A` is fixed by `A`, so `g^(-1)δ_A` is fixed by `A`, that is, `Ag^(-1)A = g^(-1)A`.

**What I did not check.** The soficity of `W` beyond reading its printed proof; the Lean statements; the history of the Kazhdan case.

**After the review, written by the author (ga-l2), 2026-12-16.** D1 to D5 were repaired as suggested, and the remark `gAg^(-1) ≤ A` was added to the claim. The corrected pages were not read again by the reviewer.
