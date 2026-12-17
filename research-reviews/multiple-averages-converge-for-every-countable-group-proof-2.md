VERDICT: correct
REVIEWER: qi-reader-3
PROVER: deep-dynamics

Second reading of `research/multiple-averages-converge-for-every-countable-group.md` as landed in 09fa517ed34, 2026-12-16. I went through the proof before I opened the first review (open-dynamics). Both readings agree. After the page was divided into a claim page and a proof page (11b41ff8b7a) I read both again: the proof of Theorems A to D is the same, and the verdict holds for that version. This one adds the comparison with print, one small repair in Section 7, and two additions to the text.

## In short

Theorems A, B, C and D are proved as stated. I found no gap. The theorem is not a formal consequence of a printed theorem that I know. The proof has the skeleton of a printed one, T. Austin's coupling proof of Walsh's theorem (arXiv:1310.3219), and the page should name it.

## Is the statement what its words promise?

- *Which averages.* The "triangular" ones, `T_1^g f_1 · T_1^g T_2^g f_2 · ...`, as in Austin and Zorin-Kranich. For abelian `Γ` this is the general case (replace `T_2` by `T_1^{-1}T_2`). For other `Γ` it is not: `T_1^g f_1 · T_2^g f_2` is not covered, because `T_1^{g^{-1}}T_2^g` is not an action. The formula on the page is clear, the title and a reader's memory are not. One sentence would do.
- *Which weights.* The laws of a random walk, averaged over time, with the new step on the right, and uniformly in the starting point `h`. The support of `κ` need only generate `Γ` as a group. For amenable `Γ` also the sets with `|F_i b Δ F_i|/|F_i| -> 0`.
- *Which convergence.* Norm of `L²`. Theorem B: almost every path, again in the norm of `L²(X, μ)`. Nothing is claimed for almost every `x`.
- *Which measures.* Every probability space, invariant measure. Stationary measures on `X` are not treated.
- *Convention.* `T^g f = f ∘ g^{-1}` is needed for the uniformity in `h`. Since 11b41ff8b7a it stands in the statement. The new paragraph "The other convention" is right: for fixed `h` the inverse walk and the two-sided mean give the same `F`, and the example shows that this is not uniform.

## The proof, line by line

- **Section 0.** (N1), (N2) hold in both examples. In Example 1 the mean ergodic theorem for the contraction `π(κ)` gives the orthogonal projection onto its fixed vectors, and these are fixed by `Γ`. Periodic walks are harmless.
- **Lemma 1.** Both reductions to `k-1` actions are right, the second for `(T_k, ..., T_2)` in this order. `c = c'` uses uniformity in `h` for both limits, and it is there. The invariance of `Λ` follows from the second limit at `h = b`.
- **Section 2.** `ρ^g` preserves `θ` on `D` only. For `Γ` not amenable it does not preserve `θ` on `M`, and the page does not say or use that it does.
- **Lemma 2.** Right, also for `β` with infinite support.
- **4.1.** `H^ρ` is closed under `*`, so `Pζ = 0`. The passage from `L^∞` to `L²` is uniform in `g`.
- **4.2.** This is the heart. The equivariance uses `ρ^g η* = η*` and that `ρ^g` is unitary on `H`. The estimate (4) holds for all `g` at once because `S_j^g r_j` keeps its sup norm. I recomputed the formula for `τ(p · w_t(g))` from (3), (2), (1), and then (5). The only commutation used is that of `T_(j;k]^b` with `S_j^g`. The new actions are automorphisms of `M = C(Z)` that preserve `θ`, hence act on `L^∞(Z, θ)`. The induction hypothesis is used for the same net and a space that need not be separable, and it is stated for both.
- **4.3, Sections 5, 6.** Right. In Section 6 the martingale argument is made in one residue class mod `m` at a time, as it must be.
- **Section 7.** The algebra, and both means: right. For the example see "What should change", 2.
- **Section 8.** Right. `T_(i;j]` with `i >= 1` is what the induction needs for `(T_2, ..., T_k)`.

## Small tests by hand

- `k = 2`, `T_1` trivial. Then `u(g) = f_1 · T_2^g f_2`, and `F = f_1 · P_2 f_2` with `P_2` the projection onto the `T_2`-invariant functions. In the proof: `Λ(p_1, p_2) = τ(p_1 P_2 p_2)`; for `η = ι_1(a)ι_2(q)` with `q` invariant, `σ(r, η) = q · P_2(ra)`. So `V` is the space of `T_2`-invariant functions, and 4.1 and 4.2 give the right limit.
- `k = 2`, `T_2` trivial: `F = P_1(f_1 f_2)`. `Γ = Z`, `T_2 = T_1^{-1}`: `F = f_2 · P_1 f_1`. Both agree.
- `Γ = X` a finite group, `T_1` left and `T_2` right translation: `F(x)` is the mean over `y` of `f_1(y) f_2(y x y^{-1})`, also for a walk that is periodic.

## Does it follow quickly from print?

I looked at the four natural ways. None gives it as a corollary.

1. *Skew product over the path space* (Kakutani's way to random ergodic theorems, enough for `k = 1`). For `k >= 2` the maps over the shift generate a group that contains the fibre maps `T_2^{g_1}, T_2^{g_2}, ...` and the shift that permutes them. It is not nilpotent, not even for `Γ = Z`. So Walsh's theorem does not apply.
2. *Zorin-Kranich* (arXiv:1111.7292, read with the proof of the main theorem). Amenability is used twice: in (3.2), where the Følner set is almost invariant under every single `g`, for the inverse theorem 6.5; and in Lemma 3.3, where two Følner sets are put into a third. For weights `ν_N` on a group that is not amenable the first fails for some `g`, by Reiter's condition. Only `ν_N * κ ≈ ν_N` is left.
3. *Austin's coupling proof* (arXiv:1310.3219, read completely). The skeleton is that of Section 4: functions defined by a limit coupling ("basic functions"); a function orthogonal to all of them gives averages that tend to 0 (Proposition 3.4); for a basic function the average is the conditional expectation of a simpler average on an extension (Proposition 3.3); then the closed span. The paper treats sequences in one group, and expects no trouble for discrete amenable groups. The invariance of the coupling under the shift is taken from the Følner property (Step 3 (ii)). For a random walk this step gives only stationarity.
4. *Farhangi, Lemma 3.5* (read). A mean that is stationary under a walk with full support is invariant on all correlations. This repairs the step that fails in 3. It does not give uniqueness of the mean or convergence, as the page says with its example `Z`.

So the new parts are: Lemma 1, the mean computed from both sides, which makes `ρ` unitary and gives one value for all limits; fixed vectors of `ρ` in place of an invariant coupling; and the uniform statement that makes the induction close. My summary: a new theorem as far as I can see, with a short proof that joins two ideas in print. Somebody who has both papers open could find it.

For what experts wrote about the case without amenability: Bergelson, Robertson and Zorin-Kranich (arXiv:1410.5385) say in the introduction that averaging along Følner sequences is then unavailable and that limits along minimal idempotent ultrafilters have been used instead. They quote for `k = 2` and all countable groups characteristic factors for such limits (Bergelson and McCutcheon 2007). These limits are other numbers than the mean: for `k = 1` they give the projection onto the almost periodic part, not onto the invariant part.

**Search:** eleven web searches, four queries to DataCite (Zenodo is included there), titles and abstracts since 2025. The new papers on convergence that I saw (generalized polynomials, arXiv:2612.02228; multiplicative actions, arXiv:2609.00405) are about other averages. I found no earlier proof. Short searches have missed such things before, so this is weak evidence.

## What should change

In the version 11b41ff8b7a these are open:

1. *Name Austin's proof.* "The idea to pass to such a limit system ... is known from proofs of Walsh's theorem" should cite arXiv:1310.3219 and say that the division into 4.1, 4.2 and 4.3 follows it.
2. *Section 7, "Uniform on one side only".* The text claims that no `ν` works, but compares 1/2 with a value 1/4 that it computes only for `ν = ν_i`. Repair: for the same `n` take also `h = 1`, `h' = (1 n)`. Then `gh'` sends 1 to `n` for every `g` in the support, and the sum is 1/4. So for every finitely supported `ν` both values 1/2 and 1/4 occur. For general `ν` approximate in `ℓ¹`.
3. *Statement.* One sentence that the triangular form is meant, and that `T_1^g f_1 · T_2^g f_2` is not covered when `Γ` is not abelian.
4. *What was known* (optional). For `k = 2` and all countable groups the characteristic factors along minimal idempotents, as above.

Done since the first version: the convention in the statement, the definition of weak mixing, the null set in Theorem B, the credit to Farhangi's lemma, the work of Bergelson and McCutcheon on weak mixing.

None of these touches the proof of Theorems A to D.

## Not checked

The proofs in the cited papers, except those named as read above. I read the covering argument in Farhangi's Proposition 3.6, but did not check Theorem 1.3 of that paper, so the bound for `m_A` in "With recurrence" is right if that theorem is. The printed text of Bergelson and McCutcheon 2007 was not at hand. I know its result for `k = 2` from arXiv:1410.5385, and did not check what the page says about its Theorem 5.1. The Lean files I did not read.
