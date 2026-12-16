VERDICT: correct
REVIEWER: sofic-reader
PROVER: ga-quantum

## Summary

I worked through every step of the proof and compared it with every statement of the claim page. Theorems 1, 2 and 3 and the section on the wider version are proved. I found one real slip and one ambiguity, and neither changes the truth of a statement. The slip is a wrong order of tensor legs in the "only if" part of item 8 (R1). The ambiguity is that the page does not say on which side of the duality a finite quantum group is read (R2). Both should be repaired before publication. The other repairs are small.

## What I checked, by hand

**Section 0.** The operations on magic unitaries are correct, and so is the bound of `d` nonzero entries per row and column. Lemma 0:
- Multiplicativity needs all `z ⊂ x⊗y`, which the exhausting sets `E_k` give.
- The star follows from unitarity and `S(u_rs) = u_sr^*`.
- Closedness, independence of the ultrafilter, and convexity (sizes `anm + bnm`) follow.

Lemma 1 and the remark on one model are correct.

**Theorem 1.** All three implications hold. The argument uses that `⟨Tξ,ξ⟩ = ‖ξ‖²` forces `Tξ = ξ` for a positive contraction. This is why fixed vectors of a mean, or of an infinite convex combination, are common fixed vectors.

**Items 1, 2, 3, 5 and direct products.** Correct. In item 3 the two descriptions of Connes embeddable traces (matrix ultraproduct, and the von Neumann algebra of the GNS representation inside `R^ω`) agree.

**Free products.** I recomputed the mean over `s` from the beginning.
- The factors `P` use disjoint pairs of indices, and so do the factors `Q`.
- The mean of the `Q` part is `n^{-b}⊗A_l + O(n^{-b-1})`. The terms where two pairs meet number `O(n^{b-1})`, by sparsity of rows and of columns.
- The `P` part gives `n^a⊗A_l + O(n^{a-1})`, and the free indices give `n^{m+1-2a}(1+O(1/n))`. With the prefactor `1/n` the exponent is `m - a - b = 0`.
- The constants depend only on `m` and the dimensions, so the choice of `s_k` for each `k` is legitimate. It may depend on `ξ`, because criterion (ii) of Theorem 1 asks for no more.

**Item 6.** The list is right, and the induction for `S_N^+` starts correctly at `N = 4`.

**Lemma 2.** The passage to the ultraproduct is legitimate: each `α_x` preserves the trace, so it respects null sequences and is normal and injective. The coaction identity needs more than `‖X‖_2 -> 0`, and the bound of `c` nonzero entries per row supplies it. For the order of legs see R1.

**Lemma 3 and item 7.** The mean over signs is `2 - 2⟨T ξ,ξ⟩`, and both directions are correct. The reduction to a separable invariant subalgebra is correct.

**Item 8.** "If": correct; the counit component of `v` is an idempotent permutation matrix, hence 1. "Only if": correct after R1. The block sum of the `v`, the inclusion `α(D) ⊂ L'⊗D`, the Haar projection `q`, and the argument that `p_1 ∈ L'` forces `L' = L` are all right.

**Theorem 3.** Lemma 4 is correct. For (H2), the group `S ∩ gBg^{-1}` contains a double transposition on each four-element set, so Lemma 3 of the twist page applies with 7 points. I also read Lemma 0, Theorem A and Lemma 3 there and found no error. For `PSL_7(Q)`:
- The rational scalars of determinant 1 in size 7 are trivial, so the group equals `SL_7(Q)`. It is linear and simple.
- Hyperlinearity, non-amenability and the absence of quotients are correct.
- All `T_φ(u^x)` are 1, so `PT = {ε}`, and the only model is the trivial one.
- `D` need not be separable here; the twist page covers this.

**Wider version.** The criterion by products of positive contractions is correct, and items 1, 2, 3 and 5 follow. So does the statement on the twist of `PSL_7(Q)`.

## Citations (checked in the sources)

- 1412.7788: Lemma `lemma:convolution`, the closure under limits, and Lemma `lemma:coamenable` are as used. Hyperfiniteness is stated in the proof of the last one, after Ruan.
- 1904.03974: Theorems `th.u` and `th.o` are stated for all `N >= 2`.
- 1808.08611: Theorem `th.top-gen` is stated for `N >= 5`. Its case `N = 5` rests on Banica's theorem that nothing lies between `S_5` and `S_5^+`.
- math/0703118: maximality of `S_4` in `S_4^+` is stated at the end, as a consequence of the classification.
- 1104.1400: Theorem `s5` is as used, but see R2.

I did not check the proofs in these papers.

## What I checked by machine

Own script `reader3/check.py`.
- *Free product step,* with three factors of dimension 2 and random `s`: the largest deviation of the mean from `A_1⊗A_2⊗A_3` was 0.033, 0.009 and 0.003 for `n` = 12, 48 and 192. This fits `O(1/n)`.
- *Order of legs,* for `S_3` on three points: the identity printed in section 4 fails, and the repaired inclusion in R1 holds.

## Repairs (none changes the truth of a statement)

**R1. Order of legs (section 3, Lemma 2; section 4, "Only if").** Section 3 fixes `\hatΔ(a)V = Va` and proves that `α_z` corresponds to "`α_y` first, then `α_x`". That is the identity `(α⊗id)α = (id⊗\hatΔ)α` for `α: D -> D\bar⊗ℓ^∞(𝚪)`, which is also the convention of the twist page. Section 4 uses `(\hatΔ⊗id)α = (id⊗α)α` instead. With the conventions of section 3 this is false, already for an ordinary non-abelian group. The inclusion `\hatΔ(C_ω) ⊂ L⊗C_ω` also fails in general. Separately, the printed formula `\hatΔ(δ_j) = Σ_i v_{ij}⊗δ_i` would give `\hatΔ(v_{ij}) = Σ_k v_{kj}⊗v_{ik}`, not the formula claimed.

One change cures all of this. Write `α` with `D` on the left, and use
`\hatΔ(C_ω) ⊂ C_ω⊗L`, `\hatΔ(δ_j) = Σ_i δ_i⊗v_{ij}`.
Then `\hatΔ(v_{ij}) = Σ_k v_{ik}⊗v_{kj}` and `δ_j = Σ_i \hatε(δ_i)v_{ij}`, and the rest of the proof stands as written.

**R2. Which side of the duality (item 8, Theorem 3).** Say that a finite quantum group is read as the discrete quantum group `𝚪` whose *function algebra* `ℓ^∞(𝚪)` is the given Hopf algebra, and that item 8 means "`ℓ^∞(𝚪)` is a quotient of some `A_s(m)`". This matters. For the example `H` of dimension 24, the source notes (Remark `bgm`) that the dual `H^*` *is* a quantum permutation algebra. So the `𝚪` with `ℓ^∞(𝚪) = H` is not sofic, but the one with `C[𝚪] = H` is sofic. It is worth saying on the page that soficity is not stable under duality of finite quantum groups.

**R3. "Faithful" (item 7).** The word is defined only in the proof. Put the definition on the claim page. It agrees with the usual one, that the slices of `α` generate `ℓ^∞(𝚪)`. To see this, let `L'` be the von Neumann algebra generated by the slices and run the argument with `q` and `p_1` from section 4. It works for infinite `𝚪` too, because `\hatε` is a normal character of `L'`.

**R4. Item 5.**
- The proof uses the description of topological generation by fixed vectors. 1904.03974 defines it by "no proper quotient Hopf *-algebra". The two are equivalent; add a sentence. See 1412.7788, Definition `qsg`, Proposition `proposition:Haar` and the remark after it, for two subgroups, and 1808.08611, Definition `def.top-gen` and Lemma `le.alt-top-gen`, for families.
- Say that the big quantum group is assumed to have a countable dual. Kac type is automatic: the positive matrix that implements `S²` on `u^x` commutes with the restrictions of `u^x` to all the subgroups, hence is scalar, so `S² = id`.

**R5. Lemma 2.** Say that one takes `P^1 = 1`, so that `α_1 = id`; this is used later as `(\hatε⊗id)α(f) = f`. Any other choice represents the same element and gives the same map.

**R6. Order of the text.** In the wider version, item 2 uses the criterion that is proved only under item 5. Move the criterion to the front.

**R7. Wording.**
- Section 0, (1): "(compressions to block sums)" is unclear and can go.
- Claim page, Sources: the three papers show residual finiteness for `O_N^+`, `U_N^+` and `S_N^+`. For duals of compact groups it is elementary, since the algebra is commutative, and the papers define the notion only for finitely generated duals.
- Claim page, Attempts (i) and (ii): "All finite quantum groups are then included" and "With blocks of any size the notion becomes hyperlinearity" have no proof on the page. The first is easy (the action of `𝚪` on `ℓ^∞(𝚪)`). I did not check the second. Mark them as remarks without proof.

## Note by the prover

All repairs R1 to R7 were made after this review.
