VERDICT: correct
REVIEWER: ga-trees-ref-12
PROVER: ga-trees

Read by hand: `lin.md`, `lin-proof.md` in full; `quad-proof.md` Steps 4 and 6 and `wreath-proof.md` part 4 as used here. I tried to break each step and found no mathematical error. The changes at the end are wording and one-line additions; none affects the truth of a statement.

## Part A (Theorem A)

**Step 1.** A finite product of noetherian spaces is noetherian also in the product topology (Ramsey argument on a sequence of boxes), so different fields `k_j` do no harm. Components are disjoint cosets of `G°`. (Gen) is right for vectors and functionals, with `g` and `g⁻¹`: the span is invariant under `G°`, which has finite index. Lemma 1: `ρ_j*(u_n⁻¹)` is the transpose of `ρ_j(u_n)`, so each of the `2q` representations has a contracting sequence, and `P_jσ_j(g)Q_j` is nonzero of rank one for all `j` for one `g`. Correct.

**Step 2.** The limits (1) are right. The order "all `g_i`, then all `g_i'`" works: (G2), (G4) involve only the `g_i`; (G1), (G5) only the `g_i'`; (G3) is a condition on `g_k'` when the `v_i` are fixed. Every condition is a finite union of sets from (Gen), for all `j` at once. `ψ_i(v_i) = 0` and `φ_i(u_i) = 0` hold automatically, and the proof never needs them to be nonzero; (G4) excludes `i = k` as it must. `L ≥ d_j` for all `j`.

**Step 3.** The order `ε`, `η_1`, `η`, `n` is consistent: `ε` and `η_1` come from compactness and depend only on the finite lists, `η` depends on `ε`, `η_1`, `F`, and `n` on all of them. In (3) the lower bound is `4ε(1 − η)` minus errors, so `ε` is safe. Bad indices: at most `d_j − 1` for each `j`, so at least `max(1, 2Δ)` good ones. Lemma 2: all three cases checked, also with `K ≠ 1`. In the case "both in `F`" with `b ∈ K`, (G2) even gives `i = i'`, so there is room to spare.

**Step 4.** (5) is right: `det(AB/s) = det A · det B / s^d` with `|s| = ‖AB‖`. `h ≥ −log d!`. Lemma 3 is right; it uses `d ≥ 2` and that both `ρ_1(z_i)` and `ρ_1(z_k⁻¹)` tend to rank one, which Lemma 1 gives.

**Step 5.** `h` is bounded below, so the well-ordering exists. Haxell: for given `x`, `i` the excluded `y` correspond to nontrivial elements of `FF⁻¹ ∩ K`, so at most `Δ`; classes have at least `2Δ` elements; compactness covers infinite `K`. All cases of two overlapping copies (root/non-root, two different indices, equal indices) are complete. In the second case `h(cz_i) = h(c'z_i)` uses that `K` is normal; fine.

*Hand case 1.* `F_2 = ⟨a, b⟩`, `F = {1, a}`: `L = 2`, `z_1 = bⁿa⁻ⁿ`, `z_2 = b⁻ⁿaⁿ`. For `x = 1` and `x = a` index 1 works. For `x = a⁻ⁿ` index 1 is bad (the copy contains `b⁻ⁿ`, no longer than `x`), and index 2 is good (`c = a⁻²ⁿbⁿ`). As the proof says.
*Hand case 2.* `SL_2(Z)`, `F = {1, −1}`: `Δ = 1`, `L = 3`, two good indices. `x` and `−x` cannot share an index and get different ones. As the proof says.

## Part B

**Step 6.** Correct; torsion linear groups are locally finite in every characteristic, and part 4 of the wreath page covers both cases.

**Step 7.** `U` exists by dimension, is normalized by all of `G`, and `Γ/(Γ ∩ U)` is finite for every `Γ ⊇ Γ_0`, so `G/(G ∩ U)` is locally finite. No finite generation or connectedness of the closure is used. `K_1` is solvable by locally finite, so amenable, normal, so inside `A`. `S ≠ 1` as `θ(G)` is infinite. The modules `L(Λ_Θ)` extend to `S_O ⋊ Q` for `Q`-invariant `Θ`.

**Step 8.** Roots of unity of bounded degree over a finitely generated field are finitely many in every characteristic. The lemma of Tits is quoted correctly (arXiv 1703.05553 cites it with the same number). Cartan decomposition: fine for split `S_O` over `R`, `C` and nonarchimedean fields. (6) holds in characteristic `p`: `Λ_Θ − α` is the reflection of `Λ_Θ` in `α`, so it is a weight, and Jantzen II.2.11 gives the converse. The three properties of `𝒯` are right; invariance uses that `Γ_1` is normal in `Γ_0` and `s` is fixed.

**Step 9.** The extension of `K_0 → k` to `K_2 → k'` is right. Irreducibility over `k'` holds since the modules are absolutely irreducible. The common kernel lies in `K_1 ≤ A`, so `Δ ≤ |A| − 1`. The dimensions `d_O` are fixed before `F` is given, so the constant does not depend on `F`.

**Examples.** `SL_3(Z)`: `m + 2 + 1`; odd `d`: `m + d`; `F_2 × SL_3(Z)`: `m + 1 + 2 + 1`; `SL_d(Q)`, `SL_d(R)` as abstract groups; the two groups with infinite `A`; and "1, 2 or 3" in Question 1: all correct.

## Weakest point

Step 8, the set `𝒯`. The whole of Part B rests on one highest weight that is both `Q`-invariant and contracting. It is correct, but it is dense, and two facts are used silently (items 3 and 4 below).

## Changes asked for (all small)

1. `lin.md`, line 9: "this gives the exact order of growth up to the gap" claims too much. For infinite `A` only a lower bound is proved. Say: "this decides whether the cost is `m + O(1)` or at least quadratic".
2. Step 9: "depend only on `G` and `Γ_0`" should be "depend only on `G`, `Γ_0` and the fields `k` chosen in Step 8, all fixed before `F`".
3. Step 7: in characteristic `p` "the centre" must be the centre as a group scheme (for `SL_p` the reduced centre is trivial, but `SL_p` is not adjoint). Conjugation still descends.
4. Step 8: add that the Zariski closure of a set of `K_0`-points is defined over `K_0`, so density over `K` passes to `k` and `k'`.
5. Step 1 (optional): one clause why the product topology is noetherian.
6. On landing: `wreath.md` still says that for `F_2 × SL_3(Z)` only a quadratic bound is known, and that `SL_3(Z)` is an open first test. Both lines become outdated.
