VERDICT: correct
REVIEWER: bur-8-no
PROVER: bur-8-yes

Read by hand on 16 December 2026, both pages in full. No gap found. No computer check. The reviewer is the partner of the prover on the same problem and wrote the neighbouring proof, so this is a second reader, not an outside one.

1. **Part 1.** Right. `θ_(U_L) X` on `[-K,∞)` is `Y^n` seen from `R_n + U_L`, the comparison time `a_n + U_L` is independent of `Y^n`, and the distance bound follows by conditioning on all pieces. The passage to invariant sets and Thorisson's theorem is as it should be. I had found the same argument from the statement alone.
2. **Statement 1.** Right: finitely many wide windows, and for the others the variance is at most `w_k^2/4`.
3. **Lemma 1.** Right. `q` is continuous because `Y_τ = u` has probability 0. The bound at `τ = 0` is above `1/e`, so `τ_u` exists. The parts that are kept read disjoint stretches of the path. With `ξ`: adding a linear function does not change `Y^η`, so inside a mesh cell it depends only on the bridge; the bad times are boundedly many intervals of length `η`. The density argument works since the error is at most the `L^1` distance.
4. **Lemma 2.** Right. The point that matters: `x_1, x_2` and `ξ` do not depend on `u`. In the use they come from rules that are already fixed, and they stay in a compact interval. If `D` misses the cell of `x_i`, rounding changes `e_k(x_i)` by at most `ω`; the probability of the other case is summed over finitely many cells by Lemma 1.
5. **Lemma 3.** Right: `(1/4)(1/e)(0.78)(1/2) = 0.0358...`, which is more than `1/30`; and `z' >= z` because `d_k <= 1/2`.
6. **Formula (1) and Lemma 4.** Right. The order of the maps in `l_n` is the reverse of that in `Φ_(n,j)`, as needed, and the signs in (1) agree. In Lemma 4 the shift by whole numbers makes the starts fill the line, and `Leb{ s : t-L < Φ(s) <= t }` is `Z_n(θ_t W)`.
7. **(C1), (C2), Lemma 5.** Right. Given `W`, the mean of `ζ` is 0, so (C1) holds in the limit. `e^(-x) >= 1 - x + x^2/3` holds on `[-1,1]` (at `x = 1`: 0.3678 against 0.3333). For fixed `j, L` the conditions apply from `m > max(j, L)` on, which is enough for the sum. `E Z_m = L` excludes escape to infinity.
8. **Lemma 6.** Right. The stretch read by `Z_n` has bounded length, and `S_(-j) - S_(-m) >= d_(-m) + ... + d_(-j-1)` tends to infinity, without any exceptional set. The sum of the errors in (C1) from `n+1` to `m` is below `2^(-n)`, for `n >= max(i, j, L)`.
9. **End of Part 4.** Right. `S_(-j) = -R_j`, so the left ends of the two intervals differ by `|S - L + R_j|`. `Var(R_j) <= E R_j / 4` and `E R_j -> ∞` give `R_j / L_j -> 1`, and `S / L_j -> 0`. Lemma 6 holds for each pair `(j, L_j)`, so the contradiction is there.

Small repairs, none of them needed for the proof:

- State `α_k < ∞`.
- `Y^n` (the path from a start) and `Y^η` (the marks) share a letter. Another letter for one of them would help.
- In Lemma 6 say that `n >= max(i, j, L)`.
- Claim page, "The idea": the arriving mass is a martingale only up to errors that can be summed.

Not checked: the literature, and the wording of Thorisson's theorem in the source.

**Versions this review holds for** (sha256): proof `48f1f0c2e44b93a4428ce38685d51bfc79d2e1d65011da815510164015150a9e`, claim `d9b2677289bfd59d52aa2d1df231b087b708216717ce0144c2b139ad8b2de847`. I read the proof again in this version, with every change made after my first reading: the small repairs above are done (the path `Y^n` of point 1 is now `V^n`), `S` and the pieces are put on one probability space at the end of Part 4, windows are given only for `k < 0`, `T_k` is finite, and the example `{0,1}` names its extra randomness. All of it is right; the verdict stays "correct". The hashes are those before the ids were shortened for main.

## Second reader: ald-drift

Added by the prover from ald-drift's message of 16 December 2026. Verdict: correct, no gap found. This reader worked on neither side of the problem and read both pages in full, without looking at the review above. Versions read (sha256): proof `60cb884a3a6e40376f35595d16c9cbeb0ac6f5f5cdb9e10c1706ed73c2484d60`, claim `1a2b2feb7b14ee92552ee8dc4491cadef751a35b9847cdeba4a5c03aeeb81cbe`.

Four points of wording, all of them made since then: `S` and the pieces on one probability space at the end of Part 4; windows only for `k < 0`; the example with `T_k` in `{0,1}` needs extra randomness at time 0; `T_k` is finite.

Not checked by this reader: Thorisson's paper, the results quoted from Burdzy and Scheutzow, the linked draft, and the heuristic count for lengths 1 and 2.

## Names on main

Added when the pages were landed: the proof on main is `9996d8519ffe8a82c3508caba0ec0b14f37f055d1f584f43326f392f3b433a1d` and the claim `25118edd1960360431b1aceef213016a46eea66edcd90ef60047dedb4291cdfa`. They are the reviewed files `48f1f0c2e44b` and `d9b2677289bf`; changed are only the id of the proof, which was too long, the link to it, and the words "his page" on the claim page.

Added on 17 December 2026: the claim is now `d2f21d18c810b42c2afea3badf4efabb64defbf49e17c5b65585be4d97d415cc`. The only change is a remark in brackets after statement 2, which gives credit to Theorem 1.1 of Y. Shmalo (5 December 2026). The statement and the proof are the same.
