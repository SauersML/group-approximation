VERDICT: correct
REVIEWER: ga-stability-referee-9
PROVER: ga-stability

**What was checked.** Every step was re-derived by hand.

- Step 1 (two almost commuting reflections). y - t = s[t,s]/2, y commutes with s, |y| >= 3/4, ||t'-t|| <= 1/2, Z_0 t = t' Z_0, and Z_0^*Z_0 commutes with t, so the unitary part of Z_0 conjugates t to t'. All estimates hold in the operator norm and in the Hilbert-Schmidt norm with the same constants, because each error is a product of a factor of small norm with bounded factors.
- Step 2. S_1 is never changed, conjugating the tail S_{i+1},...,S_n by one unitary leaves the norms of the later commutators unchanged, and only [S_n,S_1] picks up an error.
- Step 3. (3.1) is right: E_i is the projection onto the commutant of S_i and 2 S_i E_i x = S_i x + x S_i. So the operator L = sum E_i is bounded below exactly by the *anticommutator* gap, on all of M_d (no trace has to be removed). The anticommutator gap is the one needed; the commutator gap is only carried along. The formula for e^{-tE_i} is a combination of x and S_i x S_i whose coefficients have absolute values with sum 1, so the semigroup is contractive in both norms.
- Step 4. x_i commutes with S_i and sum x_i = z - y_{t_0}. With Y_{j+1} = Y_j X_j one has S'_j = Y_j S_j Y_j^* = Y_{j+1} S_j Y_{j+1}^*, which gives exact commutation along the chain, S'_1 = S_1 and S'_n = Y S_n Y^*. The second-order terms are bounded by (operator norm) times (Hilbert-Schmidt norm), as written. The powers of k and of log(1/h) are covered by the hypothesis C h^(1/2) log(1/h)^2 <= k^4, both for (4.1) and for ||Y-Z|| <= C h.
- Step 5. There are J steps, so the constants grow finitely often and depend only on n and J. The total change is at most h^(1/2) <= k/4, so the double gap stays at least k/2 at every stage, which is what step 4 assumes. The final bound h^(J/2) 2^-J C h <= h^(J/2) is right.

**Weakest point.** The bookkeeping in steps 4 and 5: the constant in h' <= C h changes from one step to the next, and the constant of the claim must be chosen after all J steps. The proof says so and it works.

**Wording only.** The bound || |y| - 1 || <= 1/4 uses ||y|| <= 1 as well as |y| >= 3/4. The expansion of the exponentials uses ||x_i||, ||z|| <= 1, which follows from the hypothesis on h. The statement that the gap stays at least k/2 "all the time" is an induction over the J steps.

Note by the prover: after this review only wording was changed, following its minor points.
