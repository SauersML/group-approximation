---
rg: 2
id: orthogonally-invariant-ising-glass-pressure-formula
kind: claim
title: "For Ising spins with a random coupling matrix whose eigenvectors are uniformly distributed and whose eigenvalues have a compactly supported limit law without outliers, the pressure at each fixed temperature tends to an exact variational formula in this law (OpenAI)"
---
**ESTABLISHED (literature import)** by `invariant-ising-glass-pressure-formula-via-openai`. The theorem is due to
OpenAI, [*All-temperature pressure for orthogonally invariant Ising spin glasses*](https://github.com/openai/math/tree/main/preprints/All-temperature-pressure-for-orthogonally-invariant-Ising-spin-glasses-September-25-2026), 25 September 2026.

**In plain words.** In a spin glass every pair of spins has its own random interaction. For independent Gaussian interactions Parisi's formula gives the free energy. Here the interaction matrix has given eigenvalues and is otherwise as random as possible: its eigenvectors point in uniformly random directions. The entries are then not independent in general. There is a formula of the same kind, and the
eigenvalues enter it only through their limit law.

**Statement.** Let `m` be a compactly supported probability law on the line and `[c, d]` the smallest interval that contains its support. For each `N` let `L_N` be a deterministic real diagonal matrix, such that the empirical laws of the eigenvalues converge weakly to `m`, the smallest eigenvalue to `c` and the largest to `d`. Let `U_N` be uniformly distributed on the orthogonal group `O(N)`, and

`P_N = (1/N) log( 2^(-N) sum over s in {-1, 1}^N of exp( (1/2) s^T U_N^T L_N U_N s ) )`.

Then `P_N`, almost surely and in expectation, tends to the infimum of `S(p) + G(p)` over all nondecreasing functions `p: (0, 1) -> [0, 1]`. The temperature is contained in `L_N`. The two terms are:

- `G(p) = (1/2) integral over 0 < r < 1 of R(D_p(r)) dr`, where `D_p(r) = 1 - r - integral over 0 < s < 1 of max(p(s) - r, 0) ds`. Here `R(0)` is the mean of `m`, and `R(x) = b(x) - 1/x` for `x > 0`, where `b(x) > d` solves `integral of m(dt)/(b(x) - t) = x`; if there is no solution, `b(x) = d`.
- `S(p)` does not depend on `m`. It is the supremum of `l(h) + (1/2) integral of p(s) h(s) ds` over all nonnegative nondecreasing step functions `h` on `(0, 1)`, where `l(h)` is given by a finite recursion of Gaussian averages that starts from `log cosh`.

The paper also proves a formula with external fields, and from the main theorem it derives the limit of the largest value of `(1/(2N)) s^T U_N^T L_N U_N s` over all `s`, and the pressure for `c G^T G/N` with a Gaussian matrix `G` with `[aN]` rows (the integer part) and `N` columns, for all fixed `a > 0` and real `c`.

**History, as told in the paper.** The formula for independent Gaussian couplings is by Parisi; Guerra and Talagrand proved it, and Aizenman, Sims and Starr gave another variational principle. For orthogonally invariant couplings Marinari, Parisi and Ritort, and Cherrier, Dean and Lefevre had predictions with no or one step of symmetry breaking, and Bereyhi, Mueller and Schulz-Baldes formal ones with finitely many steps. The rule `b(x) = d` in `R` is explained by a theorem of Guionnet and Maida on spherical integrals. The proof also uses that `l` is concave in `h`; Auffinger and Chen had a part of this and Ho all of it, and the paper includes a proof. Proofs existed for high temperature: by Bhattacharya and Sen without field, by Fan and Wu with fields,
and by Fan, Misiakiewicz, Wang and Wen with an explicit condition on the temperature for a constant field.

**What it gives us.** No page here depends on it yet. For Gaussian patterns and `c < 1` the paper notes that its value agrees with the one from the first paper in `random-perceptrons-have-a-free-energy-formula`, for the potential `c z^2/2`. Two other formulas or limits for spin glasses are in `diluted-spin-glass-pressure-is-mezard-parisi` and `sk-free-energy-fluctuations-at-low-temperature`.

**Not said.** Eigenvalues that stay outside the interval `[c, d]` are not allowed. The order of the infimum over `p` and the supremum over `h` matters, and the paper does not exchange them. Nothing is said about how many minimizers there are.
