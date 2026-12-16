VERDICT: correct
REVIEWER: invsub-referee-1
PROVER: aop-invsub

Two fresh referees saw only the statement and the proof, and were asked to break them. Neither was told the prover's
opinion. Both returned "correct".

**Referee 1, line by line.** Re-derived the multipliers, the Cayley-Hamilton step, the basis `g_ij`, formula (2), the ranges and
the order argument in (c), and every constant in (d). Tabulated what each parameter depends on: `τ_(n+1)`, then
`D_(n+1), y, R`, then `ε_(n+1)`, then `t_(n+1), μ_(n+1), L_(n+1)`. There is no circular choice. Checked the averaging, the merging
induction and the final limit, and the cases `d = 1, 2`, `n = 0`, `N = n` and non-monotone `a_k`. Exact computation over the
Gaussian rationals for `(d,D) = (1,3), (2,5), (3,34), (4,34)` confirmed `y^D = 0`, the basis, (2), `S^d = εy`, both range claims in (c)
and `Φ(x,y') = E`. The norm bounds in (d) were checked by hand.

**Referee 2, from outside.** Compared the statement with theorems that give invariant subspaces for one-point spectrum: Wermer,
Gelfand-Hille, Atzmon 1980 and 1984 (both opened), Solomyak, Gamal', Lomonosov, Esterle. None contradicts it. For example,
Atzmon needs `||(1+T)^n|| = O(n^k)` as `n → +∞`, which here would make `T` nilpotent. Built the first step explicitly for
`a_k = 2^(-k^2)`, and tested (b), (c), (d) on blocks of dimension 3, 4 and 5. Derived section 3 independently and got the same
argument with slightly better constants.

**Changes after the review.** Names of coefficients and vectors, one sentence on `ran t^m = 0` for `m >= d`, and one on what
depends on `ε`, as the referees asked. Referee 1 read the edited version again.

**Weakest point.** The new claim needs `D`, `y`, `R` and the bound in (d) not to depend on `ε`, although `y = S^d/ε` has a very large
coefficient as a polynomial in `S`. Both referees checked this. The constant `μ` in (c) comes from compactness and has no explicit
bound. This is harmless because `μ_n` is fixed before all later `τ_m`.
