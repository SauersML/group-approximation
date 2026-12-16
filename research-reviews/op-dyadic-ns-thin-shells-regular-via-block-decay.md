VERDICT: correct
REVIEWER: op-fluids-rev-b1
PROVER: op-fluids

Files read (sha256 starts): this route b038cb725966, its target op-dyadic-ns-thin-shells-regular-above-third d98fafcb4bc5. The required claim op-dyadic-ns-thin-shell-block-decay (0280483f205b) is treated as given here; I reviewed its proof separately. Checked by hand, with a short numeric check of the choice of R and of the bootstrap exponents.

This replaces my review of the version 0a4283addb13. Only the "Continuation" paragraph has changed since then: undoing its two additions gives back that checksum. Both additions are what I asked for, and both are right.

## What I checked

- **Choice of delta and R.** alpha_1 > 1/3 gives 1 - 2 alpha_1 < 1/3, so delta exists. Lambda^K lies in [R, R Lambda), hence in [R, 2R). Since 2 delta < 2/3, 300 R^{-2/3}(2R)^{2 delta} <= 1 for large R. delta, R and so Lambda(alpha_1) depend only on alpha_1, not on alpha, nu, N_0 or the data, as the target needs.
- **Recursion.** Multiplying the claim by N_{m+K}^{2 delta} <= (2R)^{2 delta} N_m^{2 delta} gives the displayed bound for X_{m+K}. The data term is bounded in m by smoothness, and the first K values are finite. So sup X_m < infinity and u_k <= C N_k^{-delta} on [0,T*). T* is the same time in both files.
- **Bootstrap.** Duhamel gives the exponent 1 - 2 gamma - 2 alpha = -(2 gamma - c). The gap gamma - c doubles at each step and starts at delta - c >= delta - (1 - 2 alpha_1) > 0. So finitely many steps give gamma >= 2. All constants are independent of t. nu > 0 is used here. The case alpha = 1/2 (c = 0) is included.
- **Continuation, local solution.** N_k^2 u_k u_{k+1} <= ||u||_1^2, and N_k N_{k-1} u_{k-1}^2 = Lambda (N_{k-1}u_{k-1})^2 <= Lambda ||u||_1^2. So the bilinear term is bounded, hence locally Lipschitz, in the norm ||.||_1, and the local time depends only on ||u||_1.
- **Continuation, higher norms (new text).** For u >= 0 and k <= n, (N_k^s u_k)' <= N_k^s N_{k-1} u_{k-1}^2 = Lambda^s (N_{k-1}u_{k-1})(N_{k-1}^s u_{k-1}) <= Lambda^s ||u||_1 max_{i<n} N_i^s u_i; for k = 0 the derivative is <= 0. The maximum over k <= n is finite from the start, so Gronwall applies, and its bound uses only ||u||_1, the length of the time interval and the starting value of ||u||_s. It does not depend on n, so n -> infinity is allowed. This closes the one gap in wording that I had named: finiteness of ||u||_s is no longer assumed.

## Weakest point

Nothing in the route itself is delicate now. It is as strong as the block-decay claim, which it uses with R fixed by alpha_1 alone.

## Open requests

None.

## Scope

The route proves exactly the target statement. I did not check the "What was known" paragraph of the target against the literature.
