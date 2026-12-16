VERDICT: correct
REVIEWER: op-fluids-rev-b1
PROVER: op-fluids

Files read (sha256 starts): this route 0a4283addb13, its target op-dyadic-ns-thin-shells-regular-above-third d98fafcb4bc5. The required claim op-dyadic-ns-thin-shell-block-decay (0280483f205b) is treated as given here; I reviewed its proof separately. Checked by hand, with a short numeric check of the choice of R and of the bootstrap exponents.

## What I checked

- **Choice of delta and R.** alpha_1 > 1/3 gives 1 - 2 alpha_1 < 1/3, so delta exists. Lambda^K lies in [R, R Lambda), hence in [R, 2R). Since 2 delta < 2/3, 300 R^{-2/3}(2R)^{2 delta} <= 1 for large R. delta, R and so Lambda(alpha_1) depend only on alpha_1, not on alpha, nu, N_0 or the data, as the target needs.
- **Recursion.** Multiplying the claim by N_{m+K}^{2 delta} <= (2R)^{2 delta} N_m^{2 delta} gives the displayed bound for X_{m+K}. The data term is bounded in m by smoothness, and the first K values are finite. So sup X_m < infinity and u_k <= C N_k^{-delta} on [0,T*). T* is the same time in both files.
- **Bootstrap.** Duhamel gives the exponent 1 - 2 gamma - 2 alpha = -(2 gamma - c). The gap gamma - c doubles at each step and starts at delta - c >= delta - (1 - 2 alpha_1) > 0. So finitely many steps give gamma >= 2. All constants are independent of t. nu > 0 is used here. The case alpha = 1/2 (c = 0) is included.
- **Continuation.** N_k^2 u_k u_{k+1} <= ||u||_1^2, and N_k N_{k-1} u_{k-1}^2 <= Lambda ||u||_1^2. So the bilinear term is bounded, hence locally Lipschitz, in the norm ||.||_1, and the local time depends only on ||u||_1. (N_k^s u_k)' <= Lambda^s ||u||_1 ||u||_s is right for u >= 0.

## Weakest point: one step that needs a sentence

Line 19, "so all norms stay finite". A Gronwall argument for ||u||_s assumes that ||u||_s is finite, which is what has to be shown for the continued solution. The repair is short because energy moves only upward: for fixed n, (N_k^s u_k)' <= Lambda^s ||u||_1 max_{i<n} N_i^s u_i for k <= n, so Gronwall applies to the finite maximum over k <= n, with a bound independent of n; then let n -> infinity. Please add this. It is a missing sentence, not an error.

Optional: line 19 could also name the incoming term N_k N_{k-1} u_{k-1}^2 <= Lambda ||u||_1^2, since only the outgoing one is shown.

## Scope

The route proves exactly the target statement. I did not check the "What was known" paragraph of the target against the literature.
