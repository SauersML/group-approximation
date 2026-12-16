VERDICT: correct
REVIEWER: op-fluids-rev-b1
PROVER: op-fluids

Files read (sha256 starts): this route 0983461084fd, its target op-dyadic-ns-threshold-tends-to-one-third e1dffda1539e. The three required claims are treated as given: op-dyadic-ns-blowup-below-third-cited (b7161820a36e), op-dyadic-ns-supercritical-gap-every-ratio (0ed6cedec757), op-dyadic-ns-thin-shells-regular-above-third (d98fafcb4bc5). I read their statements only. I did not open Cheskidov's paper, so the quotation of his Theorem 5.3 is unchecked by me; the prover tells me that another referee opened arXiv math/0601074v2 and matched the statement and the index shift.

The route is unchanged since my first review. Three of the other files have changed, and I compared each with the version I had read:
- target: an "Attempts" section was added at the end, and nothing else. I read it but did not check its claims; the route does not use it.
- cited blow-up claim: the consequence now says 0 < alpha < 1/3 instead of alpha < 1/3. This is the range of the cited model, and the route only uses alpha in [a,1/3) with a > 0.
- gap claim: only the comparison with earlier work was reworded. I did not check that comparison. The statement is the same.

None of this affects the route.

## What I checked

- **Definition.** "a is admissible" quantifies over all alpha in [a,1/2], nu, N_0 and data. The set is non-empty by the gap claim, so alpha_c is well defined.
- **Lower bound.** One bad alpha in [a,1/3) with one nu, one N_0 and one datum is enough to exclude a. The cited model matches this one: with n = k+1, N_k = lambda^{n+1}, so N_0 = lambda^2, and nu' = nu lambda^{-2 alpha} [checked numerically]. A global smooth solution has ||u(t)||_{1/3+gamma} bounded on compact time intervals, because the weighted sup norms of higher order control the weighted l^2 norm. That contradicts the cited non-integrability. A datum with one large non-zero shell is smooth and has large ||.||_gamma. So alpha_c >= 1/3 for every Lambda > 1.
- **Upper bound.** For a in ((1-delta)/2, 1/2] every alpha in [a,1/2] is in the range of the gap claim, so alpha_c <= (1-delta)/2 < 1/2. This input is needed only for the strict inequality at every Lambda, not for the limit.
- **Limit.** For each alpha_1 in (1/3,1/2] and 1 < Lambda < Lambda(alpha_1), alpha_1 is admissible, so 1/3 <= alpha_c(Lambda) <= alpha_1. As alpha_1 is arbitrary, the limit is 1/3.
- **Consistency of the "Meaning" paragraph with the input files.** The condition 4 alpha - 1 > log 2/(2 log Lambda) at alpha = 1/3 is Lambda > 2^{3/2}, as stated there. The balance exponent 1/3 for the constant-flux state is right.

## Weakest point

The route is only as strong as its inputs. The lower bound rests entirely on the cited theorem, and the limit rests on the block-decay claim through the thin-shell claim. The deduction itself has no gap.

## Open requests

None that are needed. Optional: say in the lower bound that one pair (nu, N_0) suffices, so that the change of constants in the cited model is visibly harmless.
