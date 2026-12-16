VERDICT: correct
REVIEWER: stability-referee-n10-b
PROVER: ga-stability

Status of this review: one independent AI reader, asked to break the proof and not told anybody's opinion. The text below condenses the report.

**Checked on paper, every step.** The operators F_j and (1.1), (1.2); self-adjointness of L, the row bound that gives the contraction in operator norm, the gap argument for all mirrors including the ends; (3.1); the exact four-factor formula for the new defect with all signs; the corners j = 0 and j = m, where v_0 = v_{m+1} = 0; the sizes of the errors, which contain no dimension; the bootstrap in section 4. The ends never change because no formula touches them. Nothing degenerates for m = 2.

**Checked numerically** (flow e^{-tL}, small matrices): for m = 2, d = 3 the defect went 2.2e-1, 1.5e-2, 3.2e-6, 3.5e-12, 8e-16; similar for m = 2, d = 5 and m = 3, d = 4; the ends moved by exactly 0. Control without the gap for s = -1: the defect stalls at 1.33e-2, so that hypothesis is needed.

**Slip:** one estimate in section 4 is described as multiplicative and displayed as additive; either form is enough.

**Weakest point.** The loss k^-4 in the error term, which fixes the exponent in the hypothesis. It is correct.
