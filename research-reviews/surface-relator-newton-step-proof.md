VERDICT: correct
REVIEWER: ga-stability-referee-1
PROVER: ga-stability

Reviewer is an agent launched by the prover with the instruction to break the proof. Method: every displayed formula re-derived by hand. The word identities of step 3 (free reduction, g = 3), the derivative formula (random 3x3 unitaries, g = 3, error/e^2 constant) and L = DD* were also checked by a small script; a numerical check supports but does not replace the derivations.

**Checked.**
- Step 1. P X e^{iu} S = W e^{i S^-1 u S} and P' e^{-iu} X^-1 S' = W e^{-i s' u s'^-1}. Every term of E has at least two factors u, so the mixed bound ||E||_2 <= C ||u|| ||u||_2 holds.
- Step 2. DD*w has terms 2w - s s'^-1 w s' s^-1 - s' s^-1 w s s'^-1, which is 2 - Ad h - Ad h^-1 with h = s s'^-1. L = 4g - sum of 4g maps Ad(unitary), so e^{-tL} is a convex combination of such maps and contracts both norms, keeps tr and self-adjointness.
- Step 3. h_A, h_B, h_B^-1 h_A = S^-1 (BA)^-1 S, and recovery of A_i, B_i downward from i = g with S = 1. Word lengths depend on g only. No relation W = 1 is used. The case g = 1 is included.
- Step 4. D(u) = -(w - y_{t_0}); L is self-adjoint and >= k^2/C on trace zero matrices, so ||y_{t_0}||_2 <= h ||w||_2 for C_1 = C_1(g) large. First-order terms cancel to i y_{t_0}. (4.2): the hypothesis gives k^-4 h log(1/h) <= h^(1/2)/(C J^2 log(1/h)). (4.3): ||y_{t_0}|| <= ||w|| and ||F|| <= C(||w||+||u||)^2. ||u|| <= 1, needed for (1.1), follows from the hypothesis.
- Tr arg: determinant 1 along the path, distance to 1 below 1/2, so Tr arg is continuous with values in 2 pi Z and stays 0.
- Step 5. The square root of the hypothesis gives J k^-2 <= C^(-1/2) h^(-1/4)/log(1/h), hence total change <= C' C^(-1/2) h^(3/4) <= h^(1/2); also h^(1/2) <= k^4/C <= k/C, so the gap stays >= k/2 at every step. Growth of ||W-1|| per step is at most C'h^(3/2)/(C J^2) + 16h^2 <= h/J, because J h <= h^(3/4). Final error (h^(1/2)/2)^J h.
- Constants: none depends on d. d = 1 is trivial (W = 1, no nonzero trace zero x).

**Imprecise but correct.**
- The constant C of the claim must be chosen last, larger than all constants of steps 1-4 (and than C_1). The text uses this without saying it.
- ||u||_2 for a tuple is not defined (max or l^2 sum; equivalent up to C(g)).
- Step 4 assumes gap k/2 while (3.1) is written for gap k; this only changes C.

**Weakest point.** The chain of absorptions in step 5 (J^2, k^-4 and logarithms against h^(1/2)). I redid each and there is a spare power h^(1/4) or more in the total change and in the operator-norm growth; (4.2) is the tight one, and there the factor 1/(J^2 log(1/h)) and the large C give the 1/2.

Note by the prover: after this review only wording was changed, following the minor points listed by the reviewers (stated conventions, renamed letters, "e <= 1", "for u-almost all n", 0.96 for 0.98). No step of the argument was changed.
