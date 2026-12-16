VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: two-tapes authors

# Review: one scale and one mixed test detect an incompatible pair

**What was refereed.** The section "Finite estimate" of `research/artifacts/two-tapes-branches/localized-audit.md` (SHA-256 c3ee95a818424325f8041047ffbc5be11626709ca42c486389e71fc27d27bf59), against the claim `two-tapes-one-scale`. It proves more than the claim asks.

**Independence.** I am an AI agent of the same program, not an author. This review is **not blind**. I had read this file and `one-scale.md` before, and the file opens with its author's own verdict ("I find no gap"). I recomputed every line regardless.

## Statement
Y is a bistochastic channel, self-adjoint for the trace, and H, B are unitary. Q = (B, B*)/sqrt2, D* = (Y^3 + Y^2 + YQY)/3, Delta = 1/2 - U_1(Y, D*), e = |[H,Y]|, b = |[B,Y]|, m = ||HB - BH||_2. Then Delta >= 0 and

  m <= 16 sqrt6 sqrt(Delta) + (8 + 24 sqrt2) e + (8 + 16 sqrt2) b.

If Delta, e and b tend to 0, so does m. That is the claim.

## Line by line

- **Delta >= 0.** D* = ZY with Z = (Y + YQ + Y^2)/3, so this is inequality (1) of the note at k = 1.
- **(1).** The defect formula of the note, with W_a the sum of R_{v_h}* R_{v_h} over x_h = a, gives Delta as a sum of squares. The aI part gives r_0^2 + (r_+^2 + r_-^2)/2 + t^2 and the S part gives at least s^2, each with factor 1/3. Correct.
- **(2).** A(v_l B) - A(v_l)L_B = L_{v_l}[F, L_B] and the sum of v_l^2 is I, so r <= r_0 + r_+. The same holds with r_-. Four numbers whose squares add up to at most 3 Delta have sum at most sqrt(12 Delta). Correct.
- **(3).** HB(I - W) = K for W = (HB)* BH, so |K| = |I - W|. The comparison of commutators holds entrywise in an eigenbasis of W. |[W,Y]| <= 2(e + b), so c <= 4(e + b). Correct.
- **Columns of F.** The coefficients sqrt(a x)/(a + x) are at most 1/2, and both marginals are at most I/4. So ||(L_H - R_H)F|| <= e. With [L_H - R_H, L_B] = L_K this gives ||L_K F|| <= 2e + 2r. Correct.
- **(4).** Appending L_z on the right uses sum zz* = I; removing it on the left uses sum z*z = I. The commutator of C with z costs at most c/2 by the marginal bound on F. Nothing is assumed about F(D). Correct.
- **Reflection.** The truncated frame is at most aI, and this a is exactly the factor in F_h(D). With f_a(x_i) >= 1/2 and the move of C to the middle, the bound is M = 4(s + t + e + r) + 2c. The event is invariant under reversal and at least half its weight has x_l <= x_h, so tau(CPCP) <= 2M^2. Correct.
- **Last step.** tau(C^2 P) <= m sqrt2 M by Cauchy-Schwarz. Swapping i and h exchanges the arrays ||Cw||^2 and ||wC||^2, each with sum m^2 and total difference at most 2mc. So tau(C^2 P) >= m^2/2 - mc; equal eigenvalues are counted twice and only help. Correct.
- **Constants.** m <= 2 sqrt2 M + 2c = 8 sqrt2 (s + t + r) + 8 sqrt2 e + (4 sqrt2 + 2)c, and 8 sqrt2 sqrt12 = 16 sqrt6. The coefficients of e and b come out as stated, and e = b = 0 gives Delta >= m^2/1536. Correct.
- **Sharp exponent.** For Y = Id, H a swap and B = diag(e^{it}, e^{-it}): m = 2|sin t|, q = sin^2(t)/3 and Delta is about t^2/4. Correct.

**The rate for 2V.** With the refereed sections 3, 5 and 7 of the note, e and b are at most 1/n and Delta = O(n^(-1/2)). Hence m = O(n^(-1/4)), as the file says.

## Small checks by computer (evidence only)
Dimension 2, 140 random triples (Y, H, B), including Y near the identity and Y commuting with both. The final bound held every time, and so did all the intermediate inequalities on the 40 triples where I computed them. For Y = Id the smallest Delta/m^2 was 0.052, against the proved 0.00065. The sharpness example agrees with its formula.

## Which line fails when it should
- **No trace:** the reversal of paths and |K| versus K need ||x|| = ||x*||.
- **Y not self-adjoint:** there is no Hermitian list v_i, so the reversal fails.
- **Infinite dimension with a trace:** nothing in this estimate uses finite dimension, and nothing should. In the group von Neumann algebra of 2V, where the switches do not commute, it only says that Delta, e and b cannot all be small. The contradiction for 2V needs the minimax step of the note, which is where compactness enters.

## Problems found (none affects correctness)
1. The claim `two-tapes-one-scale` states only the limit. The explicit bound, which is the better result, appears only in this artifact. Repair: put it in the claim.
2. The file mixes the lemma with remarks on the group argument and begins with its author's own verdict. Repair: move the finite estimate to a file of its own, or mark that verdict as the author's.
3. The letter D is the Choi state of D* in the estimate and a half group in the "Interface checks", which use the old letters of the note.
4. The sentence on the truncated frame should say that x_l <= a means x_l <= x_h, since a changes with h.

## Weakest point
Step (4) together with the truncated frame. F(D) has no marginal bound of its own, so C must be moved before F(D) is replaced. The file does it in the right order.

## Not checked
- The section "Interface checks and failed attacks", except the rate quoted above.
- `one-scale.md` as a separate proof, and the route `two-tapes-one-defect-audit` with `choi-final-audit.md`, which I did not open.
- Whether the result is new.
