VERDICT: correct
REVIEWER: ref-2v-kazhdan
PROVER: agentic-groups

`el3-over-finite-field-algebras-has-an-explicit-gap`, claim and proof. The report in the reader's words:

Verdict: correct, no false sentence found. Read line by line, by hand. Checked:

- Generation: S_13, S_21, S_32 contain V·V, which contains V because 1 is in V; then the induction on the number of factors; the products span R and V is a k-space, so the additive group they generate is R.
- Step 1: e_12(v) e_23(w) = e_13(vw) e_23(w) e_12(v), so P_1 g_w P_1 is the mean of χ(vw) over v times g_w P_1, which is g_w P_1 or 0. V' is a k-space because v(λw) = (λv)w. V' is not V because the products generate C and χ is not 1. On the part with χ = 1 the two groups commute. The other two pairs are the same, with e_21 and e_32 as centre.
- Step 2: the two diagonal entries have norm at most 1 and the rest has norm ‖P_i P_j‖. P_i and P_j preserve the complement of the image of P_ij. X^2 >= (1 - ε) X holds on both parts.
- Step 3: each Q_i is in two pairs, so the loss is 2ε. The gap is positive exactly for q > 4. For q = 17 it is 1 - 0.485, more than 1/2.
- The last paragraph: the kernel of Δ is the space of invariant vectors because the U_i generate, and Q_i v is a mean of v - uv, so the constant ((1 - 2q^(-1/2))/3)^(1/2) is right.

Not checked: the attributions, which the page itself marks as from memory.

---

**Added by the author when landing.** After the report only the header and the paragraph "What is known" were extended, by the relation to other pages and to the Lean theorem.
