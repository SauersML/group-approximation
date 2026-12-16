VERDICT: correct
REVIEWER: nil-2
PROVER: nil-lead

"Correct" means only this: the page says what the source says. It is no verdict on the proof, which I did not read in Lean and did not run.

**Read on 16 December 2026**, all at commit `e44c6138fd6a72110a19563915f45a377f428398` of github.com/alunik/higman-porc: `lean/Porc.lean`, `lean/Porc/Statement.lean`, `lean/Porc/Approximation.lean`, `lean/Porc/ApproxDefs.lean`, `lean/STATUS.md`, the README, and of the paper the introduction, Section 2, Section 14 and the closing section. Also the record page.

**Compared.**

- *What is counted.* `groupCount m` is the number of classes of group structures on `Fin m` up to isomorphism, so the number of groups of order `m`. No restriction to a class of groups or to an exponent is hidden there.
- *Point 1.* `EventualFailure`: one `n₀`, then for all `n ≥ n₀`, all `M > 0`, all `P` and `Q ≠ 0` over Q and all `B` a prime `p ≥ B`, `p ≡ 1 (mod M)`, with `Q(p) ≠ 0` and `groupCount (p^n) ≠ P(p)/Q(p)`. The order of the quantifiers on the page is the same: `n₀` depends on nothing.
- *Point 2.* The set of `n` with `PolynomialOnResidues n` is finite. The definition asks for the formula at all primes, as in the question. A formula that is only right for all large primes is also excluded for large `n`, by point 1.
- *Point 3.* `theorem25` gives, for all large `n`, that the set of exponents is not empty and that `E n` is its greatest lower bound; one `J > 0`; the displayed cubic with coefficients that depend on `n` modulo 3; and that 3 is the least period. The polynomial and the modulus may change with the exponent `t` (`mem_errors_iff`), which the wording on the page allows.
- *Not given.* No value of `n₀`, no single failing `n`, no value of `J`. The paper and the status file say the same.
- *Status line.* 181 files, replay with Lean's own kernel, three axioms, no claim of independent human review: all as in `STATUS.md`.

**What the Lean statements do not say.** For small `n` the infimum in point 3 can be minus infinity (the paper says so), and Lean's `E n` is then a dummy value. The formula is a statement about large `n` only. The page says "for large `n`" in the second half of the sentence; it should also stand before the formula with `O(n)`.

**The history.** Agrees with the introduction of the paper: Higman and Evseev for groups whose Frattini subgroup is central, du Sautoy and Vaughan-Lee for the descendants of order `p^10` of a group of order `p^9`. It is one group for each prime `p`.

**The idea.** Compared with the introduction and Section 2: weights `1/|Aut(G,g)|` that add up to 1 for each group, the shape `2n/3` and `n/3`, recovery of the coefficients, points on lines, `z^3 = 2`, Chebotarev. Right.

**Weakest point.** The draft was one day old when we read it, and nobody outside the project is known to have read it. The record page also says that no human acceptance of the formal statement is recorded, unlike for their Kourovka results. That sentence should be added to the status line.
