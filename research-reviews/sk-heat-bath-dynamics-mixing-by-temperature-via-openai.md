VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

I compared both pages with the introductions of the five papers they cite (cutoff, spectral gap, critical mixing, and the two on `β > 1`) and with the Lean page 227.

1. Title: right. It has the zero field, the dynamics and the two regimes; the time is that of the clocks of rate one, as in the papers.
2. Statement: the normalization is that of the papers (variance `β^2/n`, weight `exp(x^T J x / 2)`, one clock of rate one per spin, total variation). Cutoff at `log n / (2 λ(β))`, the gap for `0 < β < 1`, the exponent `2/3` at `β = 1`, and the two exponents for `β > 1` (1/10000 and 1/40000000) agree with the theorems. The factor `n` for single updates is in the papers for the first two items.
3. Credits: Wang, Boban, Li and Oveis Gharan, and Sellke are right. The paper on `β = 1` calls the upper bounds its contribution and gives the strong lower bound to a companion, *Critical slowing down in the Sherrington-Kirkpatrick model*, which the page does not name (repair 10).
4. Consequences: none beyond the papers.
5. What it leaves open: both sentences are in the papers.
6. Lean: the paragraph says less than the theorems in the right places (cutoff only for `β < 1/2`, a weak upper bound at `β = 1`), and that is what the Lean page says.

Not checked: the proofs, and the companion on slowing down beyond its abstract and its use in the other paper.
Repairs asked for: numbers 10, 11; none is necessary.
Weakest point: five papers under one route, of which the route links one.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
