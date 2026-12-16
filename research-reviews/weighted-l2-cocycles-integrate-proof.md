VERDICT: correct
REVIEWER: flow-theorem-referee
PROVER: op-invsub

A fresh referee, asked to break the proof and not told any opinion, re-derived every step by hand and found no mathematical error.

**Step 1 (skew-adjointness gives automorphisms).** Checked: `h_+` is the metric projection onto the positive cone, the limit argument for `tau(D(h) h_-) = 0`, positivity of the resolvent for both signs of `eps`, the 2 x 2 amplification, and multiplicativity from Kadison-Schwarz with equal traces. Attempted counterexamples (`d/dx` on an interval, and on two intervals glued through constants) agree with the claim.

**Step 2 (the derivation).** Checked: `D` is well defined and *-preserving, formula (1), the cancellation when a removed block has equal neighbours, `R = -I^*`, `tau D = 0`, in general and in the cases `r = 0, 1, 2` with equal and different letters, `g = e`, and the letter `e`.

**Step 3 (Nelson).** Checked: the counting of preimages, the three bounds, the commutator estimate, and each hypothesis of Reed-Simon X.37, including the core.

**Step 4** and the free-sum bound: checked.

**Repairs asked for and made.** The derivative is in the 2-norm; faithful normal tracial state and closure of `D` in the statement; symmetric generating set and one `eps`; "non-inner" finitely supported cocycles; why self-adjoint approximants exist; the factor `i` in `B`; a short proof of the free-sum bound is now included.

**Not checked.** Reed-Simon X.37 was quoted from memory by the referee. An optional script of the referee ran over time and gave no result; nothing relies on it. Novelty was not assessed.

**Weakest point.** Everything analytic rests on Nelson's theorem, so on the exact cancellation `b_i = 0` for equal neighbours and on `R = -I^*`.
