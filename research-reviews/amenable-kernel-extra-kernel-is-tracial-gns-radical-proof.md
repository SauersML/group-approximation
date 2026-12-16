VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-09-20 in commit 2ce9f15cb)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee, and there is no Lean proof.

**Checked.** Both inclusions of Corollary 3.2: every trace factors through the reduced algebra of `Q`, so the extra kernel lies in every tracial GNS kernel; the canonical trace of that reduced algebra is faithful, so its pullback has exactly this GNS kernel. Also the statement on maps into faithfully traced algebras, with the case in which the pulled-back trace is zero.

**Weakest point.** It is a corollary; everything of substance is in `amenable-kernel-quotient-traces-factor-reduced`.

**Not checked.** Nothing further.
