VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-08-26 in commit 6ac5b9f58)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee, and there is no Lean proof.

**Checked.** That the graph `L` is closed in the profinite topology of `K`, and why this gives residual finiteness of the central HNN extension; the map to `(C x C) semidirect C_2` that sends the graph to the diagonal and the stable letter to the swap, including the centralizing relations; the inclusion of kernels on `S`; and that the product with finite quotients gives (RPS1) and (RPS2) as they are defined in `positive-rope-profinite-edge-synchronization`.

**Weakest point.** The conclusion depends on the exact form of (RPS1) and (RPS2), which are defined on the other page; I compared them.

**Not checked.** Whether the hypothesis (FCK1) holds in any further example.
