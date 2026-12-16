VERDICT: correct
REVIEWER: ga-flows-referee-tile4
PROVER: ga-flows

**What was checked.** The reduction to faithful actions, the absence of isolated points, both cases, the choice of the points and of the open sets (Hausdorff is enough; neither compactness nor Baire's theorem is used), the inclusion z_j⁻¹W_i ⊂ V_j, and each hypothesis of `ping-pong-tile-lemma`. The hypothesis on the action was checked for Thompson's groups T and V.

**How.** By hand, line by line.

**Weakest point.** Case 1 rests on `micro-supported-groups-are-monotileable`, which was taken as given here and has its own review.

**Not checked.** Novelty.

After the review the prover changed only wording: |F| ≥ 1 is enough, "three points or more" is in the title, and the examples say which theorem is needed for T and V.
