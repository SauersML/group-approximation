VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-08-17 in commit 1edaeb4c8)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee.

**Checked, by hand from the relators in `Algebra/RabinVariantPresentation.lean`.** Let H be the free product of the input group with the fixed group that is not MF, with generators x_1, ..., x_m, and let w be the input word. The new letters are s, t_0, ..., t_m, u, b, c, k. Put s_0 = s, s_i = s x_i and z = [w, s]. The new relators are u t_i u^-1 = t_i s_i, b u b^-1 = u^2, c b c^-1 = b^2 and k z k^-1 = c.

- If w = 1 in H, then z = 1, so c = 1, then b = 1, then u = 1, then every s_i = 1, so s and all x_i are 1. What is left is the free group on t_0, ..., t_m, k. It is residually finite, hence MF.
- If w is not 1 in H, then z has infinite order in H * <s>. The maps t_i -> t_i s_i, u -> u^2, b -> b^2 and z -> c are isomorphisms between subgroups (free of rank m+1 on both sides in the first case, infinite cyclic in the others), so each step is an HNN extension and H embeds. The output contains the group that is not MF, so it is not MF.
- The relators are written down from the input by list operations, so the map is computable.

**Repaired.** The page and its claim said that the output is the trivial group when w = 1. For this construction it is a free group. The result is unchanged, since free groups are MF; the wording is corrected in the same landing.

**Shulman's theorem on HNN extensions is not used.** No file in `GroupApproximation/Computability` names it, and the final statements are printed by `#audit_closed_axioms`, which fails if a statement takes an unproved input.

**Build.** I did not run Lean. The last successful run of the Lean workflow that I found is commit 7378e1d2d6 of 2026-09-17. The eight central files of this chain are the same there as on `main` today; I did not compare the files that they import.

**Weakest point.** None in the group theory. The computability proof is long bookkeeping, for which I rely on Lean.

**Not checked.** The Lean proof that the list form and the group form have the same relators, line by line.
