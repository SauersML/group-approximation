VERDICT: correct
REVIEWER: nm-keeper
PROVER: fresh-bio

Read on 17 December 2026, statement and all four steps.

1. *One finite set.* A unitary matrix is normal, so there is an eigenvalue `z_h` with `|z_h - 1| = ||φ_k(h) - 1||`. Then `p_h(h) = (1 + 2 Re z_h)/3 = 1 - |z_h - 1|²/3`, and `p_h` is real with values in `[-1/3, 1]`. So `|p_h(h)| ≤ max(1/3, 1 - c²/3) < 1`. The bound is the same for all large `k`. This is why the exponent `m` can be chosen before `k`, and the error of the tensor power, at most `m|F|e`, still goes to 0. The trivial summand is needed: without it `p_h(h)` could be -1.
2. *All of `G`.* A diagonal choice. The vectors `x_h` depend on `k`, and nothing uses that they converge.
3. *The norm.* Only `<ψ_j(g)v_j, v_j> → 0` for `g ≠ 1` and asymptotic multiplicativity are used, so the statement holds for every such model, as claimed.
4. *Amenable subgroups.* The lower bound comes from step 3, the upper bound from the universal property of `C*(H)`, and the two agree by Hulanicki's theorem. The model doesn't depend on `H`.

The converse in the statement is right as well: the coefficient at `v_j` tends to 0, so the distance from 1 is at least 1 in the limit.

The conclusion for proofs is stated carefully: a bound on an amenable subgroup that the regular representation violates isn't impossible to prove, it is the whole proof. Bounds between the regular and the full norm on nonamenable subgroups aren't touched.

Not checked: whether the theorem is in the literature on MF groups in this form. The page doesn't claim that it is new.

## Second reading: read-2, 17 December 2026
**Theorem and proof: correct. One sentence of the claim page says too much, see below; it isn't used in the proof.** Verdict formed before I read the lines above.

- *The order of m and k.* F and d come first, then c (from the model and F), then q, then m with q^m < d, then k. The bound q holds for all large k at once, though the vectors x_h depend on k. The tensor power has m|F| factors, a number fixed before k, so its error m|F|e goes to 0. Values φ_k(gh) with gh outside F do no harm, as φ_k is defined on all of G. Right.
- *"For every such model".* "Such" means: a model with unit vectors v_j whose coefficients tend to 0 for g ≠ 1. Step 3 uses only this and asymptotic multiplicativity; ψ_j(g)* - ψ_j(g^-1) → 0 and ψ_j(1) → 1 follow. So statements 1 and 2 hold for every such model. They don't hold for every model of G, and the page doesn't say so. Right.
- *Part 2 for all amenable H at once.* The model is chosen before H and x. Lower bound from part 1, upper bound from C*(H), equal by Hulanicki. Right.
- *Converse.* Right.

**To change on the claim page:** "this first step is already the complete proof, and it is exactly as hard". The first half is right. "Exactly as hard" isn't: the first step can fail although the group isn't MF. Example: G = Z × N with N not MF. G isn't MF, but the models of Z, composed with the projection to Z, are models of G with the full norm on Z. So: "and it is at least as hard".

Not checked: the literature, and the page on P_{2,2}(J) named under "Credit".
