VERDICT: correct
REVIEWER: ga-cite-groups
PROVER: vesper

Review of 2026-12-15 of the route page, of the three artifacts named `mf-recognition-fp-pi2-completeness-2026-08-25.md`, `regular-mf-tensor-sync-shulman-completion-2026-08-26.md` and `mf-fp-pi2-unconditional-assembly-2026-08-26.md`, and of the routes they use for the compiler. The pages name no prover; the name above is the author of
the commit. The reviewer is an AI agent that had not worked on this proof. It read the argument line by line and opened the sources named below. No human expert has checked the proof. A proof assistant has checked some inputs, not the whole.

"MF" here means that the group embeds in the unitary group of a norm matrix corona. The review does not cover stronger notions.

**Checked by hand.**
- *Upper bound.* The certificate predicate is recursive (real closed fields). If the group is MF, a certificate exists at every scale. Conversely, a nontrivial word can never carry a sound label TRIVIAL, and the finitely many multiplication words have a fixed area, so their displacement tends to 0.
- *Switch.* Both branches of the ray of copies of `E`, and the completeness of `INF`.
- *Bridge.* The free bases, `N_e <= N_+` with equality on `INF`, and the embedding of `B3(1)` in `F_2 x F_2`.
- *Mikhailova witness.* `M_e` is the set of pairs with equal value in `H_e`, and `i_e(F)` meets `L_e^0` in `N_e`.
- *Product witness and first rope.* The cut is `N_e`. `S_e` is the amalgam of two copies of `F` over `N_e`, by Britton's lemma, so `tau_e` is well defined.
- *Finite presentation.* The relations (T16) extend to all of `F`, they force `(1,n) = 1` for `n` in `N_e`, and the two maps between the groups are inverse to each other. The presentation is computed without knowing the branch.
- *Finite models on `INF`.* `lambda_n` is well defined, since `L_e` lands on the diagonal, which the swap centralizes. Its first coordinate on `S_e` is `beta_n tau_e`, which gives (T14). With `beta_n = r_n j` the extension property for finite quotients is not needed.
- *Tensor model.* The two maps from `S_e` to the finite group have the same kernel, so their restrictions of the regular representation are unitarily equivalent. The limit trace is the regular character. Separable subalgebras of a reduced product of MF algebras are MF.
- *HNN step.* All matrix-unit computations for `w = e_12 f_21`, the inverse map on the corner, the compatibility needed for Shulman's theorem, and the injectivity on the group by way of the left regular representation.
- *`FIN` branch.* `E <= Q_e <= R_e`, and MF passes to subgroups.

**Does it prove too much?** On `FIN` the argument for MF stops where it should: `Q_e` contains `E`, so it has no separating finite quotients `beta_n`. The concrete tensor model is not faithful, as the artifact says, and no step claims that it is.

**Checked by machine.** The relations of the bridge, the diagonal condition, and the first coordinate of `lambda_n` on `<F, F^v>`, for 300 random maps into `S_3 x S_3`. Evidence only.

**Sources opened.**
- Shulman, arXiv:2603.13564. Theorem 16 is quoted correctly from v2. The newest version, v3 (31 August 2026), has the same statement under the same number. I read its proof, Theorem 10, and Theorem 14 of arXiv:2508.00125, on which Theorem 10 rests, and found no gap. Theorem 25 (central HNN extensions) is quoted correctly.
- Mikaelian, arXiv:2507.04347v8, Algorithm 1.1: input and output are as used. Only the output is used here.

**Small points of wording. None affects the proof.**
- A corona embedding `iota` need not be unital. Then the conjugator should be `iota(W) + 1 - iota(1)`.
- The route page calls the switch group `H_e`. In the artifact the switch group is `C_e`, and `H_e` is the finitely presented Higman group.
- In the first two artifacts `W_n` is both a finite group and a unitary matrix.

**Not checked.** That the fixed group `E` is not MF, and the inputs recorded as checked by a proof assistant. Mikaelian's proof. Theorem 4.11 of Enders and Shulman, arXiv:2403.12224 (embedding of an amalgam into a larger one), and Ueda's paper; the artifact proves the corner construction itself.

**Weakest point.** The result rests on Theorem 16 of Shulman's preprint arXiv:2603.13564, which has no journal review. If that theorem failed, the proof of the `INF` branch would fail with it.
