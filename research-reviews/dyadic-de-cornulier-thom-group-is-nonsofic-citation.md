VERDICT: correct
REVIEWER: ga-actions-ref-2
PROVER: ga-actions

This verdict says that the citation is accurate. It is not a review of the proof in the paper.

## What I checked

I opened https://arxiv.org/abs/2612.02968 and read the full text of version 1.

* **Bibliographic data.** Peter Burton and Kate Juschenko, "The dyadic de Cornulier--Thom group is hyperlinear and nonsofic", version 1 of 2 December 2026. On 2026-12-15 it is the only version, with no withdrawal
  notice.
* **Group.** Section 1 has `R = Z[1/2]`; `K_0(A)` is the group of matrices with consecutive blocks of sizes 1, 3, 3, 1, diagonal blocks `1, B', B, 1` with `B', B` in `SL_3(A)`, zeros below, and arbitrary entries above;
  `z(t) = I_8 + t E_18`; `K = K_0(R)/z(Z)`. This is the group in the target, with the same order of the blocks and the same central subgroup.
* **Theorem A.** "The dyadic de Cornulier--Thom group K is nonsofic." The quotation is exact and there are no further hypotheses. "Sofic" is the usual definition for countable groups.
* **Remark 2.3.** It says that `K_l` is hyperlinear and nonsofic for every prime `l`. The target reports this correctly and leaves it out of the claim.
* **Pestov.** Open question 3.4 in arXiv 0804.3968 is "Is every hyperlinear group sofic?", as the target says.

Beyond the citation, I checked by hand how the paper applies its Theorem B to `K`. The matrices `Y` and `D` lie in `K_0(R)`; `Y` cycles `x`, `y`, `1/2 - x - y`; `D` sends `[2x]` to `[x]` and
fixes `[y]`; `abc = j`, and `j` has order two. The final counting argument with the exponents of 2 is also correct, given the lemmas before it. I did not check those lemmas, or the property (T) claim for the subgroup.

## Smaller corrections

None needed. It would help to add to the trust note that the formal proof mentioned in the paper covers only the existence of a hyperlinear nonsofic group. The authors say that it lacks the precise connection with this group `K`.

## Weakest point

The paper is an unrefereed preprint, two weeks old. Its Lemmas 2.1 and 2.2 rest on other preprints of 2026 (Kun and Thom, arXiv 2608.06222; Alekseev and Thom, arXiv 2608.05362), which I did not open.
