---
rg: 2
id: fpbs-tree-projected-pu-l2-iff-square-root-law-proof
kind: route
title: "Below p_u boundedness on l2 is square summability of the fibre masses, and the power improvement makes the square-root law strict"
target: fpbs-tree-projected-pu-l2-iff-square-root-law
requires:
  - fpbs-normal-coset-fibre-mass-power-improvement
  - fpbs-amenable-wq-normal-pu-is-relative-pc
artifacts:
  - research/artifacts/fpbs-fibre-power-improvement-2026-09-17.md
---

The proof was written on 17 September 2026 in the linked file, Sections 3 and 4. Theorem 3 there is the claim. Its steps:

1. **`||T_p|| <= ||λ_Q(σ_p)||`** for every normal `N` (Lemma 3.1, Schur's test on the blocks between two cosets).
2. **`||T_p||^2 >= sum_q σ_p(q)^2`** for amenable normal `N` (Lemma 3.2, with Foelner sets of `N`).
3. **`σ_p(wu) <= σ_p(w) σ_p(u)`** for reduced words with `|wu| = |w| + |u|` (Lemma 4.1). Every open path to the coset over `wu` passes the coset over `w`, because the generators project to a free basis, its inverses and 1. Then the inequality of van den Berg and Kesten.
4. **For `p < p_u`: `||T_p||` is finite exactly if `σ_p` is in `l2(Q)`** (Lemma 4.2). One direction is step 2. For the other, step 3 makes the sums of `σ_p^2` over spheres decay exponentially, and Haagerup's inequality on the free group bounds `||λ_Q(σ_p)||`. Here
   `p_u = p_c(N;G)` by `fpbs-amenable-wq-normal-pu-is-relative-pc`, so all `σ_p(q)` are finite.
5. **The equivalence and the bound.** `fpbs-normal-coset-fibre-mass-power-improvement` gives `r*(p) <= r*(p') log p' / log p` for `p < p' < p_u`. So an exponent that is at most 2 near `p_u` is below 2 at each smaller parameter, and step 4 applies there. That `p_(2->2) <= p_u` is classical.

Classical inputs: the inequality of van den Berg and Kesten, Haagerup's inequality `||λ(f)|| <= (R+1) ||f||_2` for `f` on the sphere of radius `R`, and `p_(2->2) <= p_u`.

**Reading.** One AI agent that had not written this read the proof line by line on 16 December 2026 and found no gap. Its remarks on the wording are worked in and have not been read again. See the review of this route.
