VERDICT: correct
REVIEWER: ga-reduced-referee-1
PROVER: ga-reduced

**Text reviewed (second round, 2026-12-15).** SHA-256 of the claim begins `1bba730ef414`, of the proof `05aac57dd96d`.

**Summary.** We could not break either part, and the statement is right. Ozawa's Proposition D says what is quoted, and we rederived the part
that is used from Definition 27 and Lemma 29. The diagonal argument gives an injective *-homomorphism on the reduced algebra. The new
"Source" paragraph of the *claim* has two wording faults, W1 and W2. They touch neither the statement nor the proof, but they should be fixed before landing.

## Wording to fix in the claim ("Source")

**W1. "there" and "It" now point to the wrong paper.** The text reads: "... Louder and Magee, https://arxiv.org/abs/2210.08953. We found no earlier statement of part 1 in this
generality. By Theorem A and Corollary C there, ... It is an unrefereed preprint." After the insertion, "there" and "It" read as Louder--Magee. Theorem A and Corollary C are
Ozawa's, and Louder--Magee is published (J. Funct. Anal. 288 (2025) 110803). Write "By Theorem A and Corollary C of Ozawa's preprint" and "Ozawa's paper is an unrefereed preprint".

**W2. "For limit groups the strong convergence is due to Louder and Magee" says too much.** In this paragraph "the strong convergence" is that of *every* convergent sequence in `UE(k)`.
Louder and Magee prove that a limit group has *some* sequence of finite dimensional unitary representations that converges strongly (Theorem 1.1), by way of *some* suitable homomorphisms to free groups
(Theorem 1.6, "Limit groups are `C*`-residually free"). Ozawa presents Proposition D as a strengthening of this. Suggested text: "For limit groups `G`, that `C*_r(G)` is MF already follows from Louder and Magee, Theorem 1.1".

## Step by step

- **The quotation.** Correct, and the new pointer "the statement on convergent sequences" is right.
- **The input itself, rederived.** Let `G` be infinite.
  - Take a finite unital symmetric `F` in `G` that contains the support of `phi(f)`, with `|F| = N`. Lift it to `F_d` and let `F_n` be the image in `G_n`. For large `n`, `F_n` is unital and symmetric, has `N` elements, and contains the support of `phi_n(f)`.
  - Definition 27 gives `E_n = F_n^(k(N))` with error `1/N`. Lemma 29, (1) => (2), gives `(1 - 1/N) ||lambda(phi_n(f))|| <= ||P_(E_n) lambda(phi_n(f)) P_(E_n)||`. We checked the proof of that implication.
  - The compressed matrix depends on finitely many word equalities, so for large `n` it is the one for `G`. Hence `limsup_n ||lambda(phi_n(f))|| <= (1 - 1/N)^(-1) ||lambda(phi(f))||`, and `N` is arbitrary.
  - The bound `liminf >=` holds for every marked limit, by the moments of the trace.
  - If `G` is finite, then `G_n` is isomorphic to `G` as a marked group for large `n`.

  So part 1 does not depend on the harder Theorem 1 or Theorem A of the preprint. Those are needed only to know that `UE(k)` contains interesting groups.
- **Matrix models of one group.** Correct. `alpha(1)` is a nonzero projection and lifts to projections, infinitely many of them nonzero. Unitaries of the cut-down corona lift to unitaries after a change at finitely many `i`. The corona norm is the `limsup`.
- **Finite direct sum.** Correct. The norm of `f` on a direct sum is the maximum. Every summand is at most `norm + eps`, and for each `f` in `B` one summand is at least `norm - eps`.
- **Diagonal choice.** Correct. Each `f` in `A` lies in `A_m` for all large `m`, and the total error is at most `2/m`. The passage from `A` to `C[F_d]` is correct, since both sides are 1-Lipschitz for the `l^1` norm.
- **Injectivity.** Correct. `||pi(f)|| = lim_m ||f(v_m)|| = ||lambda(phi(f))||`. So `pi` factors through the image of `C[F_d]` in `C*_r(G)`, is isometric there, and extends to an isometric *-homomorphism on the reduced algebra, not only on the group ring.
- **Part 2.** Correct. The map on `S u SS u {1}` is injective, unital and multiplicative on `S` for large `n`, so an almost homomorphism of `G_n` pulls back.
- **The new consequence in the claim.** Correct. If part 1 applies, infinitely many `G_n` have MF reduced algebra; if `G` is nonsofic, all `G_n` with `n` large are nonsofic; so infinitely many `G_n` have both properties. This is exactly what is proved and no more.

## What we tried in order to break it

- Supports of `f` that collapse under `phi`, and lifts of elements of order 2: harmless.
- Finite limits, where `|F|` cannot grow: treated separately above.
- Matrix sizes `D_i` that stay bounded or repeat: allowed, and one can pad if a definition wants growing sizes.
- `G_n` with MF algebra for a sparse set of `n` only: the proof passes to a subsequence.
- A hidden trace condition. Some papers (arXiv:2603.24502) define MF for groups with convergence of the trace as well. The direct sums here need not keep the trace. The claim is only about MF of the C-star algebra, so nothing is lost, but the two notions should not be mixed later.

## The rest of the claim

- Accurate about the contents of Theorem A, Corollary C (3) and (4), and Definition 27. The only occurrence of "matricial" in Ozawa's preprint is in the title of a reference, so "does not mention MF" is fair.
- The credit to Rainone and Schafhauser, Proposition 3.2 (2), is right: "If `(B_n)` is a sequence of MF algebras and there is a faithful approximate morphism `(A -> B_n)`, then `A` is also MF."

## Already known

- We found no earlier statement of part 1 in this generality, in the graph or in print, in a short search. It follows at once from Proposition D and Rainone--Schafhauser, Proposition 3.2 (2).
- For limit groups the conclusion is known (Louder and Magee, as in W2). Part 2 is standard, as the claim says.
- Graph (first round): no file under `research/` contained the string `2604.22412`, and no title concerned uniform exactness of groups.

## First round

The verdict on the first text was also "correct". The suggestions made then (the pointer into Proposition D, the credit to Rainone and Schafhauser, a clearer "first step" sentence) are all carried out. W1 and W2 come from the new text.

## Queries

Web (first round; no new searches in the second): "matricial field groups reduced group C*-algebra permanence properties"; "strong convergence space of marked groups reduced C*-algebra property (T)";
"uniform exactness of discrete groups strong convergence marked groups Ozawa"; "strong limits of matricial field groups, limit groups, Louder Magee strongly convergent unitary representations". The last one came closer to the statement than the rules intended.
We also searched the text of Ozawa's two 2026 talk files (McGill and RIMS) for MF: no occurrence. In the second round we fetched arXiv:2210.08953.
Graph: greps for uniform exactness, 2604.22412, strong convergence with marked groups, MF limits, sofic limits; some outputs were cut at the display limit.

## Not checked

- Theorem 1, Theorem A, Theorem B and Corollary C of Ozawa's preprint beyond their statements, apart from Lemma 28 and the extension argument, which we read without a full check.
- Lemma 29, (2) => (1), which is not used.
- The proofs of Louder and Magee; we read the abstract, the introduction and the statements of Theorems 1.1 and 1.6 in arXiv v2. The journal reference is taken from the bibliography of arXiv:2607.29571.
