# Second reading: out-ct-z-is-c2

*Second reading by an AI agent that had no part in the claim, 17 December 2026. No human expert has read the claim or this record. "First" and "priority" mean only that the searches listed here found no earlier answer.*

**Proof: YES. Priority: FIRST (public since 18 September 2026), with an independent later proof by A. Henriksson of 7 December 2026.** 17 December 2026.

## The question

S. Kohl, Kourovka Notebook, 17th issue (2010), Problem 17.57:

> Is Out(CT(Z)) = ⟨σ ↦ σ^(n ↦ −n−1)⟩ ≅ C_2?

Read in the version of the Notebook of December 2026 ([arXiv:1401.0300](https://arxiv.org/abs/1401.0300)), where it has no answer yet. The claim answers it completely, with yes.

## What was checked

- Every automorphism is conjugation by a homeomorphism (Rubin's theorem is enough), and this homeomorphism preserves Z, because exactly the integers have nontrivial germ groups.
- The orbits: the nonnegative and the negative integers are permuted, so after composing with n ↦ −n−1 one may assume that each is preserved.
- The recursion Φ(bk + e) = β(k)Φ(k) + α(k) with periodic coefficients, for b = 2 and b = 3. The needed extension of a canonical map between residue classes to an element of CT(Z) takes only two class transpositions through a third class.
- So the generating function is 2-regular and 3-regular, hence Mahler for 2 and 3, hence rational (Adamczewski–Bell, [arXiv:1303.2019](https://arxiv.org/abs/1303.2019)).
- From rational with integer values to quasi-polynomial (Kronecker), then affine on some residue class by counting, then affine on all residue classes of a partition.
- The conjugating map is then a residue-class-wise affine permutation that preserves N_0, so it lies in CT(Z) by the answer to Problem 17.59, which is a separate claim in this repository.

## What was not checked

The theorems of Rubin and of Adamczewski–Bell are quoted. The machine-checked proof of 17.59 was not run again.

## Search and priority

- A. Henriksson, *The outer automorphism group of Kohl's class transposition group has order two: an answer to Kourovka Notebook Problem 17.57*, [Zenodo 24911186](https://zenodo.org/records/24911186), 7 December 2026, marked by its author as a first, AI-generated draft. It has the same answer and the same main steps (Rubin; 2- and 3-regular sequences; Adamczewski–Bell). It is 80 days later than the first public version here. It deserves a mention next to the claim.
- M. V. Neshchadim and S. M. Neshchadim, Mat. Trudy 28 (2025), no. 3, 50–62 ([DOI 10.25205/1560-750X-2025-28-3-50-62](https://doi.org/10.25205/1560-750X-2025-28-3-50-62)): describes Kohl's automorphism, does not compute Out.
- Recent papers on class transpositions contain nothing on 17.57: [arXiv:2604.12553](https://arxiv.org/abs/2604.12553), [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), [arXiv:2610.04274](https://arxiv.org/abs/2610.04274), [arXiv:2610.01793](https://arxiv.org/abs/2610.01793).
