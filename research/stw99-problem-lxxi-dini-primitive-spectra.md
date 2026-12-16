---
rg: 2
id: stw99-problem-lxxi-dini-primitive-spectra
kind: claim
title: Every Dini space is a primitive ideal space (STW Problem LXXI, Kirchberg-Rordam)
root: true
artifacts:
  - research/artifacts/stw99-structural-cu-cluster-2026-08-30.md
---

**Answered (16 December 2026): yes to both parts**, by `stw99-problem-lxxi-by-open-resolutions`. Every Dini space is the primitive ideal space of a separable nuclear C*-algebra.

- **The answer is Xuyang Peng's, not ours:** *Dini spaces and the range of primitive ideal spaces*, <https://hexagonmath.org/abs/2612.02764v1>, 16 December 2026, Theorem A. By its own account the text is AI-written: GPT-6.3 Astra developed the proofs and wrote the manuscript.
- **The topology:** every Dini space is the image of a locally compact Polish space under a continuous open map, `dini-spaces-are-open-images-of-polish-spaces`. Two AI agents read the proof of this step (four pages, Sections 2.1 to 2.3 of the paper) line by line, by hand, and found no gap.
- **The step to C*-algebras** is Theorem 1.4 of Harnisch and Kirchberg, [arXiv:2401.05917](https://arxiv.org/abs/2401.05917): `harnisch-kirchberg-primitive-space-realization`. It is quoted; we did not check its proof.
- No human expert has checked the answer for us, there is no Lean proof, and the paper is not refereed. We did not look into whether the result is new.
- If a gap is found, this problem goes back to open at once.

**Problem LXXI of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(Kirchberg--Rordam GAFA Question 1.1).  Is every Dini topological
space the primitive ideal space of (1) a separable nuclear
C\*-algebra, (2) a separable C\*-algebra?

## Attempts (before the answer)

* A Dini space is a second countable, locally quasi-compact, sober
  `T_0` space (arXiv:2506.10902, text before Problem LXXI; an earlier
  version of this page gave a wrong definition). Dini-ness is necessary
  for separable algebras; KR realized large classes (spaces built from
  their `O_2`-absorbing bundle machinery).  Two structural remarks
  recorded: by Harnisch and Kirchberg (arXiv:2401.05917) a Dini space
  is the primitive ideal space of a separable nuclear algebra if and
  only if it is that of a separable exact algebra, so a yes to (2)
  gives a yes to (1) as soon as every space that occurs for a separable
  algebra also occurs for a separable exact one — and `O_2 ⊗ K`-fibred realizations
  make (1) plausible without touching classification: the obstruction
  candidates all live in the interplay of infinite descending chains
  of primes with second countability.  This node is
  recorded as a wiring anchor for LXVII/LXIX's wild-ideal-lattice
  frontier; no new attack is claimed.
