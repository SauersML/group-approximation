---
rg: 2
id: artin-word-problem-via-openai
kind: route
title: "OpenAI: the parabolic subgroups of an Artin group are stabilizers in a computable category, which solves the word problem"
target: every-artin-group-has-solvable-word-problem
requires: []
---

**By citation.** OpenAI, [*Parabolic Intersections in Artin Groups*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Parabolic-intersections-in-Artin-groups-September-23-2026/paper.pdf), 23 September 2026, Corollary 1.3, proved in Section 8.3.

**The theorem in the source.** Corollary 1.3: "There is an algorithm which, given a finite Coxeter matrix `M`, a subset `X ⊆ S`, and words `u, v` in the standard generators of `A_M` and their inverses, decides whether the element represented by `v` belongs to `u A_X u^{-1}`. In particular, the word problem is decidable for every finite-rank Artin group."

**Why this is the target.** The matrix is part of the input and every label may be finite or infinite. So this is the target, with one algorithm for all matrices at once.

**Idea, as the paper gives it.** The Artin group acts on complexes of projective modules over a finite-dimensional algebra built from the matrix and the subset `X`. An element `w` lies in the standard parabolic subgroup `A_X` exactly when the complex `B_w P` is equivalent to the projective `P` that belongs to `X` (formula (8.1) there). With coefficients in a cyclotomic field this is a finite computation: tensor the complexes and cancel invertible entries. For `X = ∅` it decides whether `w = 1`.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the intersection theorem of the same paper, the parabolic closure and the statements on acylindrical hyperbolicity ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/254.md), statement file `ArtinParabolicIntersections.lean`). We did not run it. The scope page does not list Corollary 1.3, so the algorithm itself has no formal proof that we know of.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of Corollary 1.3 and its proof in Section 8.3 were read. Sections 2 to 8.2, on which that proof rests, were not read here.
