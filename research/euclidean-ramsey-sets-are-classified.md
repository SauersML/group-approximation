---
rg: 2
id: euclidean-ramsey-sets-are-classified
kind: claim
title: "A finite set of at least two points is Euclidean Ramsey exactly when a certain system of linear equations for a matrix over F tensor F has a solution, where F is the field of its coordinates in its affine span; every nonempty subset of a finite transitive set is Ramsey (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A classification of finite Euclidean Ramsey configurations*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 7.2.

**Statement.** A finite set `A` in a Euclidean space is Ramsey if for every number of colours `r` there is a dimension `N` such that every colouring of `R^N` with `r` colours has a congruent copy of `A` in one colour. Let `A = {a_1, ..., a_s}`, `s >= 2`, span `R^d` affinely. Let `F` be the field generated over `Q` by the coordinates of the `a_i`, let `p_i` be the
column with entries 1 and the coordinates of `a_i`, numbered from 0 to `d`, and let `m : F ⊗_Q F -> F` be the multiplication. Then `A` is Ramsey if and only if there is a `(d+1) x (d+1)` matrix `P` over `F ⊗_Q F` with `(p_i ⊗ 1)^T P (1 ⊗ p_i) = 0` for all `i` and `m(P_{αβ}) = δ_{αβ}` for `1 <= α, β <= d`.

Corollary 7.2: every nonempty subset of a finite transitive set is Ramsey; a finite set is transitive if its isometries permute its points transitively.

**The question it answers.** The classification problem for Euclidean Ramsey sets of Erdős, Graham, Montgomery, Rothschild, Spencer and Straus. Every Ramsey set lies on a sphere, as they showed. The converse was refuted by Pálvölgyi with seven points on a circle; the paper reports this, and also that Pálvölgyi's note announces a proof for transitive sets.

**What it gives us.** For finite groups: let `G` be a finite group, `π : G -> O(d)` a homomorphism and `v` a vector. The orbit of `v` is a transitive set, so for every `r` there is an `N` such that each colouring of `R^N` with `r` colours has an isometric copy of the whole orbit in one colour. Before, this was known when some soluble group of
symmetries is transitive on the points (Kříž), for the vertices of regular polytopes (Cantwell), and when the points of the orbit are affinely independent (Frankl and Rödl), among other cases.

**What it leaves open.** Bounds for `N`. A procedure for coordinates that are known only approximately; the criterion uses the exact relations between them.
