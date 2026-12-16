---
rg: 2
id: artin-parabolics-intersect-in-parabolics-via-openai
kind: route
title: "OpenAI: the intersection of any two parabolic subgroups of an Artin group of finite rank is parabolic"
target: artin-parabolics-intersect-in-parabolics
requires: []
---

**By citation.** OpenAI, [*Parabolic Intersections in Artin Groups*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Parabolic-intersections-in-Artin-groups-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollaries 1.2 and 1.4.

**The theorem in the source.** Theorem 1.1: "For every Coxeter matrix `M` on a finite set `S`, subsets `X, Y ⊆ S`, and `g, h ∈ A_M`, there are `Z ⊆ S` and `k ∈ A_M` such that `g A_X g^{-1} ∩ h A_Y h^{-1} = k A_Z k^{-1}`." Corollary 1.2 is part 2 of the target, and Corollary 1.4 is part 3.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the intersection theorem, the parabolic closure and part 3 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/254.md), statement file `ArtinParabolicIntersections.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
