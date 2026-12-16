---
rg: 2
id: lattice-group-factors-remember-the-group-via-openai
kind: route
title: "OpenAI: finite correspondences between factors of such lattices come from finite-index subgroups, so the group can be recovered"
target: lattice-group-factors-remember-the-group
requires: []
---

**By citation.** OpenAI, [*The arithmetic category and stable recovery of lattice factors*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-arithmetic-category-and-stable-recovery-of-lattice-factors-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.2.

**The theorem in the source.** Theorem 1.2, for `Λ ∈ K`, a countably infinite ICC group `Π`, normalized scalar cocycles `ω, ν` and `t, s > 0`: "`L_ω(Λ)^t ≅ L_ν(Π)^s` if and only if `t = s` and there are an isomorphism `δ : Λ → Π` and a normalized cochain `b : Λ → T` such that `ω(g, h) = b(g) b(h) b(gh)^{-1} ν(δ(g), δ(h))`." It adds that "every factor `L_ω(Λ)` in this class has trivial fundamental group" and that "Every specified isomorphism at unit scale has the form `θ(u_g) = w b(g) v_{δ(g)} w^*` for a unitary `w` in the target."

**Why this is the target.** Take both cocycles trivial. Then `b` is a character. The geometric input, that all finite correspondences come from finite-index subgroups, is Theorem 1.2 of the companion paper, OpenAI, [*Arithmeticity of twisted finite correspondences for lattices over local fields*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmeticity-of-twisted-finite-correspondences-for-lattices-over-local-fields-September-23-2026/paper.pdf), 23 September 2026.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of both theorems, with the definition of the class `K`, in the papers themselves. The proofs were not read here.
