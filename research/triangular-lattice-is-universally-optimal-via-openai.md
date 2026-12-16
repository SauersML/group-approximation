---
rg: 2
id: triangular-lattice-is-universally-optimal-via-openai
kind: route
title: "OpenAI: universal optimality of the triangular lattice, and triangular minimality for the planar Coulomb energy"
target: triangular-lattice-is-universally-optimal
requires: []
---

**By citation.** OpenAI, [*Universal optimality of the triangular lattice*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Universal-optimality-of-the-triangular-lattice-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 (in part): "For every locally finite configuration `C ⊂ R^2` of centered disk density one, the following equality and inequality hold in the extended nonnegative reals: `E_g(C) ≥ Σ_{a∈A∖{0}} g(|a|^2) = E_g(A)`." Here `A` is the triangular lattice of covolume one.

**The second paper.** The second paper is OpenAI, [*Triangular minimality for planar Coulomb renormalized energy*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Triangular-minimality-for-planar-Coulomb-renormalized-energy-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1. Its Corollary 1.3 gives the linear term of the least logarithmic energy of `n` points on the two-sphere.

**A second proof.** OpenAI, [*An atomic certificate for triangular-lattice universal optimality*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf), 26 September 2026, Theorem 1.1 (Universal energy minimum): "For every smooth nonnegative completely monotone function `g` on `(0, ∞)` and every locally finite planar set `C` of centered disk density one, `E_g(C) ≥ Σ_{a∈A∖{0}} g(|a|^2) = E_g(A)`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem, on a page that belongs to the paper with the second proof ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/090.md), statement file `TriangularEnergy.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The same for the other two papers.
