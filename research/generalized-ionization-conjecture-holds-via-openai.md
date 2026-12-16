---
rg: 2
id: generalized-ionization-conjecture-holds-via-openai
kind: route
title: "OpenAI: generalized ionization energies and outer-electron radii of Coulomb atoms"
target: generalized-ionization-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*Generalized ionization energies for full Coulomb atoms*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Generalized-ionization-energies-for-full-Coulomb-atoms-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 of the first paper, in part: "For full nonrelativistic Coulomb atoms with two electron spin states, `I_m(Z)/m^{7/3} → a_TF > 0` whenever `m → ∞`, `Z/m → ∞`, where `Z > m ≥ 1` are integers." Theorem 1.1 of the second: for every choice of normalized neutral ground states, `lim_{m→∞} m^{1/3} limsup_{Z→∞} R_m(Ψ_Z) = b_TF` and the same with `liminf`, where `b_TF = (81π^2/2)^{1/3}`.

**Lean.** OpenAI's list of formal proofs names Lean proofs of both theorems ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/263.md), statement files `CoulombIonization.lean` and `CoulombRadii.lean`). We did not run them.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of both theorems, with their definitions, in the papers themselves. The second paper is linked on the page of the claim. The proofs were not read here. Both papers use estimates of a third OpenAI paper, *Uniform excess charge for Coulomb molecules and the outer radius of neutral atoms*.
