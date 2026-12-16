---
rg: 2
id: gapped-ground-states-obey-area-law-in-2d
kind: claim
title: "On finite pieces of the square lattice, a unique ground state with a spectral gap has entanglement entropy at most a constant times the boundary (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A two-dimensional area law from a global spectral gap*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** For all integers `q >= 1`, `R >= 0` and real `J, Δ > 0` there is a constant `C` with the following property. Let `Λ` be a finite induced subgraph of the square lattice, with a copy of `C^q` at each vertex. Let `H` be a sum of selfadjoint operators `h_X` of norm at most `J`, one for each nonempty set `X` of vertices of diameter at most `R` in `Λ`, where `h_X` acts on the sites in `X`. Suppose that `H` has a unique ground state `Ω` and that the rest of its spectrum
lies at least `Δ` above the ground energy. Then for every set `A` of vertices the von Neumann entropy of the restriction of `Ω` to `A` is at most `C` times the number of edges between `A` and its complement in `Λ`.

**The question it answers.** The step from a gap to an area law, in dimension two. In dimension one this is a theorem of Hastings. In dimension two Anshu, Arad and Gosset had bounds below the volume, and later almost linear in the length of a vertical cut, for frustration-free models with a gap on local regions. Here only the whole operator `H` has to have a gap, and frustration is allowed.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Dimension three and higher: the theorem is about the square lattice.
