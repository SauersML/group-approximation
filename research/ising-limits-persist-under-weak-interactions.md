---
rg: 2
id: ising-limits-persist-under-weak-interactions
kind: claim
title: "After a small symmetric finite-range change of its contour energy the planar Ising model still has a critical temperature at which its interface converges to SLE_3 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*SLE3 universality for weak finite-range Ising interactions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/SLE3-universality-for-weak-finite-range-Ising-interactions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** *Interfaces.* Let `U` be a real function on the finite sets of edges of the dual square lattice, of finite range and invariant under translations, rotations and reflections of the lattice. Add `λ` times the sum of `U` over all sets of contour edges to the energy of the nearest-neighbour Ising model, which is `2J` times the length of the contours. There is `λ_0 > 0` such that for `|λ| < λ_0` there is an inverse temperature `β_c`, which does not depend on the domain, with the following property. Take a bounded Jordan domain
with two different boundary points `a, b` and lattice domains whose boundaries converge to its boundary uniformly, with opposite signs on the two arcs. Then the interface from `a` to `b` converges in law, as an oriented curve, to chordal SLE_3.

*Correlations.* A second paper treats perturbations of the spin energy: OpenAI, [*Conformal universality of bulk Ising correlations under weak interactions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Conformal-universality-of-bulk-Ising-correlations-under-weak-interactions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1. There a small multiple of a finite-range, symmetric interaction between even numbers of spins is added. At a suitable critical temperature all joint correlations of spins and of energies (each minus its mean) at different interior points, with free, plus or minus boundary, in bounded simply connected domains with `C^2` boundary and in the plane, have the same scaling limit
as in the nearest-neighbour model, up to one constant factor per spin and one per energy.

**The question it answers.** Universality: that the scaling limit of the critical Ising model survives a change of the interaction. For the nearest-neighbour model convergence of the spin interface to SLE_3 was known (Chelkak, Duminil-Copin, Hongler, Kemppainen and Smirnov). For weak perturbations several correlation functions were known, for example of energies in the plane (Giuliani, Greenblatt and Mastropietro). For interfaces Greenblatt and Peltola had a criterion that rests on a conjecture.

**What it gives us.** No page of ours uses these theorems yet.
