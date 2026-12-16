---
rg: 2
id: coulomb-ground-energy-is-qma-hard
kind: claim
title: "To approximate, up to a fixed error, the lowest energy of electrons in the field of fixed nuclei of charge one, over all antisymmetric states with spin in continuous space, is QMA-hard (OpenAI)"
---
**ESTABLISHED (literature import)** by `coulomb-ground-energy-is-qma-hard-via-openai`. The theorem is due to
OpenAI, [*QMA-hardness of continuum Coulomb energy with unit nuclear charges*](https://github.com/openai/math/tree/main/preprints/QMA-hardness-of-continuum-Coulomb-energy-with-unit-nuclear-charges-September-24-2026), 24 September 2026.

**In plain words.** A central task of quantum chemistry is to find the lowest energy of a given number of electrons around given nuclei, up to a fixed error. This is believed to be hard even for a quantum computer, because a fast method for it would give fast methods for all problems whose proposed solutions, which may themselves be quantum states, a quantum computer can check quickly. This was known if one allows only states built from a given finite list of orbitals. Here all
states in space are allowed, and the nuclei are just fixed protons.

**Statement.** An input consists of pairwise different points `R_1, ..., R_M` of `Q^3`, a number `N >= 1` of electrons, written in unary, and rational numbers `a < b` with `b - a >= 1/L`, where `L` is the length of the input. Let `E` be the infimum of the spectrum of

`H = -(1/2) sum over i of Laplace_i - sum over i, k of 1/|x_i - R_k| + sum over i < j of 1/|x_i - x_j|`

on the antisymmetric functions of `N` electrons with spin `1/2` in `R^3`. It is promised that `E <= a` or `E >= b`. To decide which of the two holds is QMA-hard under deterministic reductions in polynomial time, even for inputs with `b - a >= 1`.

**History, as told in the paper.** Schuch and Verstraete proved the corresponding theorem for the Hubbard model with local magnetic fields and for electrons in potentials that can be designed freely. O'Gorman, Irani, Whitfield and Fefferman proved it for electronic structure in a given finite set of orbitals, also with positive unit point charges. Another paper of OpenAI of the same day has the case of nuclei whose
charges are positive integers written in binary. The reduction starts from a theorem of Cubitt, Montanaro and Piddock: for the Heisenberg model on parts of the square lattice, with couplings of both signs, the lowest energy is QMA-hard to approximate.

**What it gives us.** No page here depends on it yet. The basic theorem on QMA-complete problems is in `kitaev-local-hamiltonian-is-qma-complete`.

**Not said.** It is not claimed that the problem lies in QMA. The repulsion of the nuclei is left out; for fixed nuclei it is a constant. The theorem promises nothing about the inputs that a chemist would meet: neither neutrality nor the existence of a ground state is part of it.
