---
rg: 2
id: generalized-ionization-conjecture-holds
kind: claim
title: "In large neutral Coulomb atoms, removing m electrons costs a_TF m^(7/3), and the radius outside which m electrons lie is (81 pi^2/2)^(1/3) m^(-1/3), to leading order in m (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Generalized ionization energies for full Coulomb atoms*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Generalized-ionization-energies-for-full-Coulomb-atoms-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Consider `N` electrons with two spin states around a fixed nucleus of integer charge `Z`, with the full nonrelativistic Coulomb energy operator in atomic units, on antisymmetric functions. Let `E_Z(N)` be the least energy.

- *Energy.* Let `I_m(Z) = E_Z(Z - m) - E_Z(Z)` be the cost of removing `m` electrons from the neutral atom. Then `I_m(Z) / m^{7/3}` tends to a constant `a_TF > 0`, the one of Thomas--Fermi theory, whenever `m -> ∞` and `Z/m -> ∞`.
- *Radius.* Let `R_m` be the least radius outside which a ground state of the neutral atom has at most `m` electrons in expectation. For every choice of ground states, the upper limit and the lower limit of `R_m` as `Z -> ∞`, each times `m^{1/3}`, tend to `(81π^2/2)^{1/3}` as `m -> ∞`. This is Theorem 1.1 of a second paper: OpenAI, [*Generalized outer-electron radii of neutral Coulomb atoms*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Generalized-outer-electron-radii-of-neutral-Coulomb-atoms-September-24-2026/paper.pdf), 24 September 2026.

**The question it answers.** The generalized ionization conjecture in the form of Solovej: that Thomas--Fermi theory describes the outer electrons of large atoms, for energies and for radii. In unrestricted Hartree--Fock theory Solovej had proved the law for the radii with the same constant. For the full Schrödinger model Seco, Sigal and Solovej had an upper bound for the first ionization energy that grows with `Z` and a lower bound for a radius that shrinks with `Z`. For positive ions with `k` electrons missing, where `k` is large against `Z^{5/7}` and small against `Z`, estimates of Ivrii imply that the cost of the next electron agrees with Thomas--Fermi theory.

**What it gives us.** No page of ours uses these theorems yet.

**What it leaves open.** The limits as `Z -> ∞` for a fixed number `m`: the first paper says that it asserts no such limit, the second that it assumes none.
