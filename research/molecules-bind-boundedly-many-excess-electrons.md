---
rg: 2
id: molecules-bind-boundedly-many-excess-electrons
kind: claim
title: "A molecule with M fixed nuclei of charge at least one and total charge Z strictly binds at most Z + CM electrons, with one constant C for all molecules (OpenAI)"
---
**ESTABLISHED (literature import)** by `molecules-bind-boundedly-many-excess-electrons-via-openai`. The theorem is due to
OpenAI, [*Uniform excess charge for Coulomb molecules and the outer radius of neutral atoms*](https://github.com/openai/math/tree/main/preprints/Uniform-excess-charge-for-Coulomb-molecules-and-the-outer-radius-of-neutral-atoms-September-24-2026), 24 September 2026.

**In plain words.** Some atoms, for example hydrogen, can hold one electron more than they have protons. Can a very large atom hold many more? In the usual equations of quantum mechanics it cannot: the number of extra electrons is at most a fixed constant for each nucleus, no matter how large the nuclei are and where they stand.

**Statement.** Let `M` nuclei with real charges `z_j >= 1`, `Z` their sum, be fixed at different points `R_j` of `R^3`. For `n` electrons with two spin states (the wave functions are antisymmetric) let `E_n` be the lowest energy, the infimum of the spectrum, of the operator: sum over the electrons of `-(1/2) Laplacian - sum_j z_j/|x - R_j|`, plus the sum of `1/|x_i - x_j|` over all pairs of electrons; and `E_0 = 0`. There are positive constants `C` and `c`, the same for all
systems, such that:
1. If `E_n < E_(n-1)`, then `n <= Z + C M`. For all larger `n` one has `E_n = E_(n-1)`.
2. For one nucleus of integer charge `Z >= 1`: the energy that is needed to remove one electron from the neutral atom is at least `c` and at most `C`.
3. In the same case, for every ground state of the neutral atom: the radius outside which on average half an electron is found is at least `c` and at most `C`.

**History, as told in the paper.** The question for atoms is in a list of Simon. Lieb proved a bound linear in the total charge. Lieb, Sigal, Simon and Thirring proved that `n/Z` tends to one for large atoms, and Fefferman and Seco, and Seco, Sigal and Solovej, had better bounds, which still grow with `Z`. With explicit constants, Nam has `1.22 Z + 3 Z^(1/3)`, and Hundertmark, Pattakos and Schulz
`1.1185 Z + 4 Z^(1/3)` for `Z >= 4`. For heavy molecules Ivrii has bounds if each nuclear charge is comparable to the number of electrons. On parts 2 and 3: Seco, Sigal and Solovej had, for large `Z`, an upper bound for the energy that grows with `Z`, and a lower bound for a similar radius that shrinks with `Z`. In simpler models of the atom uniform bounds were known before: for the number of extra electrons by Benguria and Lieb in the theory of Thomas, Fermi and von Weizsaecker, and by Solovej in Hartree-Fock theory, there also for the outer radius.

**What it gives us.** No page here depends on it yet.

**Not said.** No value of `C` is given. Part 1 is about strict binding: for larger `n` it does not exclude a state of `n` electrons whose energy is exactly `E_(n-1)`. The nuclei do not move, and effects of relativity are left out.
