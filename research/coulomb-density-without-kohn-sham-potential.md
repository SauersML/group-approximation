---
rg: 2
id: coulomb-density-without-kohn-sham-potential
kind: claim
title: "Some molecule with three electrons and two equal nuclei of positive integer charge has a ground state whose density is not the density of any ground-state ensemble of three noninteracting electrons in a common real potential from L^(3/2)(R^3) + L^oo(R^3) (OpenAI)"
---
**ESTABLISHED (literature import)** by `coulomb-density-without-kohn-sham-potential-via-openai`. The theorem is due to
OpenAI, [*A Coulomb ground-state density without Kohn-Sham ensemble representation*](https://github.com/openai/math/tree/main/preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026), 25 September 2026.

**In plain words.** To compute with many electrons one likes to replace them by electrons that do not feel each other, in a cleverly chosen common potential that gives the same density. This is the idea of Kohn and Sham. Does such a potential always exist? Not in the usual class of potentials: for a certain molecule with three electrons there is none, even if one may mix several ground states.

**Statement.** Let `V` be the set of real functions on `R^3` that are sums of one in `L^(3/2)` and one in `L^oo`. For `v` in `V` let `H(v) = sum over i <= 3 of (-(1/2) Laplace_i + v(r_i))` on the antisymmetric functions of three electrons with spin `1/2`; the potential is the same for both spins. A ground-state ensemble of `H(v)` is a density matrix on the eigenspace at the lowest point of its spectrum. All densities are summed over the spins.

There is a positive integer `Z` such that, with `D = 10^200` and nuclei of charge `Z` at `(0, 0, D/Z)` and `(0, 0, -D/Z)`, the Hamiltonian of three electrons with Coulomb attraction to the nuclei and Coulomb repulsion among each other has a normalized ground state `P` with the following property: there are no `v` in `V` and no ground-state ensemble of `H(v)` whose density equals that of `P` almost everywhere.

In fact for every sufficiently large `D` this holds for all sufficiently large integers `Z`, where the bound for `Z` depends on `D`. The paper also shows (Corollary 8.1) that at the density of `P` the ensemble functional for Hartree, exchange and correlation energy has no potential in `V` as its derivative.

**History, as told in the paper.** The method is by Kohn and Sham, after Hohenberg and Kohn; Levy and Lieb separated the question which states have a given density from the question which potential gives it. Ullrich and Kohn treated ensembles, that is mixtures of several ground states. Wagner and others discuss a density of two electrons without such a potential that is written down directly, not as the ground state of a Coulomb system. Trushin, Erhard and Goerling had numerical signs of a failure for atoms. That the plane on which the
leading orbital vanishes makes trouble far from the molecule was studied by Gori-Giorgi, Gal and Baerends. Existence theorems are known on lattices (Chayes, Chayes and Ruskai) and in one dimension, with more general potentials (Corso; Sutter and others).

**What it gives us.** No page here depends on it yet.

**Not said.** More general potentials are not excluded: distributions, potentials that depend on the spin, and nonlocal ones. `Z` is given by a formula; no number and no upper bound for it is stated. The formula gives `Z >= 2`, so the molecule is a positive ion, not a neutral one. The theorem does not say how large the error of a computation with noninteracting electrons is.
