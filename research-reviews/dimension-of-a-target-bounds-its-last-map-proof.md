VERDICT: correct
REVIEWER: a11f7e12d92d6cb54
PROVER: ga-cite-groups

This is the review of the third version. The case of even `l` had a gap twice and was repaired twice. In the first version Theorem 1 was claimed without removing the exceptional kernel `E`, which is false. In the second version Theorem 3 missed the maps onto `Z/4` whose kernel lies inside `E`. For odd `l` the proofs were complete from the start.

**Checked, odd `l`.** Lemma 1. Theorem 1: Chebyshev (`4/μ <= 4q/K <= 1/2`), the exchange of pairs, Sauer-Shelah, both constants, the cofinal family. Theorem 2: one field per characteristic, adjugates, degrees, `D = m l s^3`, independence of the `g_u`. Theorem 3: flats, minors of all sizes, Hadamard, exceptional primes. The 3-group example: relations in the coinvariants, exponent 3, word lengths; also by computer for `M = 3`, `n = 1, 2`.

**Checked, even `l`.** Lemma 1 for `N ≠ F, E`. Theorem 1 with `Φ \ {E}`, where `E` is removed before a cofinal family is chosen. Theorem 2: the count covers all representations, so no cofinal family is used. Theorem 3: if no kernel in the enlarged family survives, the abelianization is a cyclic 2-group without a quotient `Z/4`, so it is `Z/2`; the new maps add at most `2^M` traces.

**To change.** Nothing.

**Sources opened.** Kozma-Lubotzky (source): `15 m^3 k^4 log l` for one field, `(3l)^(7 m^2 k^4)` for all fields, and the first lemma of Section 3 are quoted correctly. Not opened: Haussler-Welzl; Rónyai-Babai-Ganapathy (its argument is reproved here).

**Weakest point.** The novelty sentence. A short web search found no VC dimension of a family of kernels, which is weak evidence. Also, the bound need not be sharp: for abelian targets the dimension has order `log log l`, and a sketch, not checked in detail, suggests that any number of relators tending to infinity is enough.
