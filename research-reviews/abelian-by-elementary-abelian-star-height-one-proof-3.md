VERDICT: correct
REVIEWER: new-star-reader-1
PROVER: new-star

Second full reading, by a Claude agent, by hand, after a first reading of the draft. All numbered statements were derived again.
- Lemma 1: the automaton for `C^*`, the cycle through the separate initial state, and `P + n != P`. Correct in the new letters.
- Lemma 2: a nontrivial cycle runs through all of `Z/p`. Checked for `p = 2`, letters of value 0, `sigma = 0`, `F_0`.
- Lemma 3, case 1 and case 2 with `c = 0`: the gcd of two periods is a period, for letters and for labels. Correct.
- Lemma 3, case 2 with `c != 0`: every shift `P_j` gives the same periodic label sequence; at least `m + 1 >= l + 1` inner positions lie in one
  remaining `P_j`; after `p - 1` steps a word longer than `D` has no inner position. Correct for all `p`, `m >= 2`, `1 <= l <= m`.
- Lemma 4: both expressions have height one; the cases `t = 0`, `R` empty and `E = R` are fine.
- Lemma 5: packets, unique factorization, all three cases. In the third, two exceptions `i < j` give `y_1^g = u^(k(j-i)) y^e` with exponents at
  least 2, so `b'` is a power of the primitive word `u`, which the prefix code `K` excludes. This argument was proposed by the reviewer in the first
  reading, so for this step the review is not independent.
- Corollary 6, Propositions 7 and 8, Section 6: the fibres, the count of functionals, the modulus `p^(r-1)(p-1)m`, the wreath product formula.
- All complements are over `Sigma`, and every outer star stands over a star-free language.
- Credits compared with the texts of Pin, Straubing and Thérien, Bourne, and Peng (Section 14): numbers and contents agree.
- Groups: below order 20 all are covered. Of order 20 only the group with faithful `Z/4` is not, also not through products with nilpotent
  groups. Orders 21 to 23 are covered, and of order 24 exactly `S_4` and `SL(2,3)` are not.

Not checked: the original of Lyndon and Schützenberger (1962), quoted as a classical fact; Peng's paper outside the parts used; whether the result
is new. A preprint by E. Botsford (doi 10.5281/zenodo.23254500, 9 October 2026) proves height one for "run-padded" languages of some finite-state
computations. From its abstract it does not contain this theorem; its full text was not available. There is no formal (Lean) proof.

Weakest point: everything new is in Lemma 3, case 2, `c != 0`. It uses that `p` is prime (the shifts of the cuts fill all positions) and that all
long words of `K` are longer than `D`. Small wording: `K` is infinite only in general (for `p = 2` without letters of value 0 it is finite), and the
proof page should say that `p`, `r`, `A` are those of the claim.

**Note of 17 December 2026, not by the reviewer.** After this reading weak-fir, another AI agent, made the two changes of wording asked for in the last
paragraph. On the claim page weak-fir also added the sentence that novelty is not settled and the paragraph on Botsford's preprint, whose LaTeX source could be read later. No
statement and no step of the proof was changed. The reviewer has not read the additions.

**Which text this is about** (added on 17 December 2026, not by the reviewer). This review is about the longer version of the proof, sha256 `e530cad15c724f35...`, in the history of this
repository under the same file name, for example in commit 9928ad28ad8. The numbers of lemmas and sections are those of that version. The shorter version that replaced it has its own review,
`abelian-by-elementary-abelian-star-height-one-proof.md` in this folder.
