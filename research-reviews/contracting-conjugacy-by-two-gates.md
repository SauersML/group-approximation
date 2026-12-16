VERDICT: correct
REVIEWER: ga-cite-groups-reader-short
PROVER: ga-cite-groups

One fresh reader, told to break the proof, read the whole page. The text below is the report; line numbers refer to the version that was read. All points on wording were taken over after that. The program is not in this repository.

# Report

**Verdict.** Correct. No gap in the proof. One hypothesis is missing (line 60), and the title is false when `u(n) = 0`.

**Errors, all small.**

- Line 60: "`B` acts" is too weak. If the action is trivial, `b_R = 1` and the theorem fails. (3) also needs that `kappa` is determined by its action. Write: `F = {1, ..., 5}` with the usual action of `A_5`.
- Title: for `u(n) = 0` the section is `1`, not `q`. Add "if `u(n) > 0`".
- Line 52: "in each of them `q` increases `i` by 1" is false for the last step.
- Line 28: `u` is not well defined at residues that are divisible by two of the primes of states. This is harmless, because they are not codes.

**Unclear places.** Lines 12 and 92: `b, b'` in the theorem are `b_R, b'_R` later. Line 72: say why the walk gives inverses, and that `P > 1` makes the colours 1 and 2 different. Line 80: `r` is already a residue. Line 84: show the middle step `kappa b_(dgR) = (b'_R kappa) o g^(-1)`, `dgR = gdR`. Line 88: `b'` enters only on the left and `b^(-1)` only on the right. Line 94: `q, x, b_R, b'_R` are fixed words in any other set of generators.

The citations were not checked.

**Program.** It tested Lemma 1 (34 choices of `P, u`, all `n < 40`), the coding on two small machines, Lemma 3 at all letters for 7 choices of `P, u` (all triples from `q^(+-1)`, `x^(+-1)` and 5 of the 60 lamps), and the length estimate on random words. It also tested (3) against the true action (4800 random cases), the orbit argument with and without `dR`, and the finite half of Lemma 4 for 7 halting cases (`M` up to 48, on random words of length at most 4). There was no failure.
