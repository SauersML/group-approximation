VERDICT: correct
REVIEWER: ga-flows-referee-oneextra34
PROVER: ga-flows

One AI reader, started fresh with only the statement and the proof, and not told what the prover thinks. It returned "correct" and found no gap. Checked by hand, line by line:

- left and right in all places, also for uncountable groups;
- part 1: the maximal family of copies, the count in Hall's condition, Hall's theorem for infinite families of finite sets, and that each copy gets at most one element;
- Lemma 1, also for k = 0 and for copies with fewer than k extra elements;
- Lemma 2 in all cases;
- the differences of 0, 1, 4, 6, the small cases p = 5, 6, 7, and the ruler in part 3;
- groups with at most four elements, and infinite groups without the condition that Z is finite.

**Its test.** A complete search in all 14 groups with at most 8 elements. For at most four elements every nonempty F fills the group with one extra element. For 5 to 8 elements every F with ⌊n/2⌋ + 1 elements fails, as the proof says. Lemma 1 had no violation. The test cannot see whether left and right are exchanged in Lemma 1; this was checked by hand only.

**What it changed.** Six small changes of wording, made in its words and not read again.

**Weakest point.** No weak step in the logic. The proof leans on three cited theorems: Følner's criterion for arbitrary groups, Hall's theorem for infinite families of finite sets, and Burnside's theorem that groups of exponent 3 are locally finite. They were used from memory.

**Not checked.** Infinite groups by computer; the literature; and the remark on invariant random choices with its two lines of proof, which the reader did not see. The reader did not know the theorem, but it named close work from memory: Deuber, Simonovits and Sós, and Whyte.
