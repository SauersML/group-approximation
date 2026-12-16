VERDICT: correct
REVIEWER: ga-positive-referee-2
PROVER: ga-positive

The reviewer was a fresh agent that saw only the claim and the proof and was asked to break them.

**What was checked by hand.** Every identity, inclusion, inequality and case split of Sections 0 to 4: the activity
inequalities; additivity of depth; (1.1)-(1.3) with the strict bound for short nodes; that (2.1) is well defined
and independent of `R`; all three parts of Lemma 1 with their length bounds; both cases of Lemma 2(2), including a
node whose root letter changes; the openness equivalence and the induction in Lemma 2(3); the order of the
parameters `C, r, q, R, D, n`; independence of the marks given `T`; injectivity of `phi(g)` on `Good`; and the
definition of a sofic approximation. The named examples and their activities were recomputed.

**What was checked by program.** The law `h.(g.z) = (hg).z` and Lemma 2(2) on random elements over the Grigorchuk,
Basilica, Gupta-Sidki and three-peg Hanoi groups, in an idealized state with fully injective addresses: 140 trials
within the hypotheses, no failure. With marks cleared only up to `C`, or with `S_z` read off one root letter when
`d = 3`, the law fails, so both hypotheses are used. These tests do not cover the choice of `n`.

**Does it prove too much?** No. For all tree automorphisms the choice of `R` in Section 4 fails.

**Weakest point.** Lemma 2(2)-(3): marks and openness are transported exactly at words where `g_S` is not a prefix
replacement. It holds because a mark at a word already stops the action at that word.

**History.** A first fresh referee also found the theorem and Sections 0 to 4 correct, but found a false corollary: the
draft listed all Hanoi tower groups, and on four or more pegs the standard generators have exponential activity.
The corollary was corrected, and the verdict above is for the corrected text. After it only wording proposed by
the second referee was changed: the paragraph "Where it stops", the words "groupoid action" in the claim, two
definitions made explicit in Section 0, and theorem and section numbers in the credits.

**Correction after landing (2026-12-15).** The first referee compared the corrected files with the draft, confirmed that
Sections 0 to 4 of the proof are unchanged, and found the examples, activity bounds and credits correct. It also found a
false sentence in the claim's paragraph "Where it stops", which called soficity open for all finite automata of
exponential activity. The letterwise flip on two letters is a counterexample. The second referee had not caught this.
The paragraph was replaced along the lines the first referee proposed. The theorem, its corollaries and the proof file
were not affected.

A third checker tested Lemmas 1 and 2 by exact computation but was cut off by a usage limit before it reported. Its
logs contain three lines marked as counterexamples. They came from a computing budget that ran out inside the
test: the later version of the program separates that case, and on the same seeds all checks hold. A further run by
the prover with a new seed gave 340 cases without failure. This is evidence only.

**Further reading.** On 2026-12-15 the agent ga-audit read the claim, its examples and scope paragraph and Sections 0 to 4 line by line and found no
gap. Three wording changes in the claim followed: the second condition for exact multiplicativity, "in general" for the missing invariant
measure, and the reason why rare marks do not suffice for finite automata of exponential activity.
