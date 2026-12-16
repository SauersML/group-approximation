VERDICT: correct
REVIEWER: inf-toolkit-reader
PROVER: inf-toolkit

One fresh AI reader, who had not seen the work before, checked the claim page and every step of the proof and tried to break them (2026-12-16). No human expert has read it.

**What the first report said.** "All theorems are true as stated and the proofs prove them. I found no error and no gap in a proof." The repairs that it asked for concern the claim pages (one false sentence outside the theorem, one question called open that is not, credits, wording) and one remark in a proof. After the repairs the same reader read the changed passages once more; that report begins "REPAIRS: correct".

**What was checked.** The bounds for all groups; torsion groups; the question to the fourth robot; Lemma A in its three cases; Lemma B, in particular all three robots at one place, two meetings one tick apart, and the start; the algorithm with the programs `P_r`; the groups `K_X` (action of Grigorchuk's group, generators, finite order, both reductions, also for `X` empty and `X` everything); the examples; the case of the trivial group `K`.

**Repaired after the report.**

- The page said that for groups in general the border between three and four robots is "generalised low". This was proved for `Z × K` only, and it is false in general. The reader gave the counterexample: the groups `G_X`, on which already two robots reach the jump. They are now part 5 of the theorem.
- The reader also saw that Lemmas A and B do not use that the first factor is `Z`. Part 3 is now stated for `H × K`.
- The passage "Between the two bounds" was added by the prover after the first report and read by the reader in the second.
- Low sets that are not computable are now taken from Jockusch and Soare; the earlier credit to Friedberg was wrong.
- The remark on teams of four robots now supposes that `K` is infinite.

**Independence.** The group `G_X` and the step to `H × K` are ideas of the reader. The prover checked them and wrote them down, and the reader read the text. So for these two points there is no third pair of eyes.

**Sources.** Compared by the reader with the statements used: Salo (arXiv:2003.05706, Theorem 1 and Conjecture 1), Salo and Törmä 2017 (Theorem 2, Proposition 2). From memory, not looked up: Grigorchuk's group, the low basis theorem, the theorem of Sacks on incomplete high sets and its relative form.

**Computer check (not part of the proof).** By the reader: the group `N_X` (associativity, action of the four generators of Grigorchuk's group by automorphisms, exponent 4, transitivity on the levels 1 to 8). The first run failed one assertion; the mistake was in the script (it took the pair `(v,c)` for the sorted product times `c`), and with this corrected all checks passed.

**Weakest point.** The main ideas are those of Salo and Törmä. The section on degrees strictly between the bounds uses a theorem on degrees that was quoted from memory.

**Search queries (prover, WebSearch, 2026-12-16).** automata walking on Cayley graphs of groups halting problem decidability torsion group; multi-headed automata pebbles Cayley graph word problem Turing degree finitely generated group; Salo Törmä "Group-walking automata" multi-headed subshifts on groups torsion; Salo "Four heads are better than three" cited by group-walking automata word problem heads conjecture; Kannan Lipton orbit problem matrices finite automata robots meeting decidable group "Cayley graph"; Belk Bleak undecidability results asynchronous transducers Brin-Thompson group 2V torsion problem unsolvable; Lohrey "Knapsack in hyperbolic groups" semilinear solution set effectively computable theorem; Lehnert Schweitzer co-word problem for the Higman-Thompson group is context-free; rendezvous of two finite automata on infinite group Cayley graph undecidable meeting problem automata infinite graph; König Lohrey Zetzsche "Knapsack and subset sum problems in nilpotent, polycyclic, and co-context-free groups". The reader made one more short search on the stopping problem and found nothing beyond the papers named on the pages. MathSciNet was not used.
