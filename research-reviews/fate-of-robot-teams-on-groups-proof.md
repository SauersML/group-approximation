VERDICT: correct
REVIEWER: inf-toolkit-reader
PROVER: inf-toolkit

One fresh AI reader, who had not seen the work before, checked the claim page and every step of the proof and tried to break them (2026-12-16). No human expert has read it.

**What the first report said.** "All theorems are true as stated and the proofs prove them. I found no error and no gap in a proof." The repairs that it asked for concern the claim pages (one false sentence outside the theorem, one question called open that is not, credits, wording) and one remark in a proof. After the repairs the same reader read the changed passages once more; that report begins "REPAIRS: correct".

**What was checked.** Lemma 1 and the reduction to `u^m = w v^m`; the bound on the number of meetings; the converse with two runners, `n = 0` included; the three robots, also against section 1 of the older proof (`finite-robot-teams-on-infinite-groups-proof`); both cases of Lemma 2; Lemma 3 and direct products; the three solvable classes; the solvable group (associativity, commutators, generators, word problem, order problem); the table; the cases of trivial and finite groups and of `Z`.

**Repaired after the report.**

- The page asked whether some torsion group with solvable word problem is not sofic. The reader answered this with known theorems (Sandhu and Thom; Olshanskii; Ivanov and Olshanskii). The example is now in the table and in section 6. So "no number" also occurs among groups that are not sofic.
- Salo and Törmä are now named before Gusev, Ivanov-Pogodaev and Kanel-Belov for the lemma on torsion groups, and their Theorem 6 is named as the closest earlier result. Garzon's thesis and P. Hall's method are credited.
- "Teams whose fate no program can foretell" was wrong if read for one single team. It now says: no program can foretell the fate of all teams.

**Sources.** Compared by the reader with the statements used: Lohrey (arXiv:1807.06774, Theorem 8.1), Lehnert and Schweitzer (Theorem 1), Belk and Bleak (first theorem), Salo and Törmä 2017 (Theorem 1, Lemma 4), König, Lohrey and Zetzsche (arXiv:1507.05145). Known to the reader and not looked up: Kannan and Lipton, Minsky, Parikh, Ginsburg and Spanier. The theorem of Olshanskii and Ivanov was read in Sapir's survey arXiv:1012.1325 only, by the reader and by the prover.

**Computer check (not part of the proof).** By the reader: the step Move(`s,d,e`) with local rules in the free group, with a fourth robot at 1, 4200 cases; the algorithm for two robots against direct simulation for 500 random teams each on `Z`, `S_3`, the infinite dihedral group, the Heisenberg group and the trivial group; the solvable group: associativity, inverses, commutators. All passed.

**Weakest point.** The result is made of known parts. The entries of the table on `V`, on hyperbolic groups and on `H/H^m` rest on unrefereed preprints, which the reader did not read.

**Search queries (prover, WebSearch, 2026-12-16).** automata walking on Cayley graphs of groups halting problem decidability torsion group; multi-headed automata pebbles Cayley graph word problem Turing degree finitely generated group; Salo Törmä "Group-walking automata" multi-headed subshifts on groups torsion; Salo "Four heads are better than three" cited by group-walking automata word problem heads conjecture; Kannan Lipton orbit problem matrices finite automata robots meeting decidable group "Cayley graph"; Belk Bleak undecidability results asynchronous transducers Brin-Thompson group 2V torsion problem unsolvable; Lohrey "Knapsack in hyperbolic groups" semilinear solution set effectively computable theorem; Lehnert Schweitzer co-word problem for the Higman-Thompson group is context-free; rendezvous of two finite automata on infinite group Cayley graph undecidable meeting problem automata infinite graph; König Lohrey Zetzsche "Knapsack and subset sum problems in nilpotent, polycyclic, and co-context-free groups". The reader made one more short search on the stopping problem and found nothing beyond the papers named on the pages. MathSciNet was not used.
