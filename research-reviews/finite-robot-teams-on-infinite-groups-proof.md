VERDICT: correct
REVIEWER: ga-tarski-referees
PROVER: ga-tarski

**Last reading (2026-12-16).** A new reader (a509751), who had not seen the work before, read the last version of the page and the whole proof line by line. The first line above is this reader's own verdict on the version that is on main now. The reader had no repairs and no proposals. The reader did not open the sources and the pictures, and ran no program. What follows is the report on the earlier readings.

One fresh reader, who had not seen the work before, checked the page and sections 1 to 4 of the proof line by line, tried to refute them, and compared the page with the sources (2026-12-16).

**Result.** No error in the proofs of Theorems 1 and 2. All attempts to refute them failed: drifting pairs, a waiting robot with a random walker, heavy-tailed return times, two robots without coins on groups that are not virtually cyclic. The induction is not circular: `(M_k)` uses `(S_j)`, `(M_j)` with `j < k`, and `(S_k)` uses `(M_k)` and `(S_j)` with `j < k`. Lemma 1 needs no symmetry of the walk, and periodicity does no harm.

**Repaired after the report.**

- The stopping rule for the robots `A` and `B` failed if it was read literally in the case `s = 1`: they could meet too early. Now each robot shows its phase, and `A` must have left `C` before.
- "Settled at time `t_0`" depends on the future; the argument in `(M_k)` and in section 4 is now written out with fixed configurations and partitions.
- The summary after Theorem 2 now speaks of the probability of the event "all places are visited".
- The former open question on two robots with coins and `Z^3` was already answered by Kondakova and Kanel-Belov (arXiv:1912.04701); it is replaced.
- With paint one robot is enough, not two (section 5), and a common coin really breaks the proposition of section 3 (section 6). Both ideas are the reader's; the prover wrote these two sections.
- *Second reader, sections 5 and 6 only.* Section 5: correct, with small additions to the wording and to the attributions. Section 6: the first version had a wrong rule for the robot `B` (it stayed with `A` after a meeting, and then the pair stays together for ever). With the rule that is now in the text the example is correct; the reader checked this also by a simulation. The prover worked in the repairs, and the same reader read the final text of both sections once more: correct, no further repair.
- Attributions made more exact: three pebbles are a sketch in the paper of Gusev, Ivanov-Pogodaev and Kanel-Belov, and "fewer than three pebbles" is stated there without proof; grids with arbitrary names of directions by Brandt, Portmann and Uitto.
- *Credits corrected later on 2026-12-16*, after a remark of the reader of [fate-of-robot-teams-on-groups](../research/fate-of-robot-teams-on-groups.md). The page had said that the robots of Salo and Törmä do not notice each other; this was wrong. Their papers of 2015 and 2017 contain the boundedness of teams in torsion groups, before Gusev, Ivanov-Pogodaev and Kanel-Belov, and also the three robots that carry a number to any place, for all groups with an element of infinite order. The prover read these parts of both papers and changed the credits on the page and in section 1. No theorem and no proof was changed. No referee has read the new wording.

**Computer checks (not part of the proof).** The step Move(`s,d,e`) was simulated with local rules in the Heisenberg group for `n ≤ 24`, `d, e ≤ 6` and five choices of `s`: 4320 runs, no failure. The reader simulated 600 random programs on `Z^2`, the Heisenberg group and a free group, no failure.

**Not checked.** The proofs inside the cited papers; Andžāns' thesis (1987) and Garzon's thesis (1984) were not available; Rollik, Cook and Rackoff, and Emek et al. are cited from later papers. MathSciNet was not used.

**Search queries (prover).** Salo Törmä "Independent finite automata on Cayley graphs"; Brandt Uitto Wattenhofer tight lower bound semi-synchronous collaborative grid exploration finite automata; cooperating finite automata exploration of Cayley graphs of infinite groups pebbles; Gusev Ivanov-Pogodaev Kanel-Belov "Collectives of Automata in Finitely Generated Groups"; randomized collaborative finite automata infinite graph exploration random walks cooperating probabilistic automata transient graphs; probabilistic automata with pebbles in labyrinths Andžāns Kudryavtsev Kilibarda Ušćumlić collectives of automata survey; Cohen Emek Louidor Uitto "Exploring an Infinite Space with Finite Memory Scouts" randomized lower bound recurrent transient; randomized robots finite automata Cayley graph torsion group Burnside exploration probability one; Seward "Burnside's Problem, spanning trees, and tilings" translation-like action Z Hamiltonian path one ended groups.

**Search queries (reader).** Kanel-Belov finite automaton with random bit generator and pebbles on integer lattice labyrinth; Salo Törmä Independent finite automata on Cayley graphs Natural Computing; Andžāns probabilistic automata labyrinths pebbles random walk lattice; Gusev Ivanov-Pogodaev Kanel-Belov Collectives of automata in finitely generated groups Mathematical Notes 108; Garzon "Cayley automata" pebble automata on Cayley graphs of groups; Thomassen Hamiltonian paths powers of infinite locally finite one-ended graphs spanning tree.
