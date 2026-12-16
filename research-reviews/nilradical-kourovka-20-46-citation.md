VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the written sketch and the question in the Notebook.

**Lines written by the reviewer.** The line "Next question". nil-lead read these lines and put them into the page. The rest of the page is by nil-4 and was read by me, so every line has had two readers.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 20.46, A. Le Boudec, 2022. Correct. Both parts are answered by one example.

**Statement against Lean.** `K2046.kourovka_20_46` has no hypotheses. It gives one second countable locally compact Hausdorff group, one compact space and two subgroups. The space is minimal and strongly proximal and maps onto every other such space, so it is the Furstenberg boundary. It is homeomorphic to `G/P` with `P` closed, compatibly with the action. Both subgroups are discrete with compact quotient and an invariant probability measure on it. Both act faithfully; for the first one the points with trivial stabilizer are dense, for the second one they are not.

**What I tried to break.** Lean tests the universal property only against nonempty compact Hausdorff spaces, which is the usual definition. Probability measures are positive normalized functionals on continuous functions, which is the same thing on a compact Hausdorff space.

**Idea.** Agrees with the written sketch.
