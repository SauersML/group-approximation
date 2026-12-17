# The audit of the compiled library

`scripts/Audit.lean` reads the compiled library and says what every theorem rests on.
The detectors are in `Scan.lean`, planted faults for testing them in `Plants.lean`.
`scripts/Calibrate.lean` runs first and proves that every detector can fire.

A finding fails the run. On 17 December 2026 this was loosened in one point: the rules
RFL (a lemma holds by definition) and ASSUMPTION_INSTANCE (a premise is written in
brackets, such as `[Nonempty X]`) fail the run only for the advertised results and are
counted for all other lemmas, because rewriting about 3,300 helper lemmas would have
changed no mathematics.

- The advertised results are the names in `headlineTheorems` and `zeroInputEndpoints` in
  `scripts/Audit.lean`. A lemma that is added there is under every rule at once.
- Whatever touches truth fails the run for every declaration: axioms, a `sorry`, a premise
  of an empty type, a conclusion that is one of the premises, a statement that only says
  `True`, an unproved theorem of the literature as a premise.
- Both numbers are in the log, for each part and at the end for the whole library.

To run it alone on the last compiled library: `gh workflow run audit.yml`.
