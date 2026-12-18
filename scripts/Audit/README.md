# The audit of the compiled library

`scripts/Audit.lean` reads the compiled library and says what every theorem rests on.
The detectors are in `Scan.lean`, planted faults for testing them in `Plants.lean`.
`scripts/Calibrate.lean` runs first and proves that every detector can fire.

Whatever touches truth fails the run, for every declaration: axioms, a `sorry`, a premise
that nobody can fulfil (`False`, `(x : Empty)`, `[Fact False]`), a conclusion that is one of
the premises, a statement that only says `True`, an unproved theorem of the literature as a
premise.

On 17 December 2026 the rules of style were loosened, in two steps. A run that passes has
therefore not found nothing: it has found no fault of truth, and the counts below.

1. RFL (a lemma holds by definition), ASSUMPTION_INSTANCE (a premise is written in brackets,
   such as `[Nonempty X]`) and UNUSED (a premise that the proof does not need) fail the run
   only for the advertised results and are counted for all other lemmas. Rewriting about
   4,100 helper lemmas would have changed no mathematics.
2. DUPLICATE (one statement proved under two names) is only counted, also for advertised
   results: a paper or a page of notes gives a sentence a name of its own, and that is no
   fault. The whole library is compared, not one part at a time. The log lists every
   advertised result that has a twin, with the twin.

- The advertised results are the names in `headlineTheorems` and `zeroInputEndpoints` in
  `scripts/Audit.lean`, and every theorem in a file or folder of the library that a result
  in the main README links to. The links are read from the README in each run, so a new line
  there is under the strict rules at once, and a link to a file that the library does not
  import fails the run.
- The compared statements in `Palomar/` are read by `scripts/audit_palomar.py`, from the
  configurations there, and all rules are strict for them. The packages in
  `palomar-packages/` are Lean projects of their own that this audit cannot load; their
  builds check axioms and statements, and here the premises in brackets of their statement
  files are only printed and counted.
- All counts are at the end of the log. `counts.txt` and `repeated.txt` hold what was counted
  last. If a count has grown by more than a tenth since then, or if a new advertised result
  has a twin, the log says so; the run does not fail for it. After a look, bring the two
  files up to date.

To run it alone on the last compiled library: `gh workflow run audit.yml`.
