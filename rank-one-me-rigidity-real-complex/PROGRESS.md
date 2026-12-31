# Progress

## Done
All files of the package compile (GitHub Actions run 52900663615, commit 04c9b12dfa,
Lean 4.37.0: `Build completed successfully`), including Challenge and Solution; see PLAN.md.
That run is red only because the workflow's Build step fails on any `sorry` outside
Challenge.lean, in library mode too, and `Reduction/Degree.lean` has one. So the later step that
checks the axioms of all library files did not run.

## Remaining sorries (outside Challenge.lean): 1
`Lib.Taut.naturalDegreeNeZero`, `RankOneMERigidity/Reduction/Degree.lean`. Needs items 1-7 of
the lemma tree in PLAN.md (L2 forms, von Neumann dimension, L2 de Rham theorem). It is the core
of the paper's argument.

## Next step
Item 4 (von Neumann dimension for M-submodules of sums of L2(M)): self-contained and needed by
everything after it. Then state item 5 in Lean.

No external theorem is taken as a hypothesis. Not ready for `[build-only]` or `[preflight]`.
