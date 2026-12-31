# Progress

All three compared theorems are proved (`Solution.lean`), with no `sorry` outside `Challenge.lean`.
`infinite_cycles` is conditional on `ReturnEstimate` (defined in `Defs.lean`).

Files: `NegDep`, `Yard` (theorem 1); `Clocks`, `PinTest` (theorem 2); `Induction`, `Lattice`,
`ZeroOne`, `Main` (theorem 3).

Remaining for an unconditional theorem: prove `ReturnEstimate`. See PLAN.md, "Removing the
hypothesis": port the public Apache-2.0 Lean proof of the OpenAI preprint and change the weight.
