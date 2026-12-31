# Plan

Source: `research/random-stirring-has-infinite-cycles-from-dimension-three.md`, its proof page and
`papers/random-stirring/random-stirring.tex`.

## Statements (Challenge.lean)
1. `first_returns_negatively_dependent` (unconditional).
2. `pin_test` (unconditional).
3. `infinite_cycles`, conditional on `ReturnEstimate d`.

`ReturnEstimate` is the paper's Proposition "return estimate": [H] = OpenAI, *Spontaneous
magnetization in the quantum Heisenberg ferromagnet*, Sections 4 to 7, at cycle weight one. It is not
a theorem printed in [H] (which has weight two). Only `r <= p` is assumed, weaker than `r = o(p)`.

## Lemma tree
* `NegDep.lean`: product inequality for adaptive readers of independent coins. Elementary proof
  (`log x <= x - 1`), no entropy library.
* `Yard.lean`: lines in `V x Fin M`, stopping property, exchange of ends; gives theorem 1.
* `Clocks.lean`: Poisson clocks: distinct times a.s.; occupation of disjoint cells is Bernoulli.
* `PinTest.lean`: couple the cube with a finite yard on a time grid that contains all pin times; on
  the event that no cell has two rings the two agree; the grid mesh goes to 0. The boundary at all
  times needs no second limit (a site is held through a grid point).
* `Induction.lean`: induction on the number of space-time grid points without a pin.
* `Lattice.lean`: a.s. finite clusters on short time intervals, so `Carries` is a permutation; the
  cube and the grid agree on finite cycles.
* `ZeroOne.lean`: the event "some cycle is infinite" has probability 0 or 1 (cylinder
  approximation and a far shift).

## Removing the hypothesis (not attempted here)
OpenAI publishes a Lean proof of [H]: github.com/openai/math,
`lean/OAI/MathematicalPhysics/Heisenberg/` (about 150 files, 25,000 lines, Mathlib only, Lean
4.34.1, Apache-2.0). Porting it and changing the cycle weight from 2 to 1 (the table in the paper
lists the places; the pin test is replaced by `pin_test`) would give `ReturnEstimate`. This is the
route to an unconditional theorem.

## Reuse checked
`full-deck-cutoff` (interchange on products, spectral), AxiomMath/CycleCutoff (shuffle on a cycle),
reflection positivity libraries (not used by [H]): nothing needed here.
