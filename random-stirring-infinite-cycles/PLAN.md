# Plan and map

Source: `research/random-stirring-has-infinite-cycles-from-dimension-three.md`, its proof page and
`papers/random-stirring/random-stirring.tex`. [H] = OpenAI, *Spontaneous magnetization in the quantum
Heisenberg ferromagnet*, with its Lean proof, openai/math commit
`0364b3e06d1c3b91010358658966a9ae79491f15`.

## Own files
* `Defs`, `Challenge`, `Solution`: statements and results.
* `NegDep`, `Yard`: the inequality for first returns (theorem 1).
* `Clocks`, `PinTest`: theorem 2.
* `Heisenberg/WeightOnePin`: the pin test for the layers, from theorem 1.
* `Bridge`: layers to Poisson clocks; the bound in a cube.
* `Lattice`, `ZeroOne`, `Main`: from cubes to `Z^d` (theorem 3).

## The ported files, by section of [H]
* Section 2, marks: `CycleWeights`, `ExposedEnergy`.
* Section 3, pin test: `SimultaneousPins`, `PinDensity` (definitions only, see below).
* Section 4, exposed paths and returns: `DeterminantExposure`, `FirstReturns`, `ConditionalMoments`,
  `ExchangeDeterminants`, `ExchangeCycles`, `FiniteHistories`, `LayerExposure`, `HittingKernels`,
  `HittingEnergy`, `ReturnConditioning`, `LayerEnergy`, `KilledContractions`, `QuietSweeps`.
* Section 5, sparse obstacles: `SparseCrossings`, `SpatialClocks`, `ClockInsertions`,
  `ClockWitnesses`, `HistoryMarginals`, `CrossingTails`, `LatticeRegularity`, `LayerRegularity`,
  `ClockTails`.
* Section 6, flows: `LatticePaths`, `LatticeCuts`, `LatticeHulls`, `HullComponents`, `HullRouting`,
  `RegularComponents`, `RoutedNetworks`, `NetworkEnergy`, `LatticeFlows`, `FlowRouting`,
  `FlowCongestion`, `SparseEnergy`, `RegularKernels`.
* Section 7, leakage and bootstrap: `RoutedDissipation`, `WeightedLeakage`, `MeanLeakage`,
  `RoundEnergy`, `CyclicEnergy`, `HoleReturns`, `AveragedEnergy`, `CutContractions`,
  `ScheduledResiduals`, `ReversedExposure`, `PeriodicLeakage`, `PolynomialLimits`,
  `TwoEndedReturns`, `PinBridge`, `RegularPin`, `BootstrapMeshBounds`, `PeriodicReturnEstimate`,
  `BootstrapParameters`, `MeshPin`.

## What changes at weight one
Definitions (`2 ^ missingCount` becomes `1 ^ missingCount`):
`Exposure.layerWeight` (`CycleWeights`), `Pin.pinPartition` and `Pin.pinDensity`
(`SimultaneousPins`), and the same weight written out inside the statements or proofs in
`AveragedEnergy`, `CutContractions`, `HoleReturns`, `LayerEnergy`, `LayerExposure`,
`PeriodicLeakage`.

Lemmas whose proof changes:
* `Cycle.weight_swap_le` (`ExchangeCycles`): now immediate.
* `Pin.finite_pin_induction` (`TwoEndedReturns`): takes the pin test as a hypothesis instead of
  stability of the permutation symbol.
* `Bootstrap.mesh_pin_bound` (`MeshPin`): gets the pin test from `wiring_pin_test`.

Removed: stability of polynomials and splicing (`StablePolynomials`, `StableSections`,
`PinSymmetrization`, `PermutationSymbols`, `PinSplicing`, `StablePinLaw`), and the end of
`PolynomialLimits`, `SimultaneousPins`, `PinDensity`. This is the only part of [H] that needs weight
two. The files on spin operators and states are not used.

Every other bound of [H] goes through as printed: constants such as `2 p` in the factorial bound
are still true at weight one.

Not about the weight: `choose_parameters` (`BootstrapParameters`) and `mesh_pin_bound` now hold for
every large time `s` with `p = s ^ (-10/11)`, not for one, which gives the rate in theorem 3.
For Lean 4.37 the only proof changes were the case name in strong induction.
