# Progress

## Current goal: make `PullbackDensity` compile

The proof of `Lib.Taut.PullbackDensity` is written (`Pullback/Final.lean`, theorem
`pullbackDensity`); the work left is fixing CI errors, layer by layer.

Route (von Neumann dimension counted in `l^2`, no crossed product):
1. `Pullback/{Ell,Tuples,Proj,Dim,Field,Geo,Cuts,Density}.lean`: discrete density: every cocycle of
   the Rips complex of the source is a limit of coboundaries and pulled back target cocycles.
2. `Pullback/{Theta,ThetaMeas,Contract,Instance,Post,Lattice}.lean`: the cochain maps of the natural
   maps, and the data of the coupling fed to 1.
3. `Pullback/{Poincare,MeasGlob,Approx}.lean`: Whitney forms of target cocycles are test forms, and
   the global homotopy turns the discrete approximation into one of the form.

`Dimension/{Chase,Kernel,Cochain,Crossed,Hull}.lean` are from an earlier route and unused.

After it compiles: drop the hypotheses in `Solution.lean` (use `pullbackDensity`), state the four
theorems with `sorry` in `Challenge.lean`, update the comparator file, `formalization.yaml`,
`README.md`, then `[build-only]` and `[preflight]`.

## State
No `sorry`, no `axiom`. The four theorems of `Solution.lean` still take the hypothesis.

## Done
* `Reduction/`: isometries from nonzero degrees, orientation, rigidity, tautness, bridge.
* `Density/Wedge.lean`: the pairing of middle degree forms; determinant rule; determinants of
  functionals.
* `Density/Stokes.lean`: exact compactly supported forms pair to zero with closed forms, also with
  pullbacks by `C^1` maps.
* `Density/Unfold.lean`, `Density/Degree.lean`: nonzero degree from density (`degree_ne_zero`).
* `Density/Test.lean`: the two forms for `ℝ` and `ℂ`.

