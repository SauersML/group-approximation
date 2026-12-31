# Progress

## State
The four theorems of `Challenge.lean` are proved in `Solution.lean`, with no hypothesis. No `sorry`
outside `Challenge.lean`, no `axiom`. Preflight is green at afd653bb3f (run 53010203286). Not submitted.

Route for density of pullbacks (von Neumann dimension counted in `l^2`, no crossed product):
1. `Pullback/{Ell,Tuples,Proj,Dim,Field,Geo,Cuts,Density}.lean`: discrete density: every cocycle of
   the Rips complex of the source is a limit of coboundaries and pulled back target cocycles.
2. `Pullback/{Theta,ThetaMeas,Contract,Instance,Post,Lattice}.lean`: the cochain maps of the natural
   maps, and the data of the coupling fed to 1.
3. `Pullback/{Poincare,MeasGlob,Approx,Final}.lean`: Whitney forms of target cocycles are test
   forms, and the global homotopy turns the discrete approximation into one of the form.

`Dimension/{Chase,Kernel,Cochain,Crossed,Hull}.lean` are from an earlier route and unused.

## Done
* `Reduction/`: isometries from nonzero degrees, orientation, rigidity, tautness, bridge.
* `Density/Wedge.lean`: the pairing of middle degree forms; determinant rule; determinants of
  functionals.
* `Density/Stokes.lean`: exact compactly supported forms pair to zero with closed forms, also with
  pullbacks by `C^1` maps.
* `Density/Unfold.lean`, `Density/Degree.lean`: nonzero degree from density (`degree_ne_zero`).
* `Density/Test.lean`: the two forms for `ℝ` and `ℂ`.

