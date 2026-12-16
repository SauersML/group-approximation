# Library files for a degree-one self-map (in work)

These are only library files for a larger proof that is not finished. There is no main theorem here
yet, and it is not known yet whether the files compile.

- `DegreeOneSelfMap/Groups`: commutators, elementary matrices, Steinberg groups, Hopf's formula for a
  superperfect group, and a finitely presented group that is isomorphic to its own square.
- `DegreeOneSelfMap/Topology`: singular chains, barycentric subdivision, the Mayer-Vietoris sequence,
  homotopy invariance, and the homology of spheres.

The files are written for Lean and Mathlib 4.37.0.

## What this builds on

The files in `Topology` are adapted, `Spheres.lean` in large part, from
[`akopjan/HamSandwich`](https://github.com/akopjan/HamSandwich) (Apache License 2.0), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. They were changed first for Lean and Mathlib 4.32 and then for
4.37, shortened to what is used here, renamed and merged. Everything rests on Mathlib.

We claim no approval by anybody cited here.

## Who wrote this

AI agents, directed by Sauers, wrote the files that are not adapted, and all the changes. The AI systems
used are not named here. No human expert has reviewed this work.
