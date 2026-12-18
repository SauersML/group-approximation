# Aldous's walks on triangulations and on cladograms (in work)

This folder is a port and not finished: library files of a package in work. Nothing here is a claim yet.

The files come from the main branch of this repository, where they were written for Lean 4.32.0. Here they are being moved to
Lean and Mathlib 4.37.0. They are about the relaxation time of two random walks, one on the triangulations of a convex polygon and
one on cladograms. The two walks and the question behind the package are David Aldous's: *Mixing Times for the Branch-Rotation Chain
on Cladograms (or the Triangulation Walk)*, item 4 of "Some Open Problems", May 2003. The definitions of the statement are in
`Defs.lean`. The statement itself and the full text, with everybody whose work is used, come with the finished package.

* **Main theorems.** `SlowWalksOnTriangulations.slowerByAPower`, `SlowWalksOnTriangulations.cutAndGlueSlowerByAPower`,
  `SlowWalksOnTriangulations.aldousWalksSlowerByAPower`.

AI agents, directed by Sauers, wrote these files. No human expert has reviewed them.
