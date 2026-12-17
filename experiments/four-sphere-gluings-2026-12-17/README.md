# Closed four-manifolds glued from two copies of (pair of pants) x (pair of pants)

Status: an experiment, nothing is claimed here.

The manifolds have Euler number 2. Twelve boundary faces S^1 x (pair of pants) are matched in six bars, and the remaining three-tori are filled by T^2 x D^2. The question is which gluings are homotopy four-spheres, and whether these have a handle decomposition without 3-handles.

- `fam.cpp`: random gluings under conditions on the caps, first homology, quotients onto A5 and PSL(2,7), coset enumeration. It tests itself on known groups at the start.
- `build2.py`: an explicit triangulation of a gluing. The caps are folded away; that this is always possible checks the matching rules.
- `check.py`: orientation, Euler numbers of the vertex links and first homology, independent of Regina.
- `morse.cpp`: random discrete Morse functions in both directions. A critical vector with third entry 0 (no critical 3-cell) is an exact certificate, not a heuristic.
- `job2.py`: the steps after the search, with Regina.
- `run.sh SECONDS TRIES COSETS SEED TOTAL`: everything in one go.
