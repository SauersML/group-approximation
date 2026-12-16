---
rg: 2
id: stw99-problem-lxxi-by-open-resolutions
kind: route
title: "Problem LXXI: an open map from a locally compact Polish space, then the theorem of Harnisch and Kirchberg"
target: stw99-problem-lxxi-dini-primitive-spectra
requires:
  - dini-spaces-are-open-images-of-polish-spaces
  - harnisch-kirchberg-primitive-space-realization
---
Let `X` be a Dini space: second countable, locally quasi-compact, sober, T0. If `X` is empty, take the zero algebra.

1. By `dini-spaces-are-open-images-of-polish-spaces` there are a locally compact Polish space `P` and a continuous open map `π` from `P` onto `X`.
2. The map `U -> π^-1(U)` from the open sets of `X` to those of `P` has the properties (I) to (IV) in `harnisch-kirchberg-primitive-space-realization`. (I) and (IV) hold because `π` is onto, and (III) holds for every map. For (II) let `W` be the interior of the intersection of the sets `π^-1(U_i)`. Since `π` is open, `π(W)` is open, and it lies in every `U_i`. So `W` lies in `π^-1` of the interior of the intersection of the `U_i`. The other inclusion is continuity.
3. So by `harnisch-kirchberg-primitive-space-realization` the space `X` is homeomorphic to the primitive ideal space of a separable nuclear C*-algebra. This answers part (1) with yes, and part (2) as well, since this algebra is separable. The survey says the same after the problem: part (1) is a question of topology, and a yes to it gives a yes to part (2).

**What rests on what.** Step 1 is a theorem of X. Peng whose proof was read by two AI agents, not by a human expert. The theorem in step 3 is quoted; its proof was not checked here.
