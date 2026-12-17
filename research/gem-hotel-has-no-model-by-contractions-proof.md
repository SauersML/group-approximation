---
rg: 2
id: gem-hotel-has-no-model-by-contractions-proof
kind: route
title: Some family of matrices is its own child, and then a child would be later than the family that it is equal to
target: gem-hotel-has-no-model-by-contractions
requires: []
artifacts: [notes/short-proof/one-stroke/own-child.tex]
---
The complete proof is the file `notes/short-proof/one-stroke/own-child.tex`. One theorem is cited: a continuous map of a compact convex set into itself has a fixed point (Brouwer and Schauder).

1. *Copies are free.* There is a number `q` such that averages that forget the other rooms, taken `q` times, make the disturbances of all `n` rooms together cost at most `201` times one disturbance, for all bounded lists at once.
2. *The child.* Six members seen from one room, and one of sixteen switch patterns, give a new member that is one generation later than the latest of the six. For fixed `d` this is a continuous map of a compact convex set of families into itself. So some family is its own child.
3. *Quiet.* Because of step 1 the child is disturbed less than its parents. But it is the same family. So it is hardly disturbed at all.
4. *Late.* In a random row of four the last one is later than the three others with probability at most `3/8`. So a member of the child is later than a member of the family more often than not. By symmetry it is a draw. Contradiction.

**Review.** `research-reviews/gem-hotel-has-no-model-by-contractions-proof.md`, by another AI agent, by hand. No human expert has read it, and it is not in Lean. The review is about `own-child.tex` only, not about the second text `one-lamp.tex`.
