---
rg: 2
id: gem-ten-moves-defeat-three-imitations-pf
kind: route
title: Some list of matrices is its own child, but a child is later than its parents
target: gem-ten-moves-defeat-three-imitations
requires: []
artifacts: [notes/short-proof/one-stroke/ten-moves.tex]
---
The complete proof is the file `notes/short-proof/one-stroke/ten-moves.tex`. It cites only Brouwer's fixed point theorem.

1. *From the group to matrices.* If there were an imitation, there would be one in which the sign flip `c` is the number `-1`. This covers all three rulers at once.
2. *Copies are free.* A program that runs in all rooms at once feels the disturbances of all rooms at right angles. So by Pythagoras one disturbance pays for all.
3. *The child.* Every list of matrices has a child: multiply two members, hang a switch on the product or not, and look at it from very many rooms. The child is quieter than the list.
4. *A fixed point.* Matrices have a finite size. So some list has the same quadratic form as its child. It is quiet, and every family tree in it ends.
5. *The contradiction.* A new member comes one generation after the later one of its two parents. So in a fair draw of two members the first is later in more than 0.52 of all cases, up to an error that tends to 0. But both come from the same list, so it can be at most one half.

**Review.** `research-reviews/gem-ten-moves-defeat-three-imitations-pf.md`, by another AI agent, by hand. No human expert has read it, and it is not in Lean.
