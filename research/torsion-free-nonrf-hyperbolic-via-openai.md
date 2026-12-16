---
rg: 2
id: torsion-free-nonrf-hyperbolic-via-openai
kind: route
title: OpenAI's marked-line triangle complex has a torsion-free hyperbolic fundamental group that is not residually finite
target: torsion-free-non-residually-finite-hyperbolic-group
requires: []
---

**By citation.** Checked 2026-12-15.

- OpenAI, *A torsion-free hyperbolic group that is not residually finite*, 23 September 2026.
  https://github.com/openai/math/blob/main/preprints/a-torsion-free-hyperbolic-group-that-is-not-residually-finite-September-23-2026/paper.pdf
  Preprint, not refereed.
- **Formalised in Lean** by the same source: `OAI.Release075.main` in `lean/OAI/GroupTheory/Hyperbolic/Main.lean` of the same repository
  (read at commit `d8a83e95f2784780115951f4e26343f0de305676`). The statement is: there is a group that is torsion-free, has a finite
  generating set whose Cayley graph is connected with uniformly thin geodesic triangles, and is not residually finite. It was read
  here, not rebuilt.

**Statement.** Theorem 1.1: "There exists a torsion-free word-hyperbolic group that is not residually finite."

**Method, as the paper describes it.** Fix a large `r`. Through each point of a grid `S^20` (its mark) take a line in a random direction over a
large prime field, then prune, so that the incidence graph of points and lines, with each line's own mark omitted, has large girth
and large degree outside a small set of points. Each line carries an `r x r` array of edges `V -> W`, and triangles through a third
vertex `O` tie the arrays together along product coordinates on two blocks of lines at each point outside that small set. Link lengths make the
fundamental group torsion-free and hyperbolic, and make every four-edge loop given by two rows and two columns of one array
nontrivial. The prime, the lines and the complex are fixed before any finite quotient is considered. Suppose all these finitely many loops survived in one finite quotient.
In its regular representation each array has large rank, over the reals and, by Hadamard's inequality, over the prime
field, while the sum of the arrays at each good point has small rank. Interpolation at the marks writes minus the direct sum of the arrays as the sum, over all
points, of a matrix of rank at most one tensored with the sum of the arrays at that point. With `N` lines, `m` points, exceptional
set `E` and a quotient of order `D`, this gives `NrD/4 <= 2mD + r|E|D`, against the choice `Nr/4 > 2m + r|E|`. So one fixed
loop dies in every finite quotient. The proof does not say which.

**The geometry is standard.** With hyperbolic triangles of angles `pi/2, pi/7, pi/7` the link bounds make the complex locally CAT(-1), so the conclusion does
not rest on the paper's own geometric argument in its Sections 3 and 4.

**Also there.** Corollary 1.2: `G` is not linear over any field; one nontrivial element dies in every finite-dimensional
representation over every field.

**Relation to the nonsofic group.** Sandhu and Thom (`nonsofic-hyperbolic-via-sandhu-thom`) made this rank argument work for
approximate permutation actions, with explicit lines. That gives a second proof of the target, with an explicit group, but by the same
method. Douglas and Mghirbi, https://github.com/Apsiape/hyperbolic-group-not-sofic (preprint, not refereed), report a proof that OpenAI's
group itself is not sofic; their paper was not read here.

**How far this was read.** The agent that landed this entry read the introduction and the formal statement. The referee read the
whole paper, checked Section 2 line by line, and checked the definitions in the Lean statement. The Lean proof was not rebuilt.
