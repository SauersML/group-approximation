---
rg: 2
id: grothendieck-homotopy-hypothesis
kind: claim
title: "Grothendieck's weak infinity-groupoids describe the same homotopy theory as spaces (OpenAI)"
---
**ESTABLISHED (literature import)** by `grothendieck-homotopy-hypothesis-via-openai`. The theorem is due to
OpenAI, [*The Grothendieck homotopy hypothesis via elementary expansions*](https://github.com/openai/math/tree/main/preprints/The-Grothendieck-homotopy-hypothesis-via-elementary-expansions-September-24-2026), 24 September 2026.

**In plain words.** Points of a space, paths between points, deformations of paths, deformations of deformations, and so on: these
data form an algebraic object, an infinity-groupoid. Grothendieck proposed to define such objects by pure algebra and expected that
they know everything about the space that does not change under
deformation. With his definition, made precise by Maltsiniotis and Ara, this is now proved.

**Statement.** Let `C` be any Grothendieck coherator, in the convention of Ara and Henry. (A coherator is a list of the operations that
an infinity-groupoid must have.)
1. *Henry's pushout conjecture.* If `X` is an infinity-groupoid built by attaching cells, and one attaches to a cell `a` of `X` a new
   cell of the next dimension that starts at `a` and ends at a new cell, then the inclusion of `X` into the result is a weak equivalence.
2. The infinity-groupoids for `C` have the canonical semi-model structure, and it is Quillen equivalent to that of spaces. In
   particular the homotopy theory does not depend on the choice of `C`.

**History, as told in the paper.** Henry had shown that part 1 implies part 2. In dimension three Lanari had the semi-model structure, and
Henry and Lanari the comparison with spaces. A paper of Taylor (2026) still has a form of the pushout conjecture
as a hypothesis. For strict infinity-groupoids the statement is false: the simply connected types that
they give are products of Eilenberg--Mac Lane spaces.

**What it gives us.** No page here depends on it yet.

**Not said.** Other definitions of weak infinity-groupoids are not compared in the theorem.
