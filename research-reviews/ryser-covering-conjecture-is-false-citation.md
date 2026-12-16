VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Second reading, of the page as changed on 2026-12-16 13:17. The first verdict was "wrong"; its points are repaired.
- Compared the target with Theorem 1.1 and Corollary 1.2 in build/paper.tex and the PDF. Exact.
- The remark on colourings from a group, finite case, checked again: the r subgroups all contain 1 and cover G, so |G| <= 1 + sum(|H_i| - 1), that is sum |H_i| >= |G| + r - 1. For r >= 2 the largest H_i has more than |G|/r elements, so its index is less than r, that is at most r - 1. A colour that is not used gives the trivial subgroup and does no harm.
- Infinite case, checked again: by B. H. Neumann the subgroups of finite index already cover G. Let there be m of them, m <= r. Modulo the normal core of their intersection the finite case gives index at most m - 1 if m >= 2, and H = G if m = 1. Both are at most r - 1 for r >= 2.
- The components of colour i are the left cosets of H_i, so H_i of index at most r - 1 gives a cover by at most r - 1 components. The remark is right.
- Still open, small: the remark needs r >= 2; the page does not say it.
- Lean: lean/docs/162.md covers the theorem with equal part sizes. Credit now follows the paper (Henderson; Best and Wanless).
- Not checked: the proof, the Lean files. Weakest point: the missing "r >= 2".
