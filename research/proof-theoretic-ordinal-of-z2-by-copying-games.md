---
rg: 2
id: proof-theoretic-ordinal-of-z2-by-copying-games
kind: claim
title: "Reported: a copying game on finite triangles of numbers has the proof-theoretic ordinal of full second-order arithmetic as its order type, and Pi^1_n comprehension proves that all plays from a given triangle end exactly when its height is at most n+1 (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[An ordinal analysis of full second-order arithmetic Z_2](https://github.com/elliotglazer/astra-6-3-math/tree/z2-ordinal-analysis-v1.1.0/z2-ordinal-analysis)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `z2-ordinal-analysis-v1.1.0`, 16 December 2026, 129 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated. Readers asked questions about earlier drafts and AI systems reviewed them; the release was checked only by its author, that is, by the system that wrote it, and it claims no independent review. The project has 210 Lean files. They check parts: the step from a proof to a smaller matrix, the ranks of the triangles, and the comparison with the ordinal, for which they import theorems of Goucher and hzy. The paper says that there is no complete formal proof. What `Π^1_n` comprehension proves, and what primitive recursive arithmetic verifies, is argued on paper only. We did not run Lean and did not read the Lean files.

**What we checked** (16 December 2026). We read the introduction, the first theorems, the section on the scope of the formal proofs, the descriptions of the Lean folders and the release record, all at the tag. The paper has many more results that are not on this page. We did not check the proof.

**What was known, and by whom.** That the proof-theoretic ordinal of `Z_2` is the order type of the fourth Bashicu matrix system is due to A. P. Goucher ([Lean sources](https://github.com/apgoucher/z2_eq_bm4)), the version for the levels of comprehension to hzy ([Lean sources](https://github.com/hzyhhzy/proof-theoretic-ordinal-results)); see [MathOverflow 518288](https://mathoverflow.net/questions/518288). The paper gives both credits itself. It adds the game, direct arguments and the statements on single triangles.

## Statement

**The game.** A *triangle* is a list of vertices `0, …, b` with a natural number `A(x,y)` for every pair `x < y`. Its height is the largest of these numbers. A move deletes the last vertex `b`, or it does the following: choose `a < b`, `k < A(a,b)` and `v ≥ 1`, keep the vertices before `a`, and append `v + 1` copies of the block from `a` to `b - 1`. Numbers inside a copy, and between the kept part and a copy, stay as they were. Between `x` in an earlier copy and `y` in a later one the new number is the minimum of `k`, `A(x,b)` and, if `y ≠ a`, `A(a,y)`.

1. Every play ends. So every triangle has an ordinal rank, and the ranks are exactly the ordinals below one ordinal `α`.
2. `α` is the proof-theoretic ordinal of full second-order arithmetic `Z_2`: the supremum of the order types of primitive recursive linear orders that `Z_2` proves to be well-orders.
3. The finite plays from all triangles, in a natural primitive recursive linear order, also have type `α`, and so has the fourth Bashicu matrix system.
4. Let `n ≥ 1`, and let `α_h` be the rank of the triangle with two vertices and the number `h + 1`. The proof-theoretic ordinal of `Π^1_n-CA_0` is `α_{n+1}`. For a fixed triangle, `Π^1_n-CA_0` proves that all plays from it end if and only if its height is at most `n + 1`.
