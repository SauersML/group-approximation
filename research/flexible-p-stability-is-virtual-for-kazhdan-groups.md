---
rg: 2
id: flexible-p-stability-is-virtual-for-kazhdan-groups
kind: claim
title: "For groups with property (T), flexible stability in permutations passes to groups that contain the group with finite index, and to its subgroups of finite index"
distinct_from:
  permutation-stability-not-inherited-by-finite-index: "That is an amenable group which is stable while a subgroup of index two is not. Under property (T) this cannot happen for flexible stability, and the converse direction, which is left open there for general groups, holds."
  finite-index-correction-is-equivalent-for-kazhdan-groups: "That is the analogous statement for matrices and the normalized Hilbert-Schmidt norm."
  kazhdan-almost-centralizers-round-in-finite-actions: "That rounds one permutation that almost commutes with a finite action. Here one permutation for each coset is rounded, twisted by conjugation, and the rounded maps are put together to an action of the larger group."
---

**Statement.** Let `G` be a countable group with property (T), and let `H` be a group that is commensurable with `G`, that is, some subgroup of finite index in `H` is isomorphic to a subgroup of finite index in `G`. Then `G` is flexibly P-stable if and only if `H` is.

*Flexibly P-stable* means: for every sequence of maps `σ_n : G -> Sym(V_n)`, `V_n` finite, that is multiplicative up to `o(|V_n|)` points for each pair of elements, there are finite sets `V'_n` containing `V_n` with `|V'_n|/|V_n| -> 1` and true actions of `G` on `V'_n` that agree with `σ_n` up to `o(|V_n|)` points for each element.

**Why it is useful.** Thom's theorem (arXiv:2612.24298v1, Theorem A, a preprint) is about the groups `SL(d,Z)`, `d >= 6`, and `Sp(2g,Z)`, `g >= 5`, themselves. With the statement it holds for every group commensurable with one of them, for example for `GL(d,Z)`, for `SL(d,Z)` extended by the inverse transpose, and for all their subgroups of finite index. The symmetry group of a Cayley graph of `SL(d,Z)` is often such a larger group, and this is how the statement is used in `finite-pictures-of-sl6z-are-arithmetic`.

**What was known.** Going down is due to Ioana, arXiv:1909.00282v3, Lemmas 3.2 and 3.3: very flexible P-stability passes to subgroups of finite index, and for groups with property (tau) it is the same as flexible P-stability. For going up we found no source, in this repository or in one web search on 16 December 2026. The method, to round almost invariant sets with property (T), is standard. Without property (T) going up is open as far as we know, and going down is false (`permutation-stability-not-inherited-by-finite-index`).

**Status.** Written proof by an AI agent (`round-the-graphs-of-coset-representatives`), checked by one AI reader. No human expert and no proof assistant has checked it.
