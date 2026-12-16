---
rg: 2
id: artin-complex-of-5-3-3-3-is-contractible
kind: claim
title: The Artin complex of the compact hyperbolic Coxeter 4-simplex path [5,3,3,3] is contractible
distinct_from:
  artin-complexes-of-5333-and-533-11-are-contractible: that is the conjunction of this case with the tree [5,3,3^{1,1}]; this is the path [5,3,3,3] alone.
  artin-complex-of-5-3-3-11-is-contractible: that is the branched tree, which reduces to H_4 upward flagness; this is the path with an end label 3, where no order-based Haettel criterion is known to apply.
---

**ESTABLISHED (2026-12-16)** by `artin-complex-of-5333-via-k-pi-1`. It follows from the K(π,1) theorem of OpenAI, [*Harmonic heights and the Artin K(π,1) conjecture*](https://github.com/openai/math/tree/main/preprints/Harmonic-heights-and-the-Artin-K-pi-1-conjecture-September-23-2026), 23 September 2026, through `artin-complex-contractible-when-coxeter-group-infinite`. A direct proof is not known here. What follows was written before we knew this.

Let `Λ = [5,3,3,3]`, the path `s_1 −5− s_2 −3− s_3 −3− s_4 −3− s_5`. Then the Artin complex `Δ_Λ`
is contractible.

This is the case Huang lists as exceptional (arXiv:2405.12068, Conjecture `conj:exceptional`),
together with `F̃_4`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8` and `[3,5,3]`.

## Attempts

- **Haettel's criterion along the path order fails.** At a vertex of type `ŝ_3`, the upper set is
  the `A_2` complex on `{s_4, s_5}`, a bipartite graph of girth 6. An embedded hexagon is a
  non-flag triple. The reversed order fails symmetrically, and the relation is a partial order
  only for the two path orders. Recorded on `artin-complexes-of-5333-and-533-11-are-contractible`.
