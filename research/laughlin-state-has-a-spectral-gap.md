---
rg: 2
id: laughlin-state-has-a-spectral-gap
kind: claim
title: "In Haldane's model with the full V_1 interaction on large spheres, every state orthogonal to the Laughlin state at filling 1/3 has energy at least 1/25 (OpenAI)"
---
**ESTABLISHED (literature import)** by `laughlin-state-has-a-spectral-gap-via-openai`. The theorem is due to
OpenAI, [*A Fock-space inequality and the Laughlin spectral gap*](https://github.com/openai/math/tree/main/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026), 24 September 2026.

**In plain words.** Electrons on a surface in a strong magnetic field can form a very stable common state, for which Laughlin wrote down a formula. Its stability is explained by a gap: every state orthogonal to it costs at least a fixed energy, no matter how many electrons there are. This is now proved for electrons on a large sphere and for a simplified force: two electrons pay the price 1 if their relative angular momentum has the smallest value that
is possible for electrons, and nothing otherwise.

**Statement.** For an integer `Q >= 1` let `U` be the irreducible representation of `SU(2)` of dimension `Q + 1`. On the exterior power of degree `N` of `U` let `H` be the sum over all pairs `i < j` of the projections onto total spin `Q - 1` of the factors `i` and `j` (and `H = 0` for `N = 0, 1`).
1. Let `0 < c < 4616733319001/10^14`; this number is larger than `1/25`. If `Q` is large enough, depending only on `c`, then `H^2 >= c H` for every `N`. So no eigenvalue of `H` lies strictly between `0` and `c`.
2. If `N` is large enough and `Q = 3(N - 1)`, the kernel of `H` is the line spanned by the Laughlin state, the product of `(u_i v_j - u_j v_i)^3` over all `i < j` (with `U` as the homogeneous polynomials of degree `Q` in `u, v`), and `H >= 1/25` on its orthogonal complement.

**History, as told in the paper.** The model is due to Haldane; Haldane and Rezayi had numerical evidence for the gap. The states of energy zero were studied by Trugman and Kivelson and by others. Nachtergaele, Warzel and Young, and Warzel and Young, had uniform gaps for models in which only a part of the interaction is kept.

**What it gives us.** No page here depends on it yet.

**Not said.** It is not said how large `Q` or `N` must be. Fillings other than `1/3` have no statement of their own; for them part 1 only says that positive energies are at least `c`. If there is no state of energy zero, this bounds the lowest energy from below, but it gives no gap between the two lowest energies. The paper also has a version for the plane (Corollary 7.1): for every `N >= 2` positive energies are at least `4616733319001/10^14`. This proves one case of a conjecture in a survey of Rougerie. By OpenAI's list, a later paper of 5 October 2026 treats weak disorder; we have not read it.
