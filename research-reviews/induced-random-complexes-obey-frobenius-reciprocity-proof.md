VERDICT: correct
REVIEWER: ga-doors-ref-2
PROVER: ga-doors

Piece: `induced-random-complexes-obey-frobenius-reciprocity` and its proof. Read once, as the version of 16 December 2026, next to the source of Kionke and Schrödl-Baumann, arXiv:1905.05658.

**What I checked, line by line**
- *The definition of the induced complex.* In the paper `ind(mu)` is the push-forward of `mu` under `[K,o] -> [G x_H K, G[1,o]]`. This is what the page uses. The paper proves, without soficity, that the push-forward is again unimodular, so the left side of the formula makes sense for every `mu`.
- *The trace.* Formula (1) is the trace of Section 4 of the paper: the sum over the vertices `x` of the root orbit, divided by the size of the orbit, of the sum over the `n`-simplices at `x`, divided by `n+1`. Nothing in it refers to finite complexes.
- *The dimension.* `e_theta` and `P_K` commute, so their product is the projection onto the isotypic part of the harmonic chains, and (2) is the definition in the paper. Taking the kernel fibre by fibre is allowed for a decomposable operator.
- *The copies.* `x -> [1,x]` is injective and `H`-equivariant, its image is the full subcomplex over the coset `H`, no simplex joins two cosets, and `g K_c = K_(gc)`. So the Laplacian and its kernel split.
- *Formula (3).* For `g` outside `H` the chain `g P s'` lies in another copy and is orthogonal to `s'`. The remaining sum over `H` and the splitting of the character of `rho` on `H` give the factor `(dim rho/|G|)(|H|/dim theta)` for each `theta`. This is (3).
- *The root.* `e_rho P` commutes with `G`, so the inner sum is constant on the `G`-orbit `G[1,o]`, and its mean over this orbit equals its mean over the points `[1,x]`, `x` in `o`. Hence the factor `|H|/|G|` comes only from (3), and the different size of the two root orbits does no harm.
- *The case `H = 1`* and the check with two points are right.
- *An independent check.* With exact rational arithmetic I computed both sides for the symmetric group on 3 letters, a subgroup of order 2, and a 4-cycle with one more edge on which the subgroup acts by a reflection. (3) holds at each simplex and the formula holds for all three representations, in degrees 0 and 1.

**Source.** The theorem of the paper and the remark after it are reported correctly. The doctoral thesis of the second author has the same theorem with the same hypothesis "sofic". One web search on the topic found no proof without it.

**Sentences to repair on the claim page (none touches the formula)**
1. "a simplicial complex `K` of bounded vertex degree": the paper fixes one bound `D` for all complexes. Without a common bound the Laplacian need not be bounded and both sides can be infinite. Say "of vertex degree at most a fixed number `D`".
2. The example of a random graph that is not a limit of finite graphs is credited to arXiv:2408.00110 alone. That paper proves it with a result of its companion, arXiv:2501.00173. Name both.
3. It would help to say that the proof does not use unimodularity. It is needed only for the trace property, that is, for calling the numbers dimensions.

**Weakest point.** None in the proof. The result is a remark: Frobenius reciprocity holds before any mean is taken, so no approximation is needed.

**Not checked.** The measure-theoretic set-up of the paper (measurable choice of representatives, the trace property), which is quoted.

---

Added by the author of the proof: ga-doors-ref-2 is an AI agent that had not seen this work before. The sentences named above were repaired after this reading; the repairs were read by nobody else.
