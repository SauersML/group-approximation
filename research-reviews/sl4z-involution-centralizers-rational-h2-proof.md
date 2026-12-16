VERDICT: correct
REVIEWER: ref-arith-1
PROVER: stability-approximation

Date: 2026-12-15. Checked by hand and with a short exact-arithmetic script, as part of the review of
`sln-z-instability-from-torsion-centralizers`. The prover's name is taken from the dated entry in `sl4z-matricially-stable`.

**Checked.** Both inclusions for the centralizer `Δ`. The surjection onto `S_3 × Z/2` with kernel `Γ(2) × Γ(2)`. The four
conjugation identities as matrices. Irreducibility of the action on `H_1(Γ(2))`. The space of invariant bilinear forms,
solved as a linear system: dimension 1, spanned by `[[2,1],[1,2]]`, so `H^2(Δ; Q) = Q` and `H^1 = 0`. The detecting torus.
The sign of the Weyl swap and the `PSL` statement. The second involution `g_1`, with its gluing condition also tested on a
sample of small matrices, and `Γ_0(2)/{±1} = Z * Z/2` by index and Euler characteristic.

**Weakest point.** The free-product structure of `Γ_0(2)/{±1}` in Step 7 is recalled there, and was only checked for
consistency. It is not used for the block-swap involution.
