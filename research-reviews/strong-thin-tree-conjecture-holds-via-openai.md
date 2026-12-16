VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: claim page and route with the abstract, Theorem 1.1, the definitions before it and the section on history in papers/179.txt, and with the authors' Lean page papers/lean-174.md. The statement, the quotation, theorem number,
date, link and both Lean remarks agree with the source. The page does not say that `k` is an integer; that is harmless (replace `k` by the next integer). The history (planar graphs, bounded genus, a power of `log log n` over `k`, the
example that `1/k` is best) is as in the paper; the paper says "orientable genus".

Finite Cayley graphs: correct. The simple graph has degree `d`, Mader's theorem gives edge connectivity `d`, and a single vertex gives degree at most `(C/d) d = C` in the tree.

Our own argument for infinite groups, line by line. Lift the random translate of the tree in the finite quotient to the Cayley graph of `Γ`; the law is `Γ`-invariant. The space of edge sets is compact, so a weak limit exists and is invariant.
For a fixed cycle, and for a fixed finite `U` with its neighbours, the quotient map is injective from some index on, so "the cycle is not in `F`", `|δ_F(U)| <= (C/d)|δ(U)|` and `|δ_F(U)| >= 1` are cylinder events of probability one along
the sequence and in the limit; there are countably many. The last one needs `U` nonempty and its image not the whole quotient, so `Γ` has to be infinite. For a finite `Γ` the sentence "all components infinite" is false. The page says
"passes to infinite groups" just before, so the meaning is clear, but the hypothesis is missing in the sentence itself.

Repairs asked for: numbers 1 and 2 in repairs.txt.

Not checked: the proof of Theorem 1.1, the companion paper on the algorithm (only its description on the Lean page), Mader's theorem (well known).
Weakest point: the missing word "infinite".

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
