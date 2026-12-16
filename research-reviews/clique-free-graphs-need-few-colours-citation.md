VERDICT: correct
REVIEWER: cite-oa-3-reader-4
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:43:08.
- Compared with the definitions, the main theorem, the corollary and the historical part of the introduction, with OpenAI's list (family 184) and with the Lean note. Exact: r >= 4, constants that depend only on r, maximal degree at least D_r, the rounding up, the corollary for a subgraph that need not be induced. The order between the three chromatic numbers is right. The title says no more than the corollary, which holds for large D.
- Checked by hand, the one line for the corollary: the complete graph on max(4, |F|) vertices contains F, so a graph without F has no such clique. Right; it is the paper's own proof.
- Checked by hand, the remark on sharpness: a graph of girth larger than |F| contains no F when F has a cycle. The paper says the same and cites it.
- Lean: the note covers only the independent sets, for every r >= 4, with average degree d >= 2. The route says so, and that the theorem on colouring is not covered.
- Credits: Johansson and Bernshteyn (2019) with the factor log log D, Alon, Krivelevich and Sudakov (1999) for F that is bipartite after one vertex is removed, and Dhawan, Janzer and Methuku for three colours and ordinary colouring agree with the paper.
- Not checked: the proof, the Lean files.
- Weakest point: none that matters; the route leaves out "r >= 4" in the Lean sentence, which is harmless.
