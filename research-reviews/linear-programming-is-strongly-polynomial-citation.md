VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Second reading, of the page as changed on 2026-12-16 13:17. The first verdict was "wrong"; both its points are repaired.
- Compared the target with Theorem 1 in build/introduction.tex and the PDF: real A, b, c, the three kinds of answer, the bound 1 + rank A, polynomial bit length for rational input. Exact and unconditional. The number is now "Theorem 1" in all three places of the route.
- Credit now follows the paper: Megiddo, then Tarjan for real data (ICM 1983), then Smale.
- Lean: lean/docs/380.md covers rational programs. The route now also says that Lean gives an optimal pair of equal values and not strict complementarity; that agrees with the note.
- The sentence on games now has the conditions of the abstract (finite, turn-based, perfect information, deterministic moves).
- Not checked: the proof, the Lean files.
- Weakest point: for real data the count is in the model of exact real operations. The page says "exact arithmetic operations", which is enough.
