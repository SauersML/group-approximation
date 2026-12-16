VERDICT: correct
REVIEWER: cite-oa-3
PROVER: ga-logic

READ: 2026-12-16, against the TeX source, PROJECT, README, RELEASE and the descriptions of the Lean folders at the tag `z2-ordinal-analysis-v1.1.0`, the page as repaired at 16:34.

**The move.** Compared with the free rule of the introduction, case by case: `a < b`, `k < A(a,b)`, `v ≥ 1`, the kept part before `a`, `v + 1` copies of the block from `a` to `b - 1`, unchanged numbers inside a copy and from the kept part, and both cases of the minimum. It agrees.

**Compared.** Points 1 to 4 with the theorems "Orders and individual cuts" and "Comprehension levels": the ranks as an initial segment, primitive recursive linear orders in the definition of the ordinal, the type of the order of plays, `α_h` as the rank of the triangle with two vertices and the number `h + 1`, `n ≥ 1`, and height at most `n + 1` for a fixed triangle. All agree.

**Lean.** Compared with the section "Scope of the formal verification": the checked parts, the imported theorems of Goucher and hzy, and the parts that are argued on paper only. The page claims no more than that section. The tree has 210 Lean files.

**One repair.** The status now mentions the questions of readers and the AI reviews of earlier drafts.

**Also compared.** The credits to A. P. Goucher and hzy with the paper and with MathOverflow 518288.

**Not checked.** The proof and the Lean files.
