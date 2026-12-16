VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Compared the target with Theorem 1.1 (Three separations) in build/intro.tex and with the PDF: VF < VBP < VP < VNP over every field, unconditional, all strict. The paper proves the whole title, not a part. The number 1.1, the date and the PDF path are right.
- The three examples and the grid bound n^(c (log n)^(1/12)) match the table in the theorem. The page now says "for all large n", as the theorem does.
- Lean: lean/docs/379.md says the three strict inclusions over every field are proved and the explicit grid bound is not. The route says exactly this.
- Checked by hand: VP is closed under projections and the permanent is VNP-complete outside characteristic 2, so it has no polynomial-size circuits there. The companion paper of 24 November has the explicit bound for the permanent.
- "Trees easy, grids hard" agrees with the classification in the introduction (bounded treewidth and bounded degree for circuits).
- Credit: changed; the route now gives only VP and VNP to Valiant, as the paper does. The README of the 23 November paper confirms that it is contained in this paper and its companion.
- Not checked: the proof, the Lean files themselves.
- Weakest point: the comparison with partition functions of groups. The page now says that there the number of labels is fixed and here it grows with the grid. It is an analogy, not a consequence.
