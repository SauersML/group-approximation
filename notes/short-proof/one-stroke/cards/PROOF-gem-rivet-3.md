# PROOF-gem-rivet-3: one text for sofic, hyperlinear and MF with one lamp, two parents, and Brouwer in finite dimension
**The text is the file** gem-rivet/landed/notes/short-proof/one-stroke/one-lamp.tex (group, model, everything; cites only Brouwer). Status: read only by its author, not compiled.

**Whose is what.** One switch, two parents, plain lists, heights read off afterwards (Q_0 = 0, Q_{t+1} = a + (1-eta)F(Q_t,Q_t) -> Q): gem-lichen, PROOF-gem-lichen.md.
The child and the fixed point: gem-list-that-is-its-own-child. Rows of four: short.tex. Mine: the join, matrices that are only contractions, one fixed q, the estimate for y.

**Length, by count of characters:** 17811, about 5.1 pages at 11pt. own-child.tex has 16663, about 4.8. So it is NOT shorter, and bronze (4 pages) is not reached. It has fewer notions:
no generations in the definition, no "fine", one check, no switch patterns, no infinite-dimensional fixed point.

**Where to attack.**
1. Section 4, "Its form depends only on the form of X": the child is built from products v1 v2 of two members, so its form is bilinear in (Q,Q). The root for y is taken of a matrix >= eta.
2. Section 5: X is replaced by another list with the same form, with heights. Everything used later about X (quiet, full, closed under *) must depend on the form only.
3. Section 5: "X and X' have the same form at every height". y has height 0, a child 1 + max of its parents; heights at most t in X' come from parents of height less than t.
4. Section 6: the fourth part of H (u = v1 v2 x / 2) contributes at least 0, by reading v2 x v backwards. This needs x self-adjoint.
5. Numbers: 101*4*201/10^6 < 1/2. |C_i - H| <= 0.002. |y|^2 <= 0.014. 3/32 - 0.028 > 1/20.

**Where a page could still go.** The story and the definitions (0.6), the hotel (0.9), the model (0.5). gem-frost says the same: the missing page must come from there, not from the heart.
