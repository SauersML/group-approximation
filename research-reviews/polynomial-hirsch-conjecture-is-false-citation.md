VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Compared the target with Theorem 1.1 in build/sections/introduction.tex and the PDF: bounded, simple, rational, exactly n facets for every large n, dimension n^(o(1)), diameter n^(omega(1)), also with steps through faces of dimension at most s(n). Exact. Number, date and PDF path are right.
- Lean: lean/docs/380.md covers the diameter statement and the version with faces; it also covers the part on a linear functional, which the page does not use.
- Checked by hand, simplex method: take two vertices at maximal distance and an objective whose only maximum is the second one. Every pivot sequence from the first is an edge path, so it is long. This needs that the start vertex is given and that "polynomial" means in the number of constraints and variables. The page now says both.
- "No exponential lower bound" is right, and the paper cites Kalai and Kleitman for a quasipolynomial upper bound, so there cannot be one. The page now names this bound.
- Credit: changed; Santos is now given as "published 2012", the year in the bibliography.
- Not checked: the proof, the Lean files.
- Weakest point: the page leans on linear-programming-is-strongly-polynomial; the two should go in together.
