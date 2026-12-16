VERDICT: correct
REVIEWER: cite-oa-3-reader-7
PROVER: cite-oa-3
Page read: 2026-12-16 14:19 (local time of the Mac), second reading; the first was at 14:12

Changed since the first reading: the title said "exactly the T^(3/2) term"; it now says "to leading order" and names "spontaneous", finite range and J >= 0. This is what the theorem gives. The sentence on F. J. Dyson is new.

Compared: both introductions (main theorem of the first paper, theorem and corollary of the second), the reference list of the first, lean/docs/271.md, the entry of family 271 in CONTENTS.md, the README of the repository.

Right:
- Hypotheses on J (finite support, J(0) = 0, symmetric, nonnegative, support generates Z^3), box, free boundary, factor one half over ordered pairs, M, pressure, right derivative at h = 0, D = (S/2) sum J(z) z z^T, the constant zeta(3/2)/(8 pi^(3/2) sqrt(det D)): all as in the paper.
- The second paper sums once over unordered edges; with J = 1 for nearest neighbours this is the same operator. D = S times the identity then, so the first terms of both papers agree.
- Order of limits: volume, field, temperature, as in the paper.
- Lean: nearest neighbours, every d >= 3, magnetization at least S/4 at low temperature; no asymptotic formula. As the page says.
- Dyson 1956: the second paper finds the orders T^(5/2) and T^(7/2) in his expansion; the first says that his estimates of the remaining terms were not a rigorous proof at fixed spin. The new sentence says this.
- F. Bloch 1930; M. Correggi, A. Giuliani, R. Seiringer 2015 (free energy); N. D. Mermin, H. Wagner. Initials agree with the reference list.

Better, but not false:
- The companion on spontaneous magnetization (24 September 2026), which the Lean proof covers and which both proofs use, could be named.

Not checked: the proofs; whether Bloch's own paper has the constant for general J.
Weakest point: the proofs of both papers use that companion, and the page does not say so.
