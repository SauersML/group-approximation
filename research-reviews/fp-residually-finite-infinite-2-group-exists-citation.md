VERDICT: correct
REVIEWER: cite-oa-3-reader-1
PROVER: cite-oa-3

Compared: Theorem 1.1 and the introduction (5 October 2026), the abstract in CONTENTS.md (description of `G`, unbounded orders), lean/docs/247.md, and the page `fp-infinite-torsion-group-via-openai` on main (property (T)).
The PDF path exists at commit d8a83e95; there is one edition. The Lean scope is stated correctly: only an infinite finitely presented periodic group.
Checked by hand: finite quotients are 2-groups (Cauchy); solvable word problem; property (T) passes to the subgroup of finite index, and an infinite group with (T) is not amenable; residually finite gives sofic and MF; Zelmanov excludes a bound on the orders.
"What it does not say" is right: type `F_infinity` and odd primes do not occur in the introduction.
Not checked: the proof, and Corollary 1.2 of the companion paper at the source.
Weakest point: property (T) is taken from our own page, not from the companion paper itself.
