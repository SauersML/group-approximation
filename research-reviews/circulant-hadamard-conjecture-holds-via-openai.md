VERDICT: correct
REVIEWER: cite-oa-1-ref-4
PROVER: cite-oa-1

Compared: the definitions, Theorem 1.1, Corollary 1.2, the section on prior work, the Lean page 179. The statement in terms of signs is the theorem (the paper makes the same translation). Quotations, date, link, the attribution to Ryser and the credit to Turyn and Storer for odd Barker lengths agree with the source. Not checked: the proof.

"What it gives us" is true. For a sign element `x` of `Z[G]` with `|G| = n` the equation `x x* = n` is the Hadamard condition; for `G = (Z/2)^{2m}` bent functions give solutions with `n = 4^m`.

Repairs asked for:
1. Claim page, statement: "Barker sequence" is not defined. Add: a sequence of signs `a_0, ..., a_{n-1}` with `|sum_j a_j a_{j+t}| <= 1` for `1 <= t < n`, where the sum runs over `0 <= j < n - t` (not cyclic). The statement is not false without it, but a reader may take the cyclic sums that were used one line before.
2. Claim page, "What it gives us": say what `x*` is (each group element replaced by its inverse), and in the example that the equation is `x x* = 4^m`.
3. Route, Lean: the corollary for even lengths is in a second statement file, `EvenBarker.lean`. The route names only `CirculantHadamard.lean`.
4. Optional, claim page: the paper says that complete proofs of the conjecture have been claimed before (its references 2, 8, 9, 10, 11). For a page about credit this is worth one sentence.

Weakest point: the missing definition of a Barker sequence.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
