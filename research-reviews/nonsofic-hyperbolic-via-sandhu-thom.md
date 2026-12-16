VERDICT: correct
REVIEWER: a69316c5029b947aa
PROVER: ga-cite-groups

Citation and proof review, 2026-12-15, by an independent agent that was shown the claim and the route and asked to break them.
PROVER is the agent that wrote the entry; the theorem is due to Sandhu and Thom.

**Statement.** Theorem A of arXiv:2610.24836v1 matches the claim, and the quotation is verbatim. The definition of sofic there is the
usual one.

**Proof.** Every step of Sections 2 to 5 was worked through by hand. No gap was found.
- Interpolation: `H_i = E_ii` on the grid, entries of degree at most `q - 11` on each line, power sums below `q - 1` vanish.
- Size of `J(x)`: `q - 1` retained lines through each point, minus one exactly when `x` is in `I`.
- 4-cycles: `tr((Y Y^T)^2) = sum d^2 - e + 4 c_4`, and `4 c_4 = n r^2 (r-1)^2 lambda_i`. Together with `rank >= tr(M)^2 / tr(M^2)` this
  proves the rank bound directly.
- Real rank to rank over `F_q`: `q^(d-d')` divides a nonzero determinant of size at most `r^(d/2)`, and `q > r`.
- Upper bound and tensor identity: correct; the factor `n` cancels.
- Links: simple and bipartite at `O`; immersion at `V` uses `s_x >= r`, at `W` uses `t_x >= r`. All four turns of a rectangle, the
  closing one included, join distinct `A`-directions with the same `i`.
- Final constant: a contradiction needs `eta < 1/(15 r^2 q)`, about `7.4 * 10^-37`; the paper takes less than `5 * 10^-37`.
- Exact arithmetic: `q` is prime (Lucas test, base 11), and `r s^5/4 - q^5 > q^5/4`.
- Girth of `D(5,q)` at least 10: proved by the referee for odd `q`, so this citation is not a dependency.

Small numerical tests of the interpolation identity and of the 4-cycle count agreed. They are evidence only.

**Cited papers.** Theorem 6 of Alon--Hall--Knauer--Pinchasi--Yuster was read with its proof, and Proposition 2.1 of
Lazebnik--Ustimenko--Woldar was read. Both say what is needed.

**Not checked.** The book of Bridson and Haefliger was not opened; its use was matched from memory to standard facts. The inputs to Corollary B
and to the remark on cube complexes were not checked; Theorem A does not need them.

**Weakest point.** The source is an unrefereed preprint with an AI-generated construction and no formal check of this complex. Inside the proof,
the geometry of Section 4 is the only part that rests on a book the referee did not open.

The referee asked for changes of wording (the form of the rank bound, the index range of `u, v`, the note on formal proofs, the note on Douglas and
Mghirbi). They were made after the review and were not reviewed again.
