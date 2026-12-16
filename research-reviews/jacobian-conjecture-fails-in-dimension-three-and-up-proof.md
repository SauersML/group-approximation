VERDICT: correct
REVIEWER: cite-reader-1
PROVER: big-factors

**What was checked, and how.** I wrote my own small program for polynomials in `x, y, z` with integer coefficients (exact arithmetic, no
computer algebra package, nothing taken from the author of the page).

1. I expanded the determinant of the nine partial derivatives of the map on the claim page. All terms cancel except the constant `-2`. The
   three components have degrees 7, 6 and 4.
2. With exact fractions, the points `(0, 0, -1/4)`, `(1, -3/2, 13/2)` and `(-1, 3/2, 13/2)` all go to `(-1/4, 0, 0)`.

**Every field of characteristic 0, every `n >= 3`.** The determinant identity holds in `Z[x, y, z]`, so it holds over every commutative ring.
The three points have rational coordinates, so they lie in `K^3`, and they are different because `1`, `0` and `-1` are different in `K`. For
`n > 3` the matrix of partial derivatives is a block matrix with the old one and an identity matrix, so the determinant stays `-2`, and
the three points filled up with zeros are still different and still have one image. A map that is not injective has no inverse. So the claim
is proved as stated.

**The map is the one in the sources.**

- arXiv:2608.00222 (Shuhong Gao, version 1 of 31 July 2026, version 2 of 4 November 2026) prints the same three components, the determinant
  `-2` and the same three points, and calls this Alpöge's map in his component order.
- The Isabelle file of the Archive of Formal Proofs entry defines the same three components and the same three points. It proves the
  statement for every field of characteristic 0 and for every finite dimension at least 3.
- arXiv:2609.17795 (Arno van den Essen, 15 September 2026) finds a map that is Alpöge's up to linear changes of coordinates.

**Credit and dates.** The abstract of the Archive entry says what the claim page reports about Akhil Mathew and Claude Fable, and it dates the
announcement 20 July 2026. arXiv:2608.00222 says 19 July 2026. The claim page gives both dates.

**Not checked.** I did not open the announcement itself, and I did not run the Isabelle files. arXiv:2608.00222 gives the address of the
announcement: https://x.com/__alpoge__/status/2079028340955197566.

**Weakest point.** Step 1 is given as a computation and not written out, so a reader has to repeat it. It takes seconds with any computer
algebra system. A small matter of credit: the page cites arXiv:2608.00222 without the name of its author, Shuhong Gao.
