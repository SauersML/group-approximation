# gem-needle-5: PROOF-gem-piston STANDS (BREAK report). One wrong word, no gap found
Read by hand, 17 December, with Sections 1-3 of PAPER.tex, which it takes over and which I had read before (gem-needle-1). What I tried to break:

1. **Compact.** Closed (a limit of fine lists is fine), convex, not empty, tails 100 d^2 / 2^J for all families at once. Schauder applies. Countable lists do no harm.
2. **The child map is exact.** It uses no o(1), only the matrices themselves, and depends only on forms. It is defined for loud families too. The L_i are chosen before X.
3. **Fine.** (1/8) * 2 * (100 + 100) = 50, with the adjoints 100; then 99 + 1 = 100 with the filler y. Exactly enough, nothing to spare, and nothing is missing.
   The traces <v1 v2 x_I, r_I> = <v1, r_I x_I v2*> = <v2, v1* r_I x_I> are right, as the matrix of x_I is self-adjoint.
4. **Quieter.** 4K/n, then (1 + 1/h) = 101, so 404 K/n < 1/2. The o(1) is uniform, so E(X) -> 0.
5. **|C_i - H|.** 2 sqrt(2/10^6) = 0.00283, and all else is o(1). Below 1/300.
6. **Lemma 3.** (b): the later one of a2, a3 is the middle of one of the two rows of three in the row of four, so 1/4 <= 2 P. Right. The half x_I v1 v2 gives
   (1 - 2m)/2 >= 1/16. In the half v1 v2 x_I the winner may depend on v1, but the bound holds for each v1. Right.
7. **The mirror in 5.** (u,v) -> (v*,u*) turns the sign over and keeps the weight, as the square of the matrix of sigma is exactly 1. Right.
8. **Last line.** 1/16 - 1/150 - 1/50 - 1/150 = 0.02917. Right.
9. **Walls and zoo.** Wall 1: with infinite matrices "compact" fails. Animal 3 (endless staff): K is infinite, since A has no finite list of generators. Animal 4 and wall 11: no sigma.

**Correct this.** Proof of Lemma 1: "The four r_I are perpendicular pieces" is not true in general, because the matrices w_1 and w_2 commute only nearly. True, and all that is
used: P_1 splits r into two perpendicular parts and P_2 splits each of them again, so sum_I |r_I|^2 = |r|^2.

**Say this in the final text.** "Copies are free" is stated in PAPER.tex for finite lists. Its proof works word for word for countable lists with |Z| <= 1; one sentence is enough.

**How strong is this report?** One reader, no Lean, no finished text. I had found the bound for rows of three myself (gem-needle-2), so I am not the best judge of Lemma 3: a second
BREAK agent should read Section 4 and the final text.
