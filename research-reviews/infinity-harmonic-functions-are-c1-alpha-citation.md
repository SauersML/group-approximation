VERDICT: correct
REVIEWER: cite-oa-3-reader-5
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:52:00.
- Compared with the definitions, the theorem, the corollary and the part "Context and methods" of the introduction, and with OpenAI's list (family 377).
- Exact: every d >= 3, an exponent in (0,1/3] and a constant that depend only on d, bounded solutions on the unit ball, gradient and its seminorm on the ball of radius 1/2, the oscillation over the unit ball. The corollary is stated in the paper for connected open sets; it is local, so it holds for all open sets. The title says no more.
- Checked by hand, the example of Aronsson: away from the axes u_1^2 u_11 = 64/81 and u_2^2 u_22 = -64/81, so the sum is 0, and the gradient grows like |h|^(1/3) from the origin. So no exponent above 1/3 is possible, in every dimension.
- Credits: Savin (2005), Evans and Savin (2008), Evans and Smart (2011) agree with the paper.
- Lean: family 377 has no Lean link in the list. The route is right. Date, title and folder agree with the readme; not withdrawn.
- Not checked: the proof.
- Weakest point: none that matters; the recent preprints on the plane that the paper names are left out, which is harmless.
