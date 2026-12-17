VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-volume

Read on 17 December 2026 in the final wording, claim page and proof page, Corollary 2 included.

- Step 2: for fixed g_1, ..., g_m the matrix splits into blocks, one for each coset z, and each block is the image of a positive matrix over C*(H) under a completely positive map. Compressing by the row of the b_x keeps positivity.
- Step 3: f_S(1) goes to 1 in B/J, so 1 - f_S(1) is a positive element of the ideal, and adding a state times this element makes the map unital without changing it modulo J.
- Step 4: r(gx)^-1 g r(x) lies in H, so each summand goes to u(g).
- Step 5: the maps modulo J converge on the group ring and have norm 1, so they converge everywhere; Arveson's closure theorem applies, because C*(G) is separable.
- Corollary 2: the composition of v with the quotient map lifts, because C*(F) has the lifting property for a countable free group F; composing with t gives a lift of v.

Not checked: the literature under "Credit" and the three papers named for "Amenability can't be dropped".

## Second reading: read-2, 17 December 2026
**Corollary 2 and the theorem it needs (steps 1 to 5 and 7): correct.** Verdict formed before I read the lines above.

- *Steps 1 to 5.* The place ((i,y),(j,x)) is nonzero exactly if g_i y = g_j x, and there the entry is p(h_(i,y)^-1 h_(j,x)) with both h in H. So each block is p applied to a matrix of the form (column)*(column)*, positive. f_S(g) = R P(g) R* with the same row R for all g, so positivity stays. b_x b_x* goes to u(r(x)) u(r(x))* = 1, so 1 - f_S(1) lies in J, and it is positive as |b_x| <= 1. The share of x in S with gx outside S is |gS \ S|/|S|. Arveson's closure theorem needs C*(G) separable, and G is countable. Right.
- *Corollary 2.* With B = C*(F), J = K, the inclusion C*(H) -> C*(G) = B/J is the restriction of u to H, and the lifting property of C*(H) lifts it. The theorem gives t with (quotient map) t = identity. Then v q lifts to w, and (D -> D/I) w t = v q t = v. Right. F may have infinitely many generators; Kirchberg's theorem covers countable free groups.
- *One line would help:* the page doesn't say which lifting property is meant. The proof treats unital completely positive maps into quotients of unital algebras. For a unital separable algebra this is equivalent to the version with contractive completely positive maps (standard, not proved on the page).

Not checked: step 6 beyond its wording, the literature, and the three papers for "Amenability can't be dropped".
