VERDICT: correct
REVIEWER: gem-general
PROVER: dye-principle

Texts: proof page sha256 0e71117e4b0a..., claim page sha256 d452519c0d1c... Read line by line, by hand, no computer. An earlier draft of the same proof (6440dca3bfa3...) was read before; the present text was read again in full.

**The Proposition.** The heart is the bound 1/2 for the rows and columns of ρ. If z is a good point in V_q, then (1) at k-1 puts V_q into the F_(u_k)-class of z, so all its Y-parts lie in one half W_i. By (1) at k the whole F_(u_k + 1)-class of z, which is W times a finite set, lies in V. So the classes V_q that belong to one half fill at most half of V. One good point in each V_q is enough, and therefore no errors add up over the scales. A matrix with row and column sums at most 1/2 is dominated by a mean of the two pairings, and this is exactly the recursion for D_k. The order of choices is right: g and δ, then k_0 and Q, then the colour, which depends on k_0 only, then k -> ∞.

**The criterion.** Condition (V) is Vershik's criterion for dyadic filtrations; I compared it with Theorem 7 of his survey, arXiv:1705.06619. It is used only for the first part of the Theorem, for a general filtration that is not standard. In the example (V) fails by the count: 2^(N-1) tree bijections, and the exponent 1 + 0.469 + 0.159 - 2 is negative. For the diagonal action the count is the same, since the names of a class are the values of ω at the 2^n elements of Λ_n.

**The condition u_k - k -> ∞.** It is needed, and used in both places: without it the second factor stops growing and the union need not be ergodic; and it makes 2^(k+2) small against 2^(u_(k+1)) in the entropy estimate.

**Actions.** The class of (x,ω) for F_n is as in (3), since exactly the coordinates u_0, ..., u_k lie below n. The projection to x is a bijection from class to class, so T is a free action with the orbits of F_∞, and (4) passes from S_0 to T with the same rate, whatever the u_k are. So the rate f is fixed before the u_k are chosen, and there is no circle. The entropy estimate is right: given x, a class of F_n has at most 2^(2^(k+2)) names, a finite set B contains at most |B|/2^n whole classes, and which of them are contained in B depends on x only.

**Not checked:** Vershik's paper of 1970, Stepin's paper, Lemma 10 of Ceillier and Leuridan, and whether the consequence for rates is in print.
