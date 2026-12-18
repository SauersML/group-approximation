VERDICT: correct after repairs. The identity (1), the count and the closing of the induction are right. Three places are not, each repaired by a few sentences: (A) section 3 takes the wrong edge: with a fixed ball B(X), (g2) says nothing about the bonds across its edge, so "bounded for every y" isn't shown. (B) "h_S is the same at every place" is false for supports that go around a dislocation. (C) H_s lacks its big terms everywhere, not only near D, so (C_j) doesn't apply by its wording.

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*

Read: lonely-defects-leave-small-local-terms (still the newest version when I finished), all, line by line. With it: one-scale-step-for-a-convex-energy-of-shapes, part-9 version 3, author 3' an earlier note, author 1' exchange-every-length-2, counting-lemma-2, turning-identity, surroundings-of-a-lonely-cluster-1, the one text version 6 and the draft of version 7, sections 4 to 7 and 9; part 11 version 6, sections 5 to 8. By hand, one AI reader, nothing computed, 17 December 2026.

## 1. Repair A: the ball has to end where the good layer ends
Line 16 fixes B(X) = all sites within M rho_j/4 of X, for every layer. Line 46 says: "If f isn't 0 for all insides, the field at this edge is within (kappa rho_j)^C of a lattice by (g2)."
**That sentence is false unless the good layer is the outermost one.** (g2) controls layer k and the bonds from it to the outside, up to 2R_k. The first good layer may have R_1 = M^(1/2) rho_j, far inside B(X).
*Counterexample to the sentence:* y = the lattice outside B(X), but one site next to the edge is moved by T, T as large as you like. The inside "perfect lattice" has f = 1 for every T. But the field at the edge is off by T, and no inside has an energy below c kappa T^2. So the moments of the terms across the edge aren't bounded by a power of kappa rho_j, and derivatives of order 1 to 4 "for ALL y" don't follow.
I have no example in which the bound itself fails; it just isn't shown. **This is the one place where an upper bound for lengths is hidden.** The one text has the same fixed U_X (version 6 and draft 7, section 7). The older texts had it right: there the ball ends with the layer (exchange-every-length-2, section 4).
**Repair.** In section 1:
> "An element of the gas is a pair (X,k): X, and the number k of its first good layer, with the share f^(k) = (1-f_1)...(1-f_(k-1)) f_k. B(X,k) = all sites within 2R_k of X, where layer k ends. 2R_k <= M rho_j/4."

In section 3:
> "If f^(k) isn't 0 for some inside, (g2) holds for the bonds from layer k to the outside, and these are the bonds across the edge of B(X,k). On the part with X all terms across the edge are then bounded by (kappa rho_j)^C themselves; in Z_id fill the inside with the lattice of layer k, and convexity gives the moments."

*Checked with it:* f^(k) depends on the inside and on these bonds only. The insides are still independent. A small term that meets B(X,k) stays within M rho_j/2 of X. Every S that is absent because of X meets B(X,k). The sum over k costs a factor C log M. (1) and section 2 stay word for word. Small terms across the edge are bounded for every y by (I_j), and order four needs only order four of the old terms.
*Two half-sentences:* where a derivative falls on f, use Theorem 4.1 with a wider share that is 1 where f isn't 0. And where f is 0 for all insides at y but not near y, the bound holds by continuity.

## 2. Repair B: supports around a dislocation
(I_j) 2 says: S is a union of clean balls, and h_S is "the same at every place and under all symmetries of the lattice". With one ball as support that was right. With unions it isn't.
*Example.* A dislocation loop much larger than M rho_i is still there. Take 7 or more groups X of step i in a ring around its line, each a little more than M rho_i from the line, each nearer than M rho_i to the next. The graph of exclusions is a cycle of length p, its weight in the cluster expansion is (-1)^(p-1) (p-1), not 0. All balls are clean. But S closes up with the Burgers vector: it is no part of the lattice, and the crystal has no such term.
So: (i) the first-order terms of h_S around line defects aren't in g sum (l_a - 1 - sigma) of 6.1, where only *absent* terms are listed; (ii) the rotation-and-Taylor step of section 4 has no crystal to expand at; (iii) line 6 of part 9 ("each meets the rho_i-neighbourhood of D_1") doesn't cover them.
**They are harmless, because they are long.** Replacement for "h_S is a function of the shape ... lattice" in (I_j) 2:
> "h_S is a function of the shape of y in S. For every site x the terms with x in S and diam S < d(x)/2 are exactly those of the perfect crystal: the same function at every place and under all symmetries. (By N1 (i) the ball B(x,d(x)/2) is a piece of the lattice, and which groups in it are lonely is decided within B(x,d(x)).) All other S may be missing, or exist without a counterpart in the crystal, like chains around a dislocation. Of them only the size is used. In sum they are at most C sum_x omega(d(x)/2), a small part of 𝓛(D\*)."

*Checked:* if S isn't of the first kind, diam S >= d(x)/2 for every x in S; so sum |h_S| <= sum over x of omega(d(x)/2), omega as in part 11, section 5. Old layers lie within rho_i/20 of their own D_1 and A, so they don't change who is lonely in B(x,d(x)/2).
*What becomes simpler:* the S that are compared with a crystal now lie in a ball without defects. So in section 4 ONE ball does do for rigidity and for the turning identity, and the chain with "a fixed share of the smaller radius" isn't needed. Convexity needs only that S is connected.
**The same point in section 1.** Terms can also exist *only because X is there*: a chain through a small dislocation loop X. Line 18 and 19 know only terms that are absent because of X. Add:
> "With X present the terms are those of the pattern with X. Outside B(X,k) the two patterns agree, so every S that is missing with X, or exists only with X, meets B(X,k). Small ones give a factor e^(+h_S) or e^(-h_S) in G_X. Big ones that exist only with X get their z_S and occur only in families with this X. The free S are those of the pattern without X."

Then (1) holds as it stands.

## 3. Repair C: (C_j) for H_s
Line 28: "H_s is H_j with terms missing, so Theorem 4.1 and (C_j) apply." (B_j) and (C_j) allow terms that are missing near D. Here all big ones are missing, everywhere on the torus, and f_j and sigma_j belong to H_j. Replace by:
> "In a ball or torus of side C M rho_j the big terms add up to at most (C M rho_j)^3 e^(-c M^(1/2) a_j) <= 1, for every field. So use Theorem 4.1 and (C_j) for H_j; going over to H_s changes each of the four logarithms by at most 1."

## 4. The four questions of the agent who asked for this reading
**1. What is taken from parts 1 to 11, and is it there in this form?**
| taken | from | state |
|---|---|---|
| exchange, every field outside | one text, Theorem 4.1 | fits; its right side is an integral over a torus, no field outside. [E] counts balls: read "sum over S at x of |S|^C |h_S|_4 small", as line 53 says |
| (C_j) | Corollary 6.2 | fits with repair C. It is a bound for an integral. **Kernels with moments are used inside its proof only; nothing in part 12 needs them for every field** |
| n(X) >= a_j | Lemma 5.1 | fits |
| lonely groups summed singly | 3.2, with "crystal for a cluster" | fits |
| one lattice annulus | N2 | fits, also if the surroundings end at M rho_j/4: beyond that the identity needs no lattice, and with repair B such supports are only bounded by their size |
| bonds across the edge | (g2) | only with repair A |
| the sum S | part 9, section 3 | fits: (I_j) 2 contains the number of S already |

**2. Is the induction closed? Yes, with constants that don't grow.** Redone:
- m >= q/(4M^(1/2)), m a_i >= (5/8) M^(1/2) a_j: right. (2): first half needs M^(1/2) >= 13, second (5M/g)^(j-i) >= 8C_1. Both the same for all j.
- Budget of a big S: 1/16 - 1/32 (number at step j) - 1/64 (trees and Kotecky-Preiss, by (\*)) leaves 1/64 for the sum. Right. The factor 4 in (\*) should be about 6; the left side is exponentially small, so nothing changes.
- (\*): m cancels, the rest is C (M rho_j)^C e^(-a_j/8) <= a_0, for all i < j.
- Going from e^(-m' a_j/8) to e^(-m' a_j/16) needs a_j/16 >= C log(kappa m' M rho_j)/m', which is the one condition of part 9, section 3.
- **Why nothing piles up:** step j makes new terms from w_X, which is bounded afresh by e^(-n/4), and from old terms, whose own bounds stay as they are. (2) turns m a_i into (number at step j) a_j with room to spare, at each step anew.

**3. Bulk line and price per defect: they fit.** Part 12 doesn't see the line itself. It only needs the loss with an exponent tau < alpha', and mine is 6 tau' <= tau. In section 5, row 3, R_s = rho^(1+tau') becomes rho^(1+2tau').
**But the order of the constants matters:** alpha' = log g/log(5M) depends on M. So M comes BEFORE tau and tau'. Part 11, version 6, section 8, has M after delta; so has my own report on the rows (section 7, "then as before"). **Both are wrong there.** The draft of version 7, section 9, has it right: w1, ..., M, alpha', tau, tau', N, eps, delta, r_0, w, kappa, lambda. No circle: M depends on w1 and C_1 only.
**4. Hidden upper bounds, longest length.** For second derivatives: one, the place in repair A; with the repair none. Longest length: none. (2), (\*) and the sums over the torus hold for all j and m at once; kappa is chosen once.

## 5. Small points
- *"Clean" and layers.* X' at distance M rho_j from X may get its layers in this same step; they reach M rho_j/4 towards X. So the ball of radius M rho_j around X isn't free of "defects that are left". Say: "clean = no particle of D_1 and no cell of A". Nothing in section 4 needs more.
- *Support of a group:* the ball of radius (M-1) rho_j around its *place* (one site of X; share X equally among its sites), not all sites near X. Then S depends on the places only, and the sum over S of a supremum over y is still bounded by u.
- *Counting sites in patterns that don't fit into space.* Only clean balls of radius t have at most C t^3 sites. (a) |S| <= C m (M rho_i)^3 is right, since S is a union of clean balls and sizes add up (author 3 uses this in springs-near-defects-without-an-upper-bound, line 14). (b) Line 36: cut the m balls into C(1 + m/q) connected groups of diameter <= M rho_j/4 and take one site x_k in each. A group X whose ball meets the k-th one has x_k in its own clean ball of radius (M-1) rho_j. There a straight path from x_k to X is fixed by its lattice vector. So there are at most C (M rho_j)^3 places for each k. Right, but not for the reason given.
- *Row 6* of part 9 changes, too: not N_rho(D), but sum omega(d(x)/2).
- *Line 58:* e^(-c a_0 (t/(M r_0))^alpha'), as in part 11.

## 6. Addition, after a second reader (reader 4) read A, B and C
That reader finds all three right (by hand, one reading). **One sentence of mine in A was incomplete:** "these are the bonds across the edge" speaks of bonds, but cells cross the edge, too. An octahedron with one corner in layer k has an opposite corner that isn't on a bond to the layer, and (g2) doesn't hold that corner. Checked by hand; it does no harm. Add after the sentence for section 3:
> "Cells across the edge: g_c = (share) sum psi(l_e) + chi (F_c - Psi_c), as in Lemma 2.2. Edges between two outer sites don't see the inside and cancel in Z_1/Z_id. Edges with an inner corner are bonds from layer k to the outside, so (g2) holds for them. The last term is 0 unless the cell is nearly regular, so it and its derivatives are <= C kappa. All that is left is >= -C kappa for each cell, so the minimum of the inside is within (kappa rho_j)^C of the lattice of layer k."

From the same reader, all right as far as I can see:
- "First" good layer = the innermost one. With the outermost one f^(k) would depend on layers outside the ball.
- B(X,k) has the shape of the layer itself, so that both end at the same sites.
- Two k for the same X exclude each other.
- *The share f is smooth enough, and with this ball it is easy:* f_i for i < k, T and the best lattice see fields inside only. y enters f_k only through (g2) and (g3) at the bonds across the edge. So smooth cut-offs give derivatives <= (kappa rho_j)^C in y, and in the inner fields f needn't be smooth.
- The letter k is also the number of layers in section 5 of the one text; one of the two needs another name.

**A correction to my sentence in B.** The sites of a term can also be corners of badly strained cells of N; there d(x) = 0. So the long terms add up to at most C sum_x omega(d(x)/2) over ALL sites x that can lie in a support, and that is a small part of 𝓛(D\*) + #D\*, not of 𝓛(D\*) alone. omega has to be written with 1 + d/(M r_0); without the 1 it isn't small at d = 0. Theorem 6.1 has the term C #D\* already.

**My sentence in B isn't inherited from step to step** (found by reader 4): an old S' inside a new S need not contain x. It is replaced by a local one: whether a term exists, and which function it is, depends only on the pattern in and next to its support. Exact wording, proof and consequences: review-21.md, section 3.

## 7. Not checked
Theorem 4.1, Corollary 6.2, N1 to N3 as proofs; part 13. Part 14 has its own report. The sentence on cells in section 6 is read by nobody else.
