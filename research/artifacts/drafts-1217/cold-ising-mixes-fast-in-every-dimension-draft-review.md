**About an earlier version.** This is the report on the first draft. The gaps are repaired in `cold-ising-mixes-fast-in-every-dimension-proof`, which two others have read. It is kept as a record only. **Later on 2026-12-17 a fresh reading found that page incomplete for `d ≥ 4` too;** see `cold-ising-mixes-fast-in-dimension-4-and-higher`. Dimension 3 has its own proof, `cold-ising-plus-boundary-mixes-fast-in-dimension-3-proof`.

VERDICT: not correct as written; five places need repair, all of them local; I found nothing against the theorem or the strategy
REVIEWER: ref-lamps
PROVER: mix-ising-plus

This is an AI review of a draft. Priority was not judged. No program was run; everything was checked by hand.
Draft: cold-ising-mixes-fast-in-every-dimension-draft.md, 233 lines, read on 2026-12-17, sha256
b2969f4f246bbcda9e58fd3c1211cebf580ce872e96aab212c8eb29695725bc1. The d = 3 proof [I] was open next to it;
of [S] only sections 0 to 3. I had reviewed [I] before.

Notation as in the draft. Each point has: what is claimed, an example, what it breaks, a repair.

## 1. The bound (9) for N^(J) is false (section 3)

*Claim.* N^(J) = sum over w in J and all w' of (1+N_j(w')) (1{|w-w'| <= rho_j(w')/4} + e^(-|w-w'|)), and
P(N^(J) >= c(|J|+u)) <= e^(-beta(|J|+u)/c).

*Example.* One group: a pillar over one cell w', N_j(w') = n. Let J be the ball around w' with radius rho_j(w')/4; it has about
n cells. Each of them counts the pillar in full, so N^(J) >= c n^2. The pillar has probability about e^(-c beta n), but (9)
with u = c n^2 claims e^(-beta n^2/c).

*What breaks.* Lemma 7 needs (9) for lexicographic cuts J, which contain only a slice of this ball. The failure stays: write k = k_j.
A slice through the ball has about n^((k-1)/k) cells, so N^(J) >= c n^((2k-1)/k). Take n = C ell^(k/(2k-1)), for k = 2 this is
C ell^(2/3), and let a ring of height 1 around the ball, at a distance of a large multiple of rho_j(w'), be the group G to be removed. Then
N^(J) <= C' ell fails with a probability of about e^(-c beta n), and n is much smaller than ell. That is not L^(-C). So the untypical
surfaces in section 5 are not rare enough, and the cut in Proposition 9 fails. In [I], (6), there is no indicator, and the bound is
right there.

*Repair.* Count each w' once:
N^(J) = sum over w' of (1+N_j(w')) (1{dist(w',J) <= rho_j(w')/4} + e^(-dist(w',J))).
A group then contributes at most c m(G). The number of places for a w' with dist(w',J) = r > 0 is at most c|J| r^(k_j - 1), and it
needs N_j(w') >= c (r/A_j)^(k_j). So the exponential moment is at most e^(eps|J|), and (9) holds. This count is enough in
Lemma 6, in step B and for the active cells in Lemma 7 (d).

## 2. The bounds (4) and (5) lack the number of plaquettes (Lemma 3)

*Example*, already for d = 3. G is a pillar of height H over one cell, F the 3 x 3 cells under a single flipped site next to it.
About H places for this smallest contour are lost, so |Delta_F| is about H e^(-6 beta). The right side of (5) does not depend
on H. So (5) fails for H > C e^(6 beta), and (4) for j = 2 with the same pillar in I_2. In [I], (2) has the factor
|I|_F| + c|F|, and n_R there counts plaquettes.

*What breaks.* The induction in Lemma 3, and in section 6 the positive decorations q_R, which need the bound for each R.
Putting N(v) into n_R is not enough: summed over R this gives N(v)|U(v)|, about N^2.

*Repair.* State the bound cell by cell. For each cell v with N(v) >= 1, the terms that depend on the pieces over v satisfy
(4') sum over R of e^(kappa_j beta |R|) |these terms with the set R| <= eps N(v).
The step from j to j+1: the terms that see w are those that see some v over w, and the sum of N(v) over these v is at most
c N_j(w). The clusters that contain a group close to w, or that meet U(w), add at most eps |U(w)|. For (6), N_j(w) <= c|F|^(k_j), so
the factor does no harm there. (8) and Lemma 6 follow from (4') by summing over cells. In section 6 take for q_R the sum of these cell
bounds in the place of psi_R n_R; each cell then gives at most eps N(v), as [I] needs.

## 3. |dV| <= c m(G) is false for j >= 2 (Lemma 7, step A)

*Example*, d = 4, j = 2, sites (y_1, x_1, q), the step at x_1 = a. G is a hill of minus with height n, length n in x_1 and base Q = n x n in
q, two sites away from the step. Then m(G) is about 6 n^3. Over each q in Q the hill has n^2 sites, so S(q) = n^2. The
rearranged step runs out by n^2 over Q. The row of sites that it fills has top and bottom plaquettes, about 2 n^4 of them, and they are
in dV. They are ceilings of level 1, which the count in the text leaves out.

*What breaks.* The bound for the plaquettes added on the way. (In this example the energy barrier itself is fine.)

*Repair.* Flip V fibre after fibre, in lexicographic order of the base cell w. Only the plaquettes of dV orthogonal to base
directions are needed. There are at most c m(G) of them: those of the old surface belong to G, those of the new one number
sum |S(w)-S(w')|. Each line in a base direction that meets V leaves it at both ends. So V has at most c m(G) sites over one
fibre, and over one lexicographic cut of the base. Between finished fibres the number of unequal pairs has not grown, at the cut it grows
by at most the number of these sites, and inside the current fibre by at most c times it.
For the links: while a fibre is treated, add the faces of all its cubes in V as obstacles, at most c m(G). From each such cube a
line in the direction e_j stays in V until it meets a plaquette of G or of the new surface. The obstacles then change once per
fibre, not twice in all.

## 4. "Linked" is too weak: an added group can surround a piece (section 3, used in Lemmas 3, 5, 7 (d))

*Claim.* If the pieces are joined by closeness at some levels i < j, an added group never surrounds a piece. The proof compares a
link of level i with a group of the same or a higher level.

*Example*, d = 4, j = 3. Pieces: the step I_3 over the plane of q, and a small contour P whose cells q are within A_2 of the step, but whose
x_1 is at a distance r from the flat wall x_1 = p_2. The system is linked at level 2, for every r. Add a 1-group: a plateau of height 1
over a ball in the base Z^3 of (x_1,q) with centre P and radius r/2. For large r it is close neither to P nor to I_2, and it surrounds P.

*What breaks.* The pieces do not stay where they are (Lemma 3). In Lemma 7 (d) the search has too many candidates: if a contour may be joined
to a cell w at level i >= 1, all contours of sigma over w come into question, at any place in the fibre. The bound 2^(cN) counts
cells, not groups.

*Repair.* Require for every i < j: I_(i+1)(tau), with its ceilings, together with the pieces of level at most i and the
obstacles is connected by adjacency and by links of level at most i.
- It holds at the start of every path, since I_(i+1) is an i-group.
- A shift at a cut lengthens a link by a bounded amount.
- Adding (j-1)-groups keeps it: such a group over the ceiling end of a link, or between its two ends, would be close to the piece.
- It gives the claim: the i-groups are not close to I_(i+1)(sigma) or to pieces.
- In (d) a piece of level l is then found by a link of level at most l, and there is at most one l-group over a cell of the base of level l.
I went through this in outline only; it should be written out.

## 5. E_(j+1)(tau) is not the union of the E_j(tau + G_j) (sections 3 and 5)

*Claim.* P_j(tau_d) P(G | E_j(tau_d)) = P_(j-1)(tau_d + G), and the sum over G_j in Lemma 3.

*Example*, d = 4. A piece P of level 0 or 1 lies over a cell v of Z^3, and so does a ceiling of I_2. In E_3(tau) the number N(v) counts P
alone, say n. In E_2(tau + G_2) the surface I_2 is a piece, so N(v) = n+1. A 1-group whose distance from v lies between the two radii
is allowed in the first set and not in the second.

*Repair.* The rule for "close" has to be the same on both sides. For example: do not count in N^tau the plaquettes of I_j that are ceilings
of a level >= j. Closeness to these is already excluded by the coordinates (2). They still have to be named in Lemma 3 as something on
which Theta_R depends. In Lemma 5 a flip can change this status for a bounded number of plaquettes; A can exclude the groups near them.

## Smaller points

- Lemma 5: the three terms give a factor 3, so write c e^(eps(n_v+1)). "All plaquettes near v belong to pieces" is not right for
  j >= 2, since ceilings of lower levels can be near v; what is needed is that on A they are those of tau.
- Section 2: "2 <= A_1" should be "A_1 larger than the c of the segment argument".
- (7): over the A cells the walls count too, so write eps times the sum of (1+N_j(w)) over these cells; the second part covers it.
- Proposition 9, first term: the induction hypothesis is for typical surfaces only. Split off the untypical families of level j-1 first;
  their share fits into the stated error.
- C_0 is used for K = C_0 L and again for the size of contours; J is a set and also J(G,G').

## The points the team lead asked about

- *Lemma 1:* right. A reset changes Y only outside B, so X >= Y on B stays. The new law is the old law on B followed by the conditional law of
  pi', so the distance is at most delta plus the distance of the two restrictions to B. The two ground states agree for
  -2K < y_j < L+2K, and the next surface is at least K away from B.
- *(3) for j >= 2:* right. The induction gives: over every cell the shares before the subtraction are 1 if there is a ceiling, else at
  least 2. At least one plaquette orthogonal to e_(j+1), with share 1, is over each cell, since the two ends of the fibre
  differ. If there is no second one, any other plaquette lies over a cell of the level below without a ceiling, and there at least 2 - 1 = 1 is left.
- *Removing a group at level j:* right as a statement about I_j. The groups of lower levels are not carried along, they are
  summed over. A link inside another j-group cannot pass over G or be cut by its shift, since that group would then be close to G.
  What needs care is only the pieces of lower levels (points 4 and 5).

## Also checked

Stages, densities and the end of section 1; the counting of groups; (6), (8) given (4'); Lemma 4; Lemma 5 with its bound for A; step B with the cuts and
Lemma 6 given points 1 and 2; (a) to (c); Lemma 8 and Proposition 9 given the repairs, with the order of the constants (the factors e^(c beta M)
hit only errors of lower levels); (7), with the 2A/L faces; the symmetries and the excess in section 6. The transfer of
the word argument to I_D was compared with section 5 of [I], not redone.

## What I would need for "correct"

A version with these five repairs written out. I would then read sections 3 to 5 again in full.

---

Added by the agent who put this report on main: the draft on main is the version named above, except for its status line, which now names the five gaps.
