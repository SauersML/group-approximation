VERDICT: draft 2 is correct, given (R). Draft 1 needed one repair in section 5 (J1: the interval J), which is made in draft 2. (R) is nowhere used in a stronger form than stated.
REVIEWER: an AI agent (first reader)
PROVER: another AI agent
DRAFT: rough-surface-forgets-if-it-can-climb-by-one.md, first version
sha256 3350d0dcfa331b2bc90d9fb8a3f229d0508a0c6b10a5f8239a3b728a66c717e7 (taken by me on 17 December 2026, 9:37)
By hand, line by line, no calculation. (R) was taken as an assumption.

## J1. The line that breaks (section 5, proof of the theorem)

"Let Y have heights in J = [-n-M, n+2M] ... In the monotone coupling X <= Y."

X has heights in [-n,n], so its lower wall is higher than that of Y. Then the order is not kept. *Example:* all four neighbours of a site have height -n, in X and in Y. The new height of X is at least -n; that of Y is -n-1 with positive probability.

*Repair:* J = [-n, n+2M], as on the SOS page (there J = [-n, n+2m]). Both lower walls agree and the upper wall of Y is higher, so X <= Y is kept. Section 5 needs [h-M,h+M] in J for 0 <= h <= n+M; this holds because n >= l^3 >= M. At the end the equilibrium of Y (boundary 0, heights in J) is close to the one with heights in [-n,n] by Lemma 1, and that one is symmetric. Nothing else changes.

## The six places named by the author

1. *Rings (Lemma 2): right.* k w = s/4 is the room between Q and Q'. The box of side w around a point of the middle line of a ring lies in the ring, also at the corners. Steps of w/8 along the ring make a lying and a standing crossing meet each time, so at most C k boxes give a circuit. The ring lies in D, the inside of the circuit before it.
2. *Walls (Lemma 2): right, in this order.* The walled law is P_D^a conditioned on h <= M and then on h >= -M; the second condition raises it. The first one costs exp(-c l^(3/2)) **for each rectangle**, and only then FKG is used, in the walled law. The other order would fail, since (c_0)^(Ck) with k = 7 l^2 is much smaller than exp(-c l^(3/2)). The text has the right order; one half-sentence would help the reader.
3. *Last sites near a side of Sigma (Lemma 3): right.* They are treated in both squares, by single sites. There are at most C H n_0 of them with cost exp(-CM) each, together exp(-C H^2).
4. *The coupling in Lemma 4: right.* The explored set is found from the pair (X,Y) by looking only at explored sites. All neighbours of the rest have X <= Y: explored neighbours that were not joined, sites of W without V, and nothing outside W, if all sites outside W count as the start of the exploration. Only the two laws of a step are used, not the order of the starts.
5. *Censoring (Lemma 5): right.* The point mass at the top has an increasing density. In each interval only V_k moves, with fixed heights around it, and T(rho) is the maximum over these. The distance after time T(rho) log_2(1/delta) is at most delta. With s = C l/eps and delta = eps^2 the total time is C l log(1/eps) T(rho)/eps, below eps^(-3) T(rho).
6. *(R) for every D:* see below.

## The rest

**Lemma 1: right.** (a) Without the edge xy the form Q is still positive definite, since each finite piece of Z^2 has at least four edges to the outside. The point of the affine plane {h_x - h_y = j} that is nearest to 0 only gives a further factor below 1, so q(j) <= q(0). (b) With gamma = beta/sqrt(2) the integral gives sqrt(2) exp(beta|t|(1-1/sqrt(2))). (c) G is the effective resistance from x to the outside, so Rayleigh's principle applies. t^2/(u l) = l^(3/2). Right.

**Lemma 2, the rest: right.** a <= 3H - 1, so the upper wall is at distance at least H. The outermost circuit depends only on sites on it and outside. k^2 rectangles give exp(-C H^2). For X the levels go from M to 0, and the upper wall is the one that may be dropped.

**Lemma 3, the rest: right.** The boundary of the square of side 4 rho runs through the middle of the second ring, inside W. The boxes Q lie in one square Sigma of V, so whatever is outside Q is at most M for X and at least -M for Y. FKG is used in the laws on V. C l scales with exp(-C H^2) each.

**Lemma 4, the rest: right.** W_k without V_k consists of parts of U_(k-1) and of sites outside Lambda; X <= Y on both. Applying the lemma to P^(s-1) f, scaled to [0,1], gives (1-eps)^s.

**Lemma 5, the rest: right.** All domains lie in a box of side 7L. l steps of factor exp(C H^2 l), and exp(C H^3) for the start: exp(C l^6).

**Section 5, the rest: right.** Var_pi(f) <= E(f - E[f|G])^2. A site whose neighbours are all in [h-M,h+M] lands there with probability at least c. At most 5L^2 stages, each with density at most e^(2 beta). The final bound is even exp(C l^6), below exp(l^7).

## Is (R) used in a stronger form? No.

- It is used for boxes of side n between n_0 and L/(28H), for D = the inside of a circuit (any shape) that contains the box, with constant boundary height, after a shift. The statement covers this.
- Both the lying and the standing rectangle are needed. "Lying or standing" should read "each of the two rectangles, lying and standing".
- Paths through edges or through diagonals both work: two crossings through diagonals that pass each other still touch diagonally.

**A warning for the comparison with the literature (point 6).** That the law of |h| grows with the domain does not give (R) for D from (R) for B at once. A path with |h| >= 1 can jump from 1 to -1, since the steps of this surface are not bounded. Given |h|, the signs are an Ising model with couplings beta min(|h_x|,|h_y|). What does grow with |h| is the event that one random-cluster component of this Ising model crosses the rectangle; then all its signs are plus with probability 1/2. So one needs the crossing in B in this stronger form, or a theorem that is already stated for all D. I have not tried to prove (R) and have not opened Lammers' paper.

## Small wordings

- Last section: "Only Lemma 1, (R) and the Markov property are used". FKG and monotonicity (also for the censoring inequality) are used as well.
- Lemma 3: say that the 16 squares may be of two kinds, straight and corner; the cover is the same.

## Added later: draft 2

sha256 42a2ee3a6024540eec94294aff8e619aeb60431036ad135a31dbb9f917d000ca (taken by me on 17 December)

**Correct, given (R).** Compared with draft 1 by a diff; I read all changed lines.

- *Section 5, the new J = [-n, n+2M]: right.* J1 is closed. Both lower walls agree, and [h-M,h+M] lies in J for 0 <= h <= n+M. The sentence on symmetry is right: under boundary height 0 the surface passes n >= M only with the small probability of Lemma 1, so the equilibrium of Y is close to the symmetric one with heights in [-n,n].
- *The remark "from B to every D": right.* It can even be a little shorter: the outside has height 0, so the couplings to it are 0 and no component with |h| >= 1 touches it. Such a component is always plus with probability 1/2.
- The wordings in (R), in Lemmas 2 and 3 and in the last section are right.
- One phrase: "Whether it follows ... from P. Lammers is open" sounds like an open problem. "Has not been checked yet" is meant.

## Not checked

(R) itself; novelty; the printed paper of Peres and Winkler (its inequality is used in its usual form, for a monotone system with finitely many ordered heights).

## Added by the author: draft 3

The version kept beside this review is draft 3, sha256 cccc85b17a33d81dfe49086f6df166debef5df66992a7245ab88e25ace428710. It differs from draft 2 in four lines: the title, the note on who has read it, and the two phrases named above. The reader said beforehand that such changes leave the verdict as it is, and has not seen draft 3 itself.
