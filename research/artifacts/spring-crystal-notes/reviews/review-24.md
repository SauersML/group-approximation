VERDICT: 1. Corollary 6.2: right after repairs. Two terms of Theorem 6.1 aren't paid for in its proof, C log(kappa r) and C #D\*; both can be paid. As stated it is false on a torus for n = 0. 2. Lemma N1: (i) has a real gap on a torus when d(x) is larger than about r; one changed definition closes it and makes 6.6 and 6.8 shorter. (ii) right. (iii) right after three clauses; the price kappa s is enough. 3. No circle in 6.2. One clause is missing there, and the constant for balls that close up is wrong as written.

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*

reader 8, 17 December 2026, 23:52. By hand, nothing computed.
Read: an earlier note, sections 1 to 9. For it: [SU] = an earlier note, step 1; [RM] = the-mean-field-of-springs-has-one-rotation-per-ball; [ND] = springs-near-defects-without-an-upper-bound; [PI] = an earlier note, sections 2 and 3.

## 1. Corollary 6.2
Each term of the sum, Theorem 6.1 first:

| term | where proved | exception | paid by |
|---|---|---|---|
| f_j (number of free sites) | 6.1 and "Number of sites", 6.3 | wide patterns | <= 1 + tiny sum G^. Right, also inside S with r = diam S |
| C 𝓛(D\*) | N1 (iii) | - | C n/(kappa w^2), (c_1/8) sum G^, C\|S\|. Right |
| **C #D\*** | **not mentioned** | N1 (iii) bounds 𝓛 only; corners of A and of bad cells aren't in 𝓛 any more | see a) |
| **C log(kappa r)** | **not mentioned** | - | see b) |
| - 2 a_0\|A\| | 6.2 | - | the cost has a_0\|A\|, so 3/2 a_0 for each cell is left for naming A |
| - (1/2) sum t | 6.7 | - | the cost has t/4. Block or cube is in 6.7. Which layers are joined is fixed by the rule |
| sum of b_X | N2 (ii) | - | half of (c_1/16) sum G^. Right |
| number and places | N3 | r^C on a torus ([PI]; not said in 6.3) | m by a) and N1 (iii); r^C by b); log kappa by lambda |
| e^(-E'(D_1)) | **E' isn't defined** | - | see c) |

All parts of sum G^ together are below c_1, since kappa comes after w, M and r_0. The sum over m converges.
**a)** Add: "#D\* <= C|S| + C n/(kappa w^2) + C(w) sum G^_c(N)/kappa: D_1 and A are in the cost, and each bad cell has G^_c >= c(w) kappa."
**b)** Add: "On the torus a pattern with a defect has n >= a_j, by Lemma 5.1 with S empty. So C log(kappa r) <= n/100, as a_0 >= C ( log kappa + log(M r_0) + 1/alpha' ). Inside S it is <= C(kappa)|S|." This needs that only patterns are summed that are left before step j. That has to be said.
**c)** Add to Theorem 6.1: "E'(D_1) = E(D_1) and all constants of cells and sites next to D_1; these are at most C log kappa for each particle. So E' >= 2 c lambda|D_1| - C(kappa)|S|, c as in the cost."
**d) The torus without defects.** For n = 0 the sum contains the crystal, and 6.8 gives only e^(C log^6 r + C log kappa), not 1. Statement:
> "**Corollary 6.2.** Take the patterns that are left before step j, with the energy H_j, on a torus of side r between M^(1/2) rho_j and C M rho_j, or inside S at the last step (rho_j >= diam S; then r = diam S). The sum of the |weights| over all patterns, places, A and layers with cost >= n is at most exp( C(kappa)|S| - n/2 ), inside S for every n >= 0, on the torus for every n > 0. On the torus without defects |log Z| <= C log^6 r + C log kappa, by 6.8."

Claim A needs no more: Phi has n >= a_j, and F\* costs C log^6 r + C log kappa, which C log^C(M rho_j) + C log kappa covers.

## 2. Lemma N1
**(i) In space and inside S: right.** On half the ball N o phi is one-to-one, so phi is.
**On a torus the proof doesn't work for d(x) > c r.** There N o phi goes to the torus. Only its lift to space is one-to-one, and phi(a) = phi(b) allows the two lifts to differ by a vector of the torus. A wide pattern could contain a long tube of good crystal with period r. N would send it around the torus many times, almost as a motion. All cells in it are good, and its balls close up on themselves without any price. I have no such pattern in the class of 3.2; but nothing in the text excludes it. 6.5 and the row in 6.8, "or its ball is wider than the torus and a piece of the lattice", use (i) exactly there. The price kappa s doesn't help, since such a tube doesn't pay.
**Repair, in the definition of d (section 6):**
> "On a torus of side r let d(x) = min( distance from x to D\*, r/2 )."

*And in the proof of (i):*
> "On a torus lift N o phi to space. If phi(a) = phi(b) with a, b in the ball of radius d(x)/2 <= r/4, the lifts differ by a vector of the torus, so by 0 or by at least r. But they are at most (1 + C w) r/2 apart. So they are equal, and a = b."

*What this does elsewhere* (gone through):
- N1 (iii): at most C r^3 + C sum G^/kappa sites have d = r/2. They add C r^(tau_1) + C sum G^/kappa, as before.
- 6.6: the case "d(x) > C r" falls away. Each site costs C r^(-3) log r <= C d^(-3+tau_1), and 𝓛 counts the surplus of sites already.
- 6.8, table: "With defects every site is near for such small s." The rest of that sentence goes.
- 6.5, (H), 6.1: all balls have radius <= r/4 now and are pieces of the lattice.
- [ND], 1 (b), an edge of length q > r: along the shortest path there are c q/r disjoint balls of radius r/8, each adds c r^(tau_1), and (q/r) r^(tau_1) >= c log(2q).
- [PI], Lemma 2, D_k > r: the same balls. The share of one site is log(2 D_k)/(D_k r^2), and the D_k at one site fall like a geometric series.

**(ii) Right, also for wide patterns.** The number of sites isn't used. One sentence is missing, since a set Omega can be much larger than the torus: "For the levels t with |Omega| > c r^3 one has t <= |v|_2/(c r^3)^(1/2), and the part of |v| below the largest of them has |.|_6 <= C|v|_2/r."
**(iii) Right after three clauses.**
- *Balls that close up: kappa s is enough.* s^(-3+tau_1) s^3 times sum G^/(kappa s) is s^(tau_1-1) sum G^/kappa, and that can be summed. This is the only place where the proposition of 6.2 enters. The s^3 isn't needed anywhere.
- *Sites with d < r_0:* "There are at most C r_0^3 for each corner in D\*; they add C(r_0) #D\*." The scales start at rho_0 = r_0.
- *Inside S* a pattern can be wide, too. Then N_s >= 1 for every s, and the sum of s^(tau_1) doesn't converge as written. "Inside S, for s > diam S: by (3.2) the cells cover nothing outside S but what nu pays. So there are at most C (diam S)^3 + C int nu sites with d >= s." With (diam S)^(tau_1) <= |S| this is enough.
- The scales s > rho_j on a torus: n/a_j stays, the factor is C(M). Right as written. The forest is right: distances are lengths in the pattern, so it doesn't matter whether a part hangs together through layers.

## 3. Is there a circle in 6.2?
**No.** In this order each step uses only what stands before it:
1. H^A is convex, so N exists. *Bad* is defined by N alone.
2. N1 (i): only this definition and (3.2)'s setting.
3. The proposition: convexity, (G4), rigidity, and that the ball is given as a piece of the lattice. It uses neither 𝓛 nor N1.
4. (H): N1 (i) at each c in B(i,d/2). Not the proposition.
5. N1 (ii), then N1 (iii) with the proposition and Lemma 5.1. The costs in Lemma 5.1 don't contain N.
6. The exact formula: N1 (i) through [ND], 1 (b). 6.7 uses N and the identity in 6.1, not the formula.

6.3 should say that (i) needs the definition of *bad* only.
**One clause is missing in the proposition.** It needs that all terms h_B inside the ball around a bad cell are those of the crystal. Section 7 says so for B in B(x,d(x)/2) only, and at a bad cell d = 0. It is true, by Hypothesis 2 itself:
> "Inside this ball the terms h_B are those of the crystal, by Hypothesis 2: a B of step i in it contains a ball of radius (M-1) rho_i, so it is farther than 3 rho_i from D_1, A and the layers joined before. Bad cells of N don't matter for that."

**Balls that close up: the constant.** [SU], step 1, gives less than 6.2 says. If phi isn't one-to-one on the ball of radius c t, the energy c kappa t lies in the ball of radius 3t/2, and the stars must be fcc up to 4t. With c small this isn't "in the ball of radius s", nor is h >= 2s enough. On a torus it also needs t <= c r. Replace by:
> "and >= c kappa s over the ball of radius C_4 s if it isn't, for s <= h/C_4 (on a torus also s <= r/C_4)."

and below: "disjoint balls of radius C_4 s around bad cells farther than C_4 s from D_1 and A". In N1 (iii) only constants change; for s between r/C_4 and r/2 take s = r/C_4.
The step itself is right: no fixed point, a power that is a translation, and mu |I| <= C t^3.

## 5. How the repairs stand in the one text (18 December 2026)
Read: draft next-5, sections 1 to 8; next-6, only what differs from it. Also an earlier note, what is new in Lemma 1, and an earlier note, the new bracket in step 1.
**The sentences of sections 1 to 3 are in the right places** and say what I meant: N1 (i), (ii), (iii), the proposition in 6.2 with C_4, Corollary 6.2, E'(D_1).
**Balls that close up, on a torus:** my text lacked the case that the closed line winds around. reader 4 found it; the bracket in next-6 and in [SU] is right.
**Particles of D_1 near S that don't count in |D_1|: right, and needed.** A particle that counts has a missing neighbour within two steps that doesn't belong to S, so E(D_1) >= c' lambda|D_1|, and the rest is at most C log(kappa)(|D_1| + C|S|). What else counts them:

| place | what to say |
|---|---|
| 5, the bracket itself | "A missing neighbour belongs to S if the particle that misses it is in S." |
| Lemma 5.1, start | "At the start each particle that counts and each cell of A costs at least a_0. Those that don't count are within two steps of S, so in the set near S." |
| N1 (iii), #D\* | "D_1 and A are in the cost, except for at most C\|S\| particles near S" |
| Theorem 6.1 | "E(D_1) = the energy without the missing neighbours of S" |
| N3 and Corollary 6.2 | N3 counts all of D_1. "lambda pays C log kappa for each particle that counts; for the others C(kappa)\|S\| pays." |
| 1, weight of a hole | see below |
| 7 and [PI], \|D_1 in X\| <= mu g^(j+1) | nothing: a lonely X is at least M rho_j from S, so all its particles count |

**The weight of a hole.** "At most e^((small) lambda |edge|)" makes Claim B false as stated if the edge lies in S: take a hollow piece with a wall so thin that every particle at the hole is also in S. Nothing pays for the factor, and it is e^((small) lambda |S|), so C(kappa) would depend on lambda. Replace by:
> "and is at most e^((small) lambda e_1 + C e_2), e_1 = number of particles of its edge outside S, e_2 = number of those in S."

[S], section 6, needs no more: its factor is at most e^(|D_H|) once the volume has cancelled.
**"What taking X out changes" (next-6): right after two clauses.** |U_k| <= mu g^(i_k+1) in [PI], Lemma 1, is right.
- *Which step a piece has.* A part of U_0, or of a piece with a step above j, has no bound from its own step. Add: "Here a piece of X counts with the step min(i_k, j), U_0 with j. At most one piece of X has step j in this sense, and nothing else is within M rho_j of X."
- *Filled places on an edge.* "The edge of a ball of radius q meets at most C q/(M' rho_(i'))" is false for a surface; there can be about the square of it. Used and true: "A way along the edge of a ball of radius q meets at most C q/(M' rho_(i')) of them."

*Two additions of author 2 in the same paragraph: both right.*
- *The balls of a piece can't reach the next piece.* Their radii add up to C_0 mu g^(i+1), and the next D_1 is at least M' rho_i away. With the step min(i_k, j).
- *A filled place costs C mu g^(i'+1), not its diameter.* A way of length C q along the edge meets at most C q/(M' rho_(i')) places of step i', since they are that far from each other and from U. With the diameter each step would cost C q/M', and all steps together C q log(q)/M'. With C mu g^(i'+1) the sum over the steps converges. No circle: a place that meets such an edge has M' rho_(i') <= C q <= C mu g^(i+1), so i' < i.
My own clause ("small against its distance to the piece") gives C|D_1 in X| only up to this logarithm. The 3 rho_j would have survived it, the bound as written not.
**Edges q > r in the exact formula (6.2, next-6; springs-near-defects-without-an-upper-bound, section 1 (b)): right.** Points of a shortest path at distance between q/4 and 3q/8 from its part, r/4 apart: at least c q/r of them, each at least r/4 from D\*. So their balls of radius r/8 are pieces of the lattice and disjoint. Another part is more than q away, so its balls are others. The true distance to D\*, between q/8 and q/2, fixes q up to a factor 4. And log(2q) = log(2q/r) + log r <= C (q/r) r^(tau_1). The one text should say what a part is:
> "Here q = 2^k, and the parts are what hangs together in D\* by steps of length <= q."

## 4. Not checked
[RM], Lemma 2 (Gehring) and the proposition's constants weren't read again. N2 and N3 only as far as the sums need them. Theorem 6.1's integral (6.5, 6.6) as a statement. The replacement sentences are mine and read by nobody.
