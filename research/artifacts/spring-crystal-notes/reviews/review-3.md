VERDICT: the count is true, also for dislocation loops, but 2.2(e) gives only its idea. With the proof below it holds in the form that 6.6 uses:

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*
  number of ways to attach the crystal to given held places <= exp( C|D_1| + C sum_d N_d(D_1) log(2+d) ), C absolute.
With the places and the gaps, all patterns of cost n through a given place together cost at most exp( C(M) n/(kappa w^2) + C log(kappa) n/lambda ). That is far below e^(n/4), and no constant depends on the scale.
One sentence in Theorem 2.2 of the same note is false (section 4 here); the every-length text doesn't use it.

Read: quadratic-exponents-for-rare-soft-cells, 2.2 and 3.1 to 3.4, for defects-in-a-spring-crystal-summed-at-every-length, 6.6 and Corollary 6.2. One AI reader, by hand, 17 December 2026. The proofs in 1 and 2 are mine and read by nobody. **Corrected the same night: the argument in step 1.4 was wrong and is withdrawn. So the VERDICT above and sections 1 to 3 hold for true patterns only, not for patterns with crystal filled in.**

**Why it is so.** Far from the defects a true placement is an ordinary piece of crystal, and one needs one chart for each ball that is about as large as its distance from the defects. Two neighbouring charts of size d differ by one of C d^3 translations and 24 rotations. Nobody has to know a common lattice: around a dislocation the charts simply don't close up, and this is part of what is counted.

## 1. Question 1: the crystal attached to given places
Fix the places of D_1 in space. K = the complex of all bulk cells of a true placement with these D_1. How many K are there?

**1.1 One chart.** Let p be a free particle and let all particles within distance d of p be free.
- Start at p and go from star to star. Every star on the way is that of the fcc crystal. So this gives a map psi_p from the ball of radius k = d/(1+w) - 1 in the lattice to the particles: a path of k bonds ends within (1+w)k < d of p.
- f = y after psi_p, extended to the cells, is locally one to one with strain <= Cw. Lift straight lines: a segment of length s from f(a) has a lift of length <= s/(1-Cw). So f covers the ball of radius (1-Cw)k around p. Between two points of the ball of radius k/3 the lift of the segment ends at the right point, since the straight homotopy stays inside. So f is one to one there, and changes distances by a factor within 1 +- Cw.
So every particle within d/4 of p has exactly one label in the chart of p.

**1.2 The cover.** Cut space into dyadic cubes Q of side d_Q with distance between C_0 d_Q and 4 C_0 d_Q from D_1, C_0 a large absolute number. It depends on the places of D_1 only.
- Each cube of side d is within C d of D_1. So there are at most C N_d(D_1) of them.
- Free particles within C_0 of D_1 are treated one by one: at most C|D_1|.
- In each cube with free particles choose one, p_Q. V_Q = the particles with labels up to C d_Q in its chart. The V_Q cover all free particles. Each V_Q meets at most C others, all of comparable size.

**1.3 The gluing.** If V_Q and V_Q' meet, then p_Q' has a label v in the chart of Q with |v| <= C d_Q, and the two charts differ by v and one of 24 rotations. So C d_Q^3 choices for each such pair, and one bit for "they meet". By 1.1 two labels mean the same particle exactly if these data say so. So the free part of K is determined.
*To D_1:* a cell with a free and a held corner has its free corner x in a known cube of bounded size. The at most 12 neighbours of x in D_1 are among C particles at known places. So C choices for each x.
Together: exp( C|D_1| + C sum_d N_d(D_1) log(2+d) ). []

*Dislocation loops:* nothing changes. A loop of length l has |D_1| >= c l and N_d <= C(1 + l/d), so the scales up to l cost C l, and lambda l pays. The scales between l and the side r of the torus cost C log^2 r more; the layers pay for that, since n >= a_j at step j (reader 1).
*Grains:* if D_1 cuts the crystal into pieces, each piece has its own charts and hangs on D_1. The direction of one piece relative to another never has to be chosen.
*Holes:* what is in them is not counted here, since a hole enters only through the weight of its edge.

**1.4 After some clusters have been taken out: WITHDRAWN.** The first version of this report claimed here that a pattern with crystal filled in has a placement with strain <= 2Cw and the same held places at every step. **The argument was wrong.** For holes with any content the statement is false, too (review-30.md, section 1, next to this file). That counterexample needs obstacles about as wide as rho_i at every step, and clusters that the rule takes out are far too small for that (reader 1). So for them the statement is neither proved nor refuted here. So 1.1 to 1.3 prove the count for true patterns, that is for the first step only.
*What takes its place:* version 2 of the joined text, Lemmas N1 and N3. There the minimiser N stands in for the placement, and cells where it is badly strained count as defects and pay. I checked N1 (i) and (ii): right. N1 (iii) and N3 I have only read. For patterns from one true placement there is also a proof by reader 1 (review-6.md, section 2), which I have not checked.

## 2. Questions 2 and 3: the places and the gaps
**Order of the sum:** first the integral over the places of D_1, then the sum over the K that are possible for these places, then A and the layers. The bulk bound holds for each single choice of the places, so this is allowed.

**2.1 The gaps.** D is described from large to small: which cubes of side rho_j are met, inside the cubes of side 5M rho_j that are met. That is C log M for each met cube, at every step. In sum
  C(M) sum_j N_(rho_j)(D) <= C(M) ( |S| + sum_j n/a_j ) <= C(M) ( |S| + n/(a_0 (1 - 1/g)) ).
- **Who pays:** the two partners themselves. Two groups at distance ~ rho_J are both still there at step J only if each has cost >= a_J = a_0 g^J. The gap has about rho_J^3 places, so its logarithm is C J log M. This has to stay below a_0 g^J for all J, which means a_0 >= C log M/(g - 1). As kappa comes after M, this is fulfilled.
- A cheap group with a far partner doesn't occur in the sum. It was taken out before, or bad layers had been joined to it, and these pay.
- 1/(1 - 1/g) can be large, as g - 1 is about s_1 c_0 k/8. It depends on w1 and M only, and kappa comes later.
- For each part and each step there is one more bounded choice: kept because it is expensive, joined with its layers, or part of a star. The value of t_L is summed with e^(-c t_L).

**2.2 The places.** After 2.1 each held particle is in a known cube of side r_0. So log(C r_0^3) for its place in it, and the integral over a unit cube is at most 1. **So the continuous places are counted,** but the text says it in half a line. In the crystal a site has the weight of about kappa^(-3/2) instead of 1; this gives C log kappa for each held particle. lambda pays, so lambda >= C log kappa is needed.
- *The position of the whole* on the torus isn't covered by this. It is one of the slow motions and costs C log(kappa r), as in Theorem 6.1. n >= a_j pays. Inside S everything is placed relative to S.
- *Places and labels are counted twice for groups that are far apart* (the vector between them once in space, once in labels). For an upper bound this does no harm.

**2.3 A and the layers** have labels only. Take one fixed placement for each pair (places of D_1, K'), for true patterns the true one. Then each cell has a place, and 2.1 can be used for all of D. In a cube of side r_0 there are C r_0^3 cells; a_0 for each cell of A pays for this.

**All together:** exp( C(M) (|S| + n/(kappa w^2)) + C log(kappa) |D_1| ), and |D_1| <= n/(c lambda). []

## 3. What should be said in the text
1. *Which distance the rule uses.* A has no places in space that D decides. So "diameter" and "distance" in section 5 have to be taken in the labels, along the bonds of the pattern. A part of diameter rho in this sense has at most (1+Cw) rho in space, so all counts in 2.1 can be made in space.
2. *The count is for given held places,* and the integral over them comes on top.
3. *The sum of N_d log d* runs up to the side of the torus. Beyond rho_j there are only C log M more scales, with N_d <= C n/a_j.
4. *Why the count still holds for patterns with crystal filled in.* Version 2 does this in N1 and N3.

## 4. A false sentence in part-2-3, Theorem 2.2
"The number of patterns with |D_1| given is <= C(kappa,M)^|D_1| up to shifts."
*Counterexample:* two vacancies at distance d with bad layers around both at all scales up to d. |D_1| is fixed, condition (N) holds with n ~ kappa w^2 d^alpha', and there are about d^3 such patterns, for every d.
*Right:* exp( C(M) n/(kappa w^2) + C log(kappa) |D_1| ), with the full cost n. The next line there ("sum over everything with D_1 given") stays true for large kappa w^2, since the sum over d of d^3 e^(-c kappa w^2 d^alpha') is then finite and small.

## 5. Not checked
The bulk bound, for which another reader is at work: the count is multiplied by it for each single pattern. The choice of the soft cells in 6.3, beyond the remark that the same counting applies to them. Whether the constants C(M) are of a reasonable size; they are not.
