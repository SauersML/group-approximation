# Last reader's report on "A crystal of springs with defects: one bound for every length"

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced and a closing remark was taken out, nothing else. `who-read-what.md` says what was changed after it.*

An AI agent without a part in the work read it by hand, from the first line to the last. No person has checked it, neither the text nor this report.
Text read: defects-in-a-spring-crystal-summed-at-every-length (355 lines). I first read version 7 in full, then the agent who asked for this reading named 7b as the one that counts; I compared the two line by line and judged the changed sentences again. Line numbers are those of 7b. All 18 checksums in an earlier note match.
**Section 6 was added later the same day,** after the authors named their three thinnest places and told me where the pages on main are. It adds repair 9 and settles point 3 of section 2. Sentences above it that it changes are marked.
Not opened: "where-to-attack", "where-d-is-used", any "draft", "where-claim-B-is-used", and every file in .

## Verdict: RIGHT AFTER REPAIRS, given the pages I could only quote
- I found no false step in the main inequality (Theorem 6.1), in Claim A, or in the induction, and no counterexample to them.
- **One step is missing at the end:** from Claim B to the hypothesis (S) (repair 1). As worded, Lemma N2 (ii) is even false for the patterns that this step needs. I believe the repair below closes it, but it is mine and read by nobody.
- Repair 2 is a wrong reference for a convergence that everything uses; the true reason is short.
- The others are clauses.
- *What "right" means here.* The text is a dense outline: many steps are one sentence. I redid what I list in section 4. The rest I found plausible or quoted. The exchange lemma rests on a page on main; I have read it now, and it is right (6.1 below). **I would still not call the whole a theorem yet:** first repairs 1 to 3 and 9 have to be written in and read.

## 1. Repairs

**1. Lines 72, 73, 200, 310: pieces that aren't connected by bonds.** The most serious one.
*What is wrong.* Distance is "the shortest path along bonds" (73). So the text needs patterns that are connected by bonds, and never says so. It is used in N2 (ii) ("if m = 0, no site is farther than C rho_j from X"), and in [ND], 3 ("the pattern is connected"). But a piece in [S] is a component of the union of balls of radius R/2. Two particles at distance sqrt2 +- d are in one piece and have no bond. So a piece can consist of several crystals that only touch. Line 310 says "by Claim B a piece with outer surface S weighs at most ... That is the hypothesis (S)", without a word on this.
*Example against N2 (ii) as worded.* A grain in a cavity, touching the wall at distance sqrt2, with no bond to it. Its surface is a cluster at infinite distance from everything else, so it is lonely. No site has the distance M rho_j/4 from it, so m = 0, case (b), and b_X is added. But the pattern fits into space, N is unstrained and pays nothing.
*Repair, in two parts.*
- Line 72: "A pattern is connected by bonds. What isn't bonded to it and lies in one of its holes belongs to the contents of that hole. S = the particles on the edge of the unbounded region outside its cells, **its half octahedra** and its bonds. (Half octahedron = a particle and four of its neighbours that form a square.) S is connected along bonds, and each particle of S has a missing neighbour."
  *Corrected on 18 December, found by author 1.* My first wording had only whole cells, and then the last sentence is false. Take a crystal with a flat square face. A particle of the second layer has all 12 neighbours. But the octahedron above it lacks its top corner, so it isn't a whole cell, and the particle lies at the tip of an open pit. With half octahedra it is right: a particle with 12 neighbours has 8 whole tetrahedra and 6 half octahedra around it, and these fill a neighbourhood of it.
- Line 310: "Let C_1, ..., C_k be the parts of a piece C that are connected by bonds, S_i their outer surfaces. Every particle of D(C) in C_i lies in S_i. Two parts touch only at distances sqrt2 +- d, and only at particles with a missing neighbour: if x has 12 neighbours, a particle at distance sqrt2 +- d from x is within 1 + O(d) of one of them, so it is bonded to it or at a forbidden distance. By Claim B each part weighs at most e^(P |f(C_i)| + C(kappa)|S_i| - c lambda|S_i|). For given places of one part there are at most C places for a part that touches it at a given particle. So all parts that hang on S_i, directly or through others, give at most a factor e^((small)|S_i|). Parts inside a hole H of another part are summed in the same way, from the inside out. Together with the factors min(Z(H'), e^(P|H'| + |D_(H')|)) this gives at most e^(P|H| + C e(H)), e(H) = number of particles on the edge of H. That is a weight a hole may have."
*What I checked of it.* That D(C) in C_i lies in S_i, with half octahedra, too: let q be a point at distance R/2 from x, and at least R/2 from all other particles, R/2 near sqrt3/2. If the segment from x to q met a triangle or square of bonds without the corner x, the meeting point would be at least sqrt(2/3) = 0.816 from all its corners, but each point of a unit square is within 0.708 of one. (|z-c|^2 = (1-t)|x-c|^2 + t|q-c|^2 - t(1-t)|x-q|^2 >= 1 - t + (3/4)t^2 >= 2/3.) And q isn't in a cell, since each point of a cell is within 0.708 of a corner. Also checked: the statement on 12 neighbours (angle at most 45 degrees). Both also by a small random test. The sum over touching parts is a standard tree sum; I did it in my head only.
With this S the words "S is connected" in line 193 are right. With S = D(C) as in [S] they aren't: neighbours on that surface may be far apart along bonds.

**2. Line 118, last bracket: absolute convergence is not Corollary 6.2.**
*What is wrong.* The rearrangement is made "once, before the first step", for all patterns of the class with H_0, on the whole torus or inside the whole of S. Corollary 6.2 is stated for patterns left before step j on a torus of side at most C M rho_j. For j = 0 that is a small torus.
*Repair:* "For a fixed torus or S the sum converges absolutely, by Theorem 6.1 for H_0 with a constant that may depend on the size: 𝓛(D\*) is at most the number of free sites, so at most C r^3 + C sum G^_c(N)/kappa by 6.3; #D\* <= C|D_1| + C|A| + C(w) sum G^_c(N)/kappa; and Lemma N3 counts the patterns. No uniform bound is needed here."

**3. Line 118, middle: which pairs of particles are at an allowed distance.**
*What is wrong.* "All other pairs are in one star, or their places come from one true placement" leaves out a free particle z and a particle x of D_1 near it. In y the place of z is new. Two free particles near the same cluster are left out, too. "Every cell is near a regular one" is quoted from a reader's report.
*Repair:* "Let z be free and x not in the star of z or of a neighbour of z. The cells around z and its neighbours cover the ball of radius 1.4 around z. If |x - z| < sqrt3 - d, then x is within 0.6 of a corner of these cells. That corner isn't free, since the star of a free particle covers the ball of radius 0.8. So it is in D_1. x isn't free for the same reason. So both are in D_1. Then either their places come from one true placement, or an annulus separates them. Both contradict 0.6 < 1 - w."
(By a small computation in the perfect lattice: 1.45 and 0.573.)
*For the cells:* "If all edges are 1 and no diagonal of an octahedron is 0, each diagonal is orthogonal to the plane of the other four corners. So the three are orthogonal with one midpoint and equal, and the cell is regular or its mirror image. The rest is compactness."

**4. Lines 8, 9, 78, 310: how large C(kappa) is.**
*What is wrong.* "For a fixed force at low temperature" needs lambda_0(kappa) <= C (kappa w^2 + log kappa). The text only says lambda >= C(kappa) and never says how large C(kappa) is. Line 9 points to a page that is unread and not in the checksum list. So lines 8 and 9 don't follow from the theorem as stated.
*Repair,* in Claim B: "C(kappa) <= C (1 + log kappa), with C depending on w1, w, M and r_0." I went through Corollary 6.2 and see only such terms: C(M, r_0)|S| from N1 (iii), log kappa for each particle of D_1 near S, C e_2 from the holes, the names.

**5. Line 213 (and [PI], section 2): a lemma that stands only in readers' reports** ([R6], 2; [R12], 3).
*Repair:* say what is used and why. "Used: two elements that meet in the filled pattern have addresses in space at distance at most C d_k. For by section 0 of [PI] a path in the filled pattern can be led around the filled places with a factor near 1, and a bond is at most 1 + w long."

**6. Line 290: "it is a factor e^(+h_B)" of X.** A small term that is missing because of X depends on sites that don't exist when X is there, so this factor has no meaning for the sample with X.
*Repair:* "A small term that is missing because of X lies wholly inside U_X. It stands in Z_id and not in Z_1. One that exists only with X stands in Z_1 only." Nothing else changes. The same in [OS], 1.

**7. Line 139: t_L as a number.** "t_L = s_1 times (T, or what breaks ...)" reads as a function of the field; then the cost n, the rule n < a_(j+1) and T_0 = c_0 n would depend on the field.
*Repair:* "In the cost t_L is the threshold at which the layer was joined, a fixed number." Theorem 6.1 has it this way already (t_L >= t).

**8. Table 2 and the checksum list: the three pages on main.** The force, the exchange lemma and the dislocation proof carry steps ("the rest of EX word for word" in [P3], 3). They have to be in the checksum list, or a reader can't check Theorem 4.1. (Table 2 has their checksums. I have fetched the pages since; all five match.)

**9. Line 185: a term is missing in (6.1).** See section 6.2.

## 2. My three weakest places, weakest first
1. **Line 310, from Claim B to (S)**, with lines 72 and 73: repair 1.
2. **3.2 together with N3 and [PI]:** the enlarged class, and that all names together cost only C (𝓛 + #D\*). I found no error. But this is words, not formulas; the induction over the history in [PI], 0, is hard to test; and a wrong count would ruin Corollary 6.2 and with it every step.
3. *(Settled, see 6.1.)* **Theorem 4.1.** Its base isn't in the list. I could rebuild the parts I name in section 4, but not the choice among about log R shells that turns the loss C (j+1)^4 T_0 into C T_0 without a logarithm. Claim A needs exactly that.
Next after these: the rows of second order with moments ([RW], 2 to 5).

## 3. The questions of the brief
- *Statements and constants.* No circle found. The order in section 9 works: g, k_0 and alpha' depend on w1, s_1, c_0 and M only; tau_1 < alpha' comes after M; delta before w; r_0 before w; kappa after all of them; a_0 = c kappa w^2 has to beat C log kappa, C log(M r_0), C (M r_0)^alpha' and 1/alpha'; lambda is last. The pressure is no circle either: nested intervals, 6.1.
- *The induction.* What step j assumes (Hypotheses 1 and 2 for i < j) is what step j - 1 gives, for short terms, long terms, terms that exist only with a cluster, and terms that are missing. Theorem 6.1 at step j uses H_j only. Torus, infinite lattice and inside of S use the same local statement. The two new sentences in 7b (285, 300) are right: a point on a way shorter than M rho_j is within M rho_j/2 of one end, and C mu g^(j+1) is far less than the other half.
- *What pays where infinitely many terms are summed.* Scales in 𝓛: tau_1 < alpha', and s^(tau_1 - 1) for bad cells. Terms h_B: m a_i/16 against C log(m M rho_i), and m cancels in the collision sum. Families: e^|Q|, paid once. Patterns: sum G^_c(N) at each level of #D\* + 𝓛. Mass s: rho^(-1/2 + C tau) for s <= 1, s^(-3/2) or better above. Shells: each takes away a fixed share.
- *Examples.*
  - One vacancy: nothing happens until a_(j+1) > n, about c lambda; then it is taken out on a torus where log^C rho_j is far below n. Fine.
  - Large dislocation loop: cost c lambda rho, taken out only at a scale far above rho. The sites it adds, about rho^2, weigh nothing as f = 0. The tube where N is strained by more than w/4 pays for itself. Fine.
  - Thin wall in the crystal: closed up it is a loop; across the torus it is never lonely. Fine.
  - Hole touching S: its edge in S costs C, not lambda. Fine with lines 73 and 139.
  - Two defects close together: one cluster, costs add. Fine.
  - Crystal wound differently: without defects it isn't part of Corollary 6.2 (n > 0); with a defect there are at most r^C windings, paid by n >= a_j. Fine.
  - Smallest torus, r near M^(1/2) rho_j: supports of old terms have radius at most rho_j/5, d <= r/2 is used rightly. Fine.
  - Grain touching a cavity wall without a bond: **breaks the wording,** repair 1.
- *Section 8.* After repair 1: P(mu) <= P_rho(mu) by [Q], and (S) with a smaller pressure implies (S) with P_rho. For mu with P(mu) < 0 the left side of (S) grows with mu, so the value at P = 0 bounds it. So [S] applies on its whole interval, and there is exactly one mu\*.

## 4. What I redid, and what I only quoted
*Redone by hand:* Lemmas 2.1 and 2.2 with their constants; (3.1), (3.2); Lemma 5.1; the gradient identity and signs in 6.1; steps (i) to (iv) in 6.2 and the determinant; the powers in the iteration of [RM]; N1 (i) to (iii); N2 (ii), the covering count; the powers in Lemmas A and B of [NC]; near part and far part in [ND], 3; 6.8; the exponents in (3), (4) and rows 1 and 2 of [RW]; inequality (2), Lemma 2, the Claim and the three collisions in [OS]; "What taking X out changes"; in Theorem 4.1 the new samples in (g3), the loss with long cells, and that the exchange loses no entropy.
*Small computations,* a few seconds: volume against edge lengths for octahedra; det((1-L) + L T) det(L + (1-L) T) >= det T, which is the entropy step; the numbers in repairs 1 and 3. No contradiction. They aren't proofs.
*Read and found plausible, not redone:* [SU], steps 2 to 4; [PI], 0 and 2; [RW], 2, rows 3 and 4, Lemma F; [BM]; [TI]; [K], C; [Q], (T2) with several marks; [P9]; [P3], 3; [E]. *(Redone since, see section 6: [SU], step 3; [PI], 0; [P3], 3; [E], 2 and 3.)*

## 5. What I did not check
- *(The pages on main stood here. I have read them now: 6.1 and 6.4.)*
- Theorems used from the literature: rigidity (John; Friesecke, James, Mueller), Brascamp and Lieb, log-Sobolev, Gehring, Kotecky and Preiss, Janiszewski.
- The page on long-range order. It isn't used for the claims. I read version 5 and not the new version 6, and didn't judge it.
- The page behind line 9 on a fixed force; the credits; priority; whether anything is known.
- The readers' reports, by instruction. Where the text leans on one ([R6], [R9], [R12]) I say so above.

## 6. Second round: the exchange lemma, and the authors' three thinnest places

By hand again, by the same AI agent; no person has checked it. Text: still 7b. I haven't seen 7c. In this section "6.1" to "6.8" with the word *text* mean the text, "(5)", "(8)" the main page.
Fetched from main, first twelve digits as in Table 2: the force and its proof; the exchange lemma and its proof; the dislocation proof.

| place | result |
|---|---|
| exchange lemma on main, with the choice among the shells | right |
| its changes for cells ([P3] 3, [E] 2 and 3) | they fit it, right |
| text 6.1 with the first order in 6.5 | the cancellation is right; **one term is missing in the display (6.1)**, and four clauses |
| text 7, Hypothesis 2 and "What taking X out changes" | right, one clause |
| text 3.2 with [PI] 0 and [SU] step 3 | right, given repairs 1 to 3 |

### 6.1 The exchange lemma
**The missing logarithm.** Let U = T_0 + N. Two inequalities hold for each shell j = 1, ..., J, J = C log R:
- (8):  log Z_1 - log Z_id <= Phi(Y'_j) - F\* + C (j+1)^4 U + C sigma A_j;
- recursion:  A_(j-1) <= A_j/8 + C ( D_j + (j+1)^4 U ),   D_j = U\* - Phi(Y'_j) >= 0,  U\* = the largest of the 2J values Phi.

Multiply both by 2^(-j) and add up. The left side of (8) doesn't depend on j, and sum 2^(-j)(j+1)^4 is a number. That is the whole trick: no single shell is chosen, a weighted mean over the shells is taken, and the wide shells have nearly all the weight. The recursion gives S_A <= C (S_D + U), as 2^(-J) A_J <= C U. In (8) the term -S_D stands against C sigma S_A, and sigma is small. What is left is C U. **So C (j+1)^4 T_0 does become C T_0.**
*Where the recursion comes from.* On Q_(j-1) both profiles are constant, so X to Y' and Y' to Y~' differ by b times the coupling, together 8 b A_j. The way from Y~' to the perfect sample costs its entropy defect, which the second exchange bounds by D_j. With A_(j-1) <= 2b W^2 + ... this is 16 b^2 A_j, b = 1/100. I checked each of the four parts of the way.
*Also redone:* the weights u and d; |(1 - 2 lam) w| < |w|; the determinant (Schur basis and Hadamard); that X' determines both samples; the gain in the conditional entropies; the block means of Y'; that every exchange starts again from the same X and Y, so nothing piles up over j.
**For cells.** These have to change, and do, correctly: convexity on all fields, so no Korn inequality and no restricted set; one partition for all shells, so T is one form; A_J <= C R^6 (T_0 + 1) from (g1) and (g2), so J = C log R is enough and kappa doesn't enter; errors at the cuts R^(-40) times a power of R times (T_0 + 1); N = log^7 R gives l^2 log^2 R/d^2 <= C log^(-4) R; (j+1)^4 <= N. (g3) holds for each sample, so the bound on the loss holds for every coupling, and that is needed for the one that is best for W. The three terms in sum |zeta|^2 <= q l^2 are fine for T_0 <= kappa R^2.
**So "the rest of EX word for word" is true.** I found nothing to repair here.

### 6.2 One spacing cancels all first-order terms
**Springs.** At the regular cell of spacing 1 + sigma: grad G_c = m grad vol_c with m = 2 sqrt2 kappa sigma/(1+sigma)^2, for both kinds of cells. The reason is that (share)/(d vol/d l) = 2 sqrt2/(1+sigma)^2 for the tetrahedron and for the octahedron. A small computation agrees, and shows G^_c >= c dist^2 near the cell.
**Terms h_B.** The first order of one h_B is a combination of the bond lengths in B', chosen with the symmetries. In the sum over all B each bond gets the same number g, since the lattice group carries any bond into any other.
**Both together.** sum_a (l_a - 1 - sigma) = 2 sqrt2 (1+sigma)^(-2) sum_c (vol_c - v_sigma) up to C sum (dist^2 + dist^3). So  pi(sigma) = P + 2 sqrt2 (kappa sigma + g)/(1+sigma)^2.
**Heat.** Let gamma_s = sum over i of the change of E_s|v_i|^2 for a unit change of the length of one bond, in the perfect crystal. By symmetry it is the same for all bonds; it is at most C min(1, s^(-2)), as the sum over i converges (Lemma F, exponent -4). Gamma = int_0^infinity gamma_s ds is of size 1. The first order of the heat is (Gamma/2) sum_a (l_a(N) - 1 - sigma).
**They cancel exactly if  pi(sigma) = sqrt2 Gamma(sigma)/(1+sigma)^2.** The same equation says that the free energy per site at fixed number of sites is stationary: a uniform stretch changes six bonds and the volume 3(1+sigma)^2/sqrt2 per site, and both ways give this formula. So the text's two descriptions of sigma_j agree.
**Only one solution.** pi' >= c kappa. Gamma is Lipschitz with a constant C: its derivative is a second-order sum with the same strain on all bonds, so the rows of [RW] and [BM] bound it. |P| <= 1, so |sigma| <= C/kappa.
**What each bond misses.** A bond at distance d from D\* misses only times s with rho^(1+2tau') >= c d, so C d^(-2+C tau'), and sum d^(-2+C tau')|strain| <= sum strain^2 + C 𝓛. Right.
**Turning.** The coefficient of a = (x,y), in the frame of a, is d/dth of R_th(x)^(-1) R_th(y); I differentiated it. It adds up to R(x)^(-1) R(y) - 1, whatever i is. The inversion in the middle of a changes the sign of the kernel, so i and its mirror image leave w_s(i) - w_s(i\*), at most C h/d_i. With the kernel h^(-3+C tau) the sum over i is rho^(C tau'), and over s it is d^(-2+C tau'). Right.
*Check:* a shear without change of volume has sum_a (l_a - 1) = 0 to first order, as the six directions give 2 times the identity. So one number is enough also for strains that aren't uniform in all directions.

**Repair 9, line 185.** 6.1 and 6.2 of the text give one more term:
  log Z <= f_j (number of sites) **- pi(sigma_j) sum (vol_c(N) - v_sigma)** - (1/2) sum G^_c(N) + (1/2) int ... .
It isn't small. For a loop that adds rho^2 sites it is about pi rho^2, and the loop pays only lambda rho. It is cancelled by the first order of the integral, in line 232, where "springs, pressures" are counted. But (6.1) doesn't show it, and "So only the integral is left" is wrong as it stands: a reader who takes (6.1) literally finds a first order of the heat with nothing against it.
*Wording:* put the term into (6.1), and after it "The second term and the first order of the integral cancel; that is the choice of sigma_j (6.5)." In line 160: "pi(sigma) = sqrt2 Gamma(sigma)/(1+sigma)^2, Gamma = the heat that one bond adds, summed over all sites and all s. The left side grows at least like c kappa sigma, and Gamma is Lipschitz with a constant C, so there is one solution."
**Clauses:**
- line 156: the multiple is 2 sqrt2 kappa sigma/(1+sigma)^2.
- line 232: bad cells and cells of A may have a large strain. There |pi||vol_c - v_sigma| <= C (1 + dist^3), which is C for each cell of D\* and a tiny part of sum G^_c(N). The same for bonds at D_1, whose shares are incomplete.
- line 231: the comparison torus of i has the side 4 d_i and that of i\* another one. The two kernels differ by less than any power of d_i (Lemma E).
- line 162: sigma_j depends on P, too. For |P - P_j| <= rho_j^(-10) it moves by at most C rho_j^(-10)/kappa.

### 6.3 Section 7 of the text: what taking X out changes
Redone: the distances in Hypothesis 2. A marked site nearer than M rho_j to X is at most M rho_j + rho_j + 2 + C mu g^(j+1) from the place of X, so less than 3 rho_j outside its ball. A third cluster X'' near the way would be within half the way plus C mu g^(j+1) of one end, so it wouldn't be lonely; the marked site belongs to the pattern without J, so it isn't in X'' itself. The layers joined before step i end within rho_i/10 of D_1 and A. An old ball that meets U_X lies in the new ball; one that doesn't is the same ball in both patterns, since a way out of it through U_X is longer than its radius.
*One clause, line 282.* The labels show how ways go from the pattern with U to the one without. The last sentence of 285 needs the other direction, too. Add: "The labels of the edge of a ball of radius q lie in a ball of radius C q of the pattern without U. A way there that avoids these balls can be lifted, bond by bond, from the border on." Then the detour works in both directions.
I found no error. This is still the place with the most steps in words.

### 6.4 3.2 with [PI] 0 and [SU] step 3; the other pages on main
**[SU], step 3: right.** I redid it with its numbers. The ball around x on which Y is one-to-one covers K if c C_3 is large against C_2. A segment that starts in K leaves it once. The lift stays below s + 1.9 s < 3 s. So a whole ball of radius 1.2 s is lifted, and no site in this copy has d < 2 C_1 rho. The shortest path from x to X has an image of length (1 + eta) s, stays in the copy, and must come to such a site: a contradiction.
**[PI], section 0: right.** The induction is over the number of exchanges between the two patterns. Of two clusters, take the one removed first. The other one was still there, and that moment is strictly nearer, so distances are known. Clusters of steps i' < i have distance at least M' rho_(i'), whichever goes first, so small clusters on a detour are few as well, and the errors add up to C mu sum g^(i+1)/(M' rho_i). For the filled pattern: fill in the order of removal; an exchange doesn't change it, as an annulus can be filled in one way only.
**3.2:** the degree and the sum that is 0 are right, with repairs 2 and 3.
**The force:** right, with two widths as well. The angles alpha, pi - alpha, pi, the area pi/3 of a cell and the equality case are redone. That free particles have cells within C w (not only C d) of regular ones comes from [P3] 2, not from this page.
**The dislocation proof, section 3:** (10) and the bound of the covariance are right. The identity int_0^2 (1-w(u)) u du = 0 works for the width d^(1-2tau') in [ND], too, since d is fixed while s runs.

### 6.5 What this changes in my verdict
**Right after repairs, now 1 to 9.** Theorem 4.1 is no longer among my weakest places. In its place, third: the number of steps in words in section 7. First and second stay: line 310 (repair 1, mine and to be read by somebody else), and 3.2 with N3. Section 2 of [PI] I have still only read, not redone.
No name led to a missing file.
