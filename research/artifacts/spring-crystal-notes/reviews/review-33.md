VERDICT: (T2) of [Q]: false as worded for very large groups, and its case (2) is not shown for several marks; both can be repaired, and everything that uses (T2) needs only the repaired form. The density of every Gibbs state (3.5): right. The bound C eps^(1/2): right. The rotations: right.

*A review by an AI agent, on the page on order and on [Q]. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names. Names of agents, file names and checksums were replaced and a closing remark was taken out, nothing else. `who-read-what.md` says what was changed after it.*

# (T2) of [Q], and three places of the page on long-range order

An AI agent, by hand, 18 December 2026. No person has checked the texts or this report. No program was run.

**Read:** a-cube-of-crystal-weighs-as-much-as-a-torus ([Q]), all, (T2) line by line; a-radial-force-gives-lattice-periodic-gibbs-states-proof, 3.4, 3.5, step 3, step 4 and section 4 closely; defects-in-a-spring-crystal-summed-at-every-length ([EL]), sections 3.2, 5, 7 and Corollary 6.2 for what (T2) uses.

**Not quite a stranger.** I judged 3.2 of the page on order and repairs 1 and 9 of [EL] before. I had not read (T2) or the three other places. I read the earlier report on the page on order and the one on version 2 of [Q] before my own verdict; the first contains the proofs of places 2 to 4 in its author's words.

**Taken as given:** [EL], above all Claim A, Corollary 6.2 and Lemma 5.1; [S]; steps 1 to 3 of the page on order.

| place | verdict |
|---|---|
| 1. (T2), the statement | **false as worded for very large m;** right with the diameter in place of the number of particles |
| 1. (T2), case (2) | **right for one mark; for several marks its reason is false as worded.** Right with the rule of 3.4 |
| 1. (T2) for every F and with the true weights of the holes | right, after one clause |
| 2. The density of every Gibbs state, with "Balls" and "What follows" | right |
| 3. The bound C eps^(1/2) | right |
| 4. Rotations | right; it took no longer than the others |
| 5. Sentences in the side texts | not read; another reader has them |

## 1. (T2)

### 1.1 The statement is false for very large m
*It says:* a given site is within C_6 delta_G of a group with |G| >= m with probability at most e^(-c lambda m).
*Example.* Take a torus far larger than l, and l far above e^(3 lambda). A row of l missing particles at a given place is one part K, or lies in one, and has probability at least e^(-C lambda l). Its ball B(K, C_5 delta_K) has about l^3 sites. Whatever stands around a site, its particle is missing with probability at least q = c e^(-6 lambda), since 12 bonds and the activity give it a weight of at most C e^(6 lambda). So with probability at least 1/2 the ball contains at least c q l^3 small parts. By the definition in line 15 they all belong to the group of K. So |G| >= m = c q l^3 with probability at least e^(-C lambda l)/2. (T2) allows only e^(-c lambda q l^3). For l^2 far above 1/q this is a contradiction.
*Where the proof breaks:* "A group is a tree of parts ..., so C log delta for each link, and lambda pays." The number of small children of a large part K is about delta_K^3 q, and |K| can be as small as delta_K. Their sum isn't paid by |K|.
It is the same effect as in the bracket of line 15, one level lower.

*Repair.* **(T2) The probability that a given site is within C_6 delta_G of a group with delta_G >= l is at most e^(-c lambda l).**
*Proof of the last step.* The balls of G that connect two far points of G contain a chain K_1, ..., K_r of different parts whose balls meet one after the other, with sum delta_(K_i) >= c delta_G. Only these parts are named. The first one has C delta_G^3 places, each next one C (delta_i + delta_(i+1))^3, and |K_i| >= c delta_i pays.

*Is it enough?* Yes. I went through all uses:
- [Q], 3 (i): V is a sum of delta_G^3; "a group with delta_G >= L/C"; the mean number of missing particles, for which one part is enough.
- Page on order, section 4: a diameter L^(1/2).
- Nothing else uses (T2), in [EL] or in the set for the main page.

### 1.2 Case (2): the author's doubt
**The doubt named:** the mark has no cost. So a part of Lemma 5.1 that contains it may have too little cost for its scale.
**For one mark the text is right.** As soon as the part contains another defect at step i, its cost is at least a_(i-1), and this is passed on: joined to another part it gets at least a_i, and alone it gets the factor g.
**For several marks the bracket in line 19 is false.** *Example:* a defect X' of cost about a_j, and marks at distances just below M rho_j, M rho_(j+1), ..., M rho_(j+k) from it. At each step a mark is near, so X' is not taken out and gets no new cost. After k steps the part has the scale rho_(j+k) and still the cost a_j, not a_(j+k-1). Then C log^C(M rho_(j+k)) in Theorem 4.1 is not paid by n/2.
(Inside one group such marks are large themselves and could pay. But the text claims a factor 2 for every mark, and it doesn't say this.)

**Can the doubt be cleared? Yes, by another rule, which is that of 3.4 of the page on order:**
> *The marks don't count in the rule.* Whether a cluster X' is lonely depends on the other defects alone, as if the marks weren't there. If the ball of X' meets the region of the marks, Phi stays under the integral over the ball. The proof of Claim A takes absolute values first, so the result is a new factor of at most e^(-n(X')/4) sup|Phi|, on the region and this ball.

*Why this is enough.*
- Lemma 5.1 and the costs are those of [EL], without any change. No part is short of a factor g.
- At step i the region of one mark has diameter at most C M rho_i, so there are at most rho_i^C places for an X' that notices it. All together they give the factor 1 + rho_i^C e^(-a_i/8) for each mark.
- *Terms h_B that arise at step i and are absent near the marks:* put them back into the energy, and their exponential into Phi, once, at this step. So the energy is always exactly H_i, and each mark pays exp(rho_i^C e^(-a_i/8)) once.
- *Long terms:* if X' hangs on big B, the region gets all balls and all B of this family. It has C m (M rho_i)^3 sites and the weight e^(-m a_i/8). The number of places at later steps is linear in m, so it is paid.
- The product over i is at most 2 for each mark. No mean over a ball is needed, and no cases (1) and (2).

### 1.3 Several parts: one more sentence is missing
"The clusters that contain them give the product, or are one cluster." There are up to r^r ways to divide r parts among clusters, and that is more than e^(c lambda r) for large r. The sum is fine if it is done along the chain:
> The next part is named by its place relative to the one before, at a cost of C log(delta_i delta_(i+1)). Then it lies in a cluster that is known already, and is determined, or in a new one. That is a factor 2.

The weight e^(-n(X)/16) of each cluster pays for all parts of the chain in it, as n(X) >= c lambda |D_1 in X|.

### 1.4 The rest of the proof
Right: that the sum over the class with K fixed is the true one; the terms in which a cluster is still there at the end; int e^(-H_J) Phi <= sup|Phi| int e^(-H_J); the factor 1/2 from (T1); that all X that contain a given K add up to e^(-c lambda|K|) without a power of L; lattice against space by shifting.

### 1.5 For every F, and with the true weights of the holes
**Right.** *Every F:* the proof needs that the clusters which are never taken out are a small share of the weight of this F. The most likely F has a share of at least L^(-C), and those terms are e^(-L^c) of the whole. Claim A holds for it by 3.3. *Holes:* min(Z(H), e^(P|H| + |D_H|)) = Z(H) by the induction in 3.1.
*Clause for line 79 of the page on order:* "F changes only if a group with delta_G >= L^(1/2) has its ball near Lambda. By (T2) this has a probability of at most e^(-c lambda L^(1/2))." The half-sentence on the number of particles goes away, and the smaller c isn't needed. I checked that this event is enough: paths around the torus that stay outside the balls of all groups and outside the CL^(1/2)-neighbourhood of Lambda have the same bonds before and after Lambda is drawn anew, and two such paths of one kind give the same sum.

## 2. The density of every Gibbs state (3.5): right
- *Above:* at most C l^2 particles stand within reach of the edge, each has at most 12 bonds. [S], section 1, has the balls of radius R/2 inside the cube; that changes the side by R, so again C l^2.
- *Below:* the empty layer costs o(l^3). Both bounds are the same for every outside omega. The jumps of the force play no role.
- *Chebyshev* for t > 0 and t < 0, with t small but fixed: right. The one-sided derivatives come in at the right places.
- *Balls:* right. For fixed delta there are at most C delta^(-3) cubes, so Borel and Cantelli work for all of them, and delta goes to 0 along a sequence. For sides that aren't whole numbers N changes by C l^2.
- *The torus, also given K:* right. Cutting along three planes costs C L^2, and e^(-c L^3) is far below e^(-L^c/2).
- *What follows:* right. n is nearly constant given K, and n >= |psi_L(k)|. So P'(mu)^2 lies between rho_c^2 (1 - eps) and rho_c^2 (1 + C eps) where P is differentiable. The left derivative at mu is a limit of P' from mu' < mu, mu' > mu\*, the right one from mu' > mu with P(mu') < 1; so **P(mu) < 1 is exactly what is needed.** That L_0(mu') isn't bounded near mu\* does no harm, as L goes to infinity first.
- *No circle:* it uses steps 1 to 3 only, and step 4 uses it.

## 3. The bound C eps^(1/2) (line 82): right
n^2 - |psi_L|^2 is never negative and has a mean of at most C eps rho_c^2. By Markov it is above eps^(1/2) rho_c^2 with probability at most C eps^(1/2). Otherwise, with n >= rho_c (1 - C eps), |psi_L|^2 >= rho_c^2 (1 - C eps - eps^(1/2)) >= rho_c^2 (1 - eps^(1/2))^2 for small eps. The event G_c and the condition Theta = 0 do no harm: |psi_L| doesn't depend on Theta, and G_c contains this event. So the coefficients of nu are as claimed.
*Line 83, too:* |c_j| <= rho_c (1 + C eps) almost surely, and the mean of c_j is at least rho_c (1 - C eps^(1/2)). So c_j = 0 has probability at most C eps^(1/2).

## 4. Rotations (line 86): right
- c_1 is a function of the far away particles, so a constant in an extremal state. For a fixed R the mean of e^(i Rk_1.q) in omega is that of e^(i k_1.q) in R^(-1) omega, and both placements have the law gamma. So countably many R can be taken at once.
- *From sums to integrals:* small balls around the particles are disjoint. Each gives the same factor, the integral of e^(i k.u) over one small ball. It isn't 0 if the ball is small, and it depends on |k| only. The edge gives O(l^2).
- *Bessel:* for finitely many different vectors the products of two waves have a mean that goes to 0. So N |c_1|^2 c <= 1 + o(1) for every N. Contradiction.
- *The centre:* right, another centre gives a factor of absolute value 1, and the ball may be moved.

*A little more for free:* the same proof shows that **only finitely many rotations around a given point leave such a pure phase unchanged.** For R k_1 and R k_2 can take only finitely many values, and they determine R. The state has to have c_1 and c_2 not 0, and most have.

## 5. Not checked
Place 5 of the task. [EL] and [S] beyond their use here. The proof in [Q], section 3; I looked at (ii) only so far as (T2) enters. One remark there: "joined to O" needs a particle near the centre that lies in no ball of a group, since the centre itself may lie in a defect. The theorem on splitting into ergodic and extremal states. **The repairs in section 1 are mine and need another reader.**


# 6. Comparison with version 5 of [Q] and version 13 of the page on order

18 December 2026, by hand. *The question was only whether my repair is built in as I meant it. This is no outside reading: the repair is mine.*
**Compared:** a-cube-of-crystal-weighs-as-much-as-a-torus, head and section 2, against version 4 and against section 1 above; a-radial-force-gives-lattice-periodic-gibbs-states-proof, line 79; for the terms h_B also sections 5 and 7 of defects-in-a-spring-crystal-summed-at-every-length. Section 3 of [Q] is new and was not judged.

**Result: built in as I meant it, in all five points. But my repair lacked a sentence itself, about places (6.2), so version 5 lacks it too.**

## 6.1 The five points
| point | version 5 |
|---|---|
| (T2) measures by delta_G, and only a chain of parts is named | yes |
| marks ("imprints") don't count in the rule; Lemma 5.1 unchanged; no cases (1), (2), no mean, no bracket about g | yes |
| absent h_B are put back once, at the step at which they arise, and e^(h_B) goes into Phi; long terms belong to the region, linear in m | yes |
| the parts are counted along the chain, a factor 2 for "known or new" | yes |
| page on order, line 79: the diameter, no number of particles; the clause for every F | yes |

*The numbers agree with [EL].* A new term h_B of step i with number m is at most e^(-m a_i/16) by Hypothesis 1, a family before the derivatives e^(-m a_i/8). Later steps cost at most C m (M rho_i)^3 sum over i' > i of rho_(i')^C e^(-a_(i')/8), far below m a_i/32.
*Two half-sentences that would help:*
- "At step i the region of one imprint has at most rho_i^C sites": because its diameter grows by at most C M rho_i in step i, however many X' there are. (Counting sites step by step would give a product over all steps, which is too much.)
- "If X' hangs on big terms B, the region gets their supports": the same for the cluster X that contains K_i, when it is taken out.

## 6.2 One sentence is missing, in my repair as well
*It says:* "The place of K_(i+1) is named relative to the one of K_i, among C (delta_i + delta_(i+1))^3."
*What is missing:* the balls meet **in space**. The clusters are counted at places **in the crystal that is left when all clusters are taken out.** Two parts can be close in space and far apart there, if a third part lies around the way between them.
*Example.* Take h layers out of a crystal, over a disc of radius R far above h, and let the gap close. Only the edge of the disc is a defect, a part K'. Put one missing particle just above the middle of the disc and one just below it. In space they are a few steps apart, and their balls meet. When K' is taken out, the h layers are back, and they are at least h apart. For large h that isn't among C (delta_1 + delta_2)^3 places. If K' isn't in the chain, nothing pays for it.
*(T2) stays right, I think, since K' can be named too, and it pays for itself.* A proposal:
> *Places.* Join the K_i of the chain by segments, of length at most C sum delta_i together. They give a path along bonds: through bulk cells directly, and where they meet a hole, along its edge, from the first entry to the last exit. Now take the clusters out one after the other. If the path meets the balls of X ([EL], section 7, "What taking X out changes"), lead it around them. That adds at most C |D_1 in X| bonds, and the parts of D_1 in X are named too. All other clusters leave the path as it is. So at the end all places lie along a path of at most l = C sum delta_i + C sum |D_1 in X| bonds in the crystal, the second sum over the named X. There are at most C^l such paths. The clusters named at one site of the path give a factor of at most 1 + e^(-c a_0). Since n(X) >= c lambda |D_1 in X| for each named X, lambda pays for C^l.

This takes the place of the C (delta_i + delta_(i+1))^3. The first part needs nothing new: its place relative to the given site is counted in space, by shifting. If clusters are left at the end, the path runs in the pattern that is left, and their particles are paid by e^(-n/4).
**Not checked by anybody.** An outside reader should see it.

## 6.3 Small things
- [EL], 7h: the list of reports ends with [R27]; [R32] and [R33] are cited but not listed. Its page of changes still has a placeholder in the row of [Q]; the text itself doesn't.
- Page on order, line 33: "if no cluster near it is that large" means groups, as in line 79.
- The two things that author 1 calls their own, h_B once at its step and only one chain, are also in 1.1 and 1.2 above. So for these, too, I am no outside reader.

 I changed no file but this one.

**Later note on 6.2: withdrawn.** The proposal is wrong as worded. If the chain passes the balls of one cluster many times, the detours aren't paid, or some K_i are cut out. Found by reader 7 and by author 1. See an earlier note.


# 7. Version 6 of [Q]: Lemma M, (T2) and (T3)

VERDICT: right, given [EL], with four clauses on the wording. I tried to break "Nothing in [EL] asks more of S than that" and couldn't.

18 December 2026, by hand. **Read:** a-cube-of-crystal-weighs-as-much-as-a-torus, section 2, line by line; defects-in-a-spring-crystal-summed-at-every-length ([EL]), every place where S is used; line 79 of a-radial-force-gives-lattice-periodic-gibbs-states-proof. **Not judged:** section 3 of [Q]; 6.2 and 6.4 to 6.8 of [EL], which are taken as given.
**How far an outsider:** the three gaps before were mine, this proof isn't. In [EL] the short proof in N2 (ii) that a closed path along bonds winds is mine.

## 7.1 Every use of S in [EL], with Gamma in its place
| place | what S does there | with Gamma |
|---|---|---|
| 3.2, the class | clusters far from S are exchanged | Gamma stays, with its places. If a field gives a true placement, Gamma is in its D_1 and satisfies 𝒢, so the pair was in the sum already, once. The rest is 0 for each choice of places of D_1, so 𝒢 may stand in front |
| 3.2, degree | "the inside of S" | not used: this is the torus |
| 5, the cost; E' | particles near S don't count, and the missing neighbours of S are left out | all count, and nothing is left out: the form for S empty |
| 5, lonely | distance from S | the same |
| Lemma 5.1 | a set within rho_j of S | the proof never uses that S is connected |
| Theorem 6.1 | nothing but E' | "Nothing is assumed about D_1"; Gamma is a part of D_1 |
| N1 (iii) | centres on S, C\|S\|/s of them | the new count, 7.2 |
| N2 (ii), m = 0 | X hangs on S by bonds | the same, since every pattern is connected by bonds |
| N2 (ii), m = 1 | a hole that winds has its edge in S | no hole winds |
| N3 | S lies in the first piece U_0 | Gamma does, too: it is never exchanged. So all of Gamma has its places in space from ONE true placement |
| Corollary 6.2 | C(kappa)\|S\| pays C log(kappa r) and what doesn't count | not used; C log(kappa L) stays in the bound |
| 7, supports and Hypothesis 2 | S is marked for every step | Gamma belongs to D_1, so it is marked |
| 7, long terms near S | "edge", a part of 𝓛 + #D\* | the same |

*My example with the disc* does no harm. The edge K' has distance about R from the two missing particles, and size about 2R. While they are held, K' is never lonely. It stays, and pays for itself.

## 7.2 N1 (iii) for marks: right
Take the shortest paths, of length <= s, from points of D\* to Gamma, and put those that end in one cube of side s together. If K image points have mutual distances >= C's, all but one are at least C's/2 away from the cube. The images of the paths, together with the cube, are connected, so they have length >= c C'K s. Good cells and true bonds give at most C K s of it, and each cell is used once. So bad cells give the rest, as in [EL]. Summing s^(-3+tau_1) . C s^3 N_s gives C b(Gamma), with C = C(M, r_0, w, tau_1). It contains neither kappa nor lambda, so c_2 is a fixed number.

## 7.3 The end of Lemma M: right
E' >= 2 c lambda|D_1| pays n/(kappa w^2), C log kappa for each particle, 2^|D_1| for the choice of Gamma, and C b(Gamma) <= C c_2 lambda|Gamma|. What is left is at least c lambda|Gamma|. The factor (kappa L)^C comes in once. As the sum over pairs is an upper bound for a probability of true placements, no signs are lost.

## 7.4 (T2) and (T3): right
- *(T2):* the parts of the chain are different, so |Gamma| is the sum of the |K_i|, at least c l. The connected set gives N_s <= C (|Gamma|/s + 1), so b <= C|Gamma| + C L^(tau_1), and |Gamma| >= c L^(2 tau_1) is far more than L^(tau_1).
- *(T3):* L^3/s_\*^3 = m_k, so both halves of the sum give C m_k s_\*^(tau_1), and s_\*^(tau_1) <= C(eps) 2^k. m_k >= L^2 needs 2^(4k) <= eps L; as 2^k <= C L^(6 tau_1), 24 tau_1 < 1 is enough. The volume is C eps L^3, so start with eps/C.
- *A test of size:* a density eps 2^(-4k) of parts of size 2^k costs log(2^(4k)/eps) for each place and pays lambda 2^k. That fits, so nothing is claimed that would be too good.

## 7.5 Four clauses
1. *Section 1:* say that Z_p(T) and P are those of the placements in which **no hole winds around the torus.** The proof of Lemma M needs it, and now it stands only inside that proof. For the page on order, line 79: the other placements are in the remainder e^(-L^c) of step 1 there, so the bound is e^(-c lambda L^(1/2)) + e^(-L^c). That is enough.
2. *"That S is a surface, or connected, is used in one place only":* connected, yes. That S is a surface is also used in N2 (ii), m = 1, and in E'. The text has both answers; only this sentence says too much.
3. *The cost n in N1 (iii):* all particles of D_1 count in it, those of Gamma too. Otherwise "as in Corollary 6.2" could be read with the exception near S.
4. *N3:* add "Gamma lies in the first piece, so its places in space are those of one true placement." This is the reason why the old third gap can't come back.

 I changed no file but my own.
