**First line that fails (repairable, one number):** the collar of 2 rho_i in "Local" (part 12, section 0) and "Hypothesis 2" (one text, section 7). With the ball of radius (M-1) rho_j around the place of X, measured in the pattern without X, a defect can be nearer to X than M rho_j and still lie outside this collar. **3 rho_i is enough.** Then the statement is passed on from step to step, joined layers and terms that exist only with J included.

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*

**Verdict:** the outer step holds in both texts with the sentences in section 5. The proof for the families is right. Nothing fatal found.

One AI agent, 17 December 2026, by hand, nothing computed. No person has read this.
Read: lonely-defects-leave-small-local-terms, sections 0 to 3; an earlier note; review-21.md, sections 3 and 4; an earlier note, section 7, with 4, 5 and 6.1 as far as section 7 needs them.
**Not an outsider for:** the local statement (the first form was mine, the collar is reader 8's), the outer edges of octahedra, and the three repairs of part 12, whose report I had read before. For the families I am one: I had worked out a proof before I saw the letter, and it is the same.

## 1. The collar
**Why 2 isn't enough.** X has diameter <= rho_j in its own pattern. Distances through X can be shorter than in the crystal that replaces it: in the crystal a way of length L along a cube axis takes sqrt 2 L steps; through a turned grain in X it can take L. So two ends of X can be sqrt 2 rho_j apart in the pattern without X. If the place of X is at one end and a defect lies beyond the other end, at distance just below M rho_j from X, it is up to (M + sqrt 2) rho_j from the place, so up to 2.42 rho_j outside the ball. Then X isn't lonely and the term doesn't exist, but nothing within 2 rho_j of S shows it.
**With 3 it is passed on.** Checked for a new term of step j:
- *X lonely:* every marked site nearer than M rho_j lies within 3 rho_j of the ball. To know its distance to X one needs the bonds between them; this way lies within M rho_j of the marked site. The sentence should say so.
- *Can X be left at step j at all?* Decided within M rho_(j-1) <= rho_j/5 of X.
- *Surroundings, share, w_X:* within M rho_j/4 + R_0 + 3 rho_i of X, so in the ball.
- *X and X' too near:* each point of a way shorter than M rho_j is within M rho_j/2 of one of them, so in the balls.
- *Old S', also those that exist only with J:* the marked sites they see belong to the pattern without J, and then they are within 3 rho_i of the new support; or to an X in J, and then all within M rho_i of them lies in the new ball of X. This closes the gap that was left.
- *Joined layers:* a term of step i sees those joined before step i only. Layers joined at steps i to j-1 are marked for the new term, not for the old one in it. No conflict, if the pattern records at which step a layer was joined.

**The five uses** in three-short-pieces, section 3: all follow, with 3 in place of 2. (1) needs M >= 5. (3): the marks of the rest are >= M rho_j from X, so the pattern around them is the same with and without X. (4): a small S at the layer has no mark within 3 rho_i and lies in one ball inside the annulus, so it is a crystal term in place and on the torus; near X both have the same terms, by the same statement.

## 2. Lemma 2 and the families
- *Allowed patterns:* yes. P with the clusters found so far is a part of an allowed set, and allowed is a condition on pairs. Lemma 2 adds only what may stand beside P and J.
- *Each term once, rings too:* T_0 = all terms at X_0. A second term between the same clusters has no new cluster and gives eps without a factor v. In a ring X_0, X_1, X_2 the third term is found at X_1, when X_2 is already there. The n! is right. S_b meets no cluster of a later J, so it exists when it is found.
- *The constant e* is the same at every step and doesn't multiply. It is part of the count of new terms at step j and is paid by e^(-a_j/8). What goes on to step j+1 is e^(-m' a_j/16) alone, and old terms are never touched again.
- *The induction* (number of J, then |Q|) is right; for Q empty the sum is 1.
- *Clusters of the gas,* the author's own paragraph: right. One case isn't named: the same S in both families. If S meets a ball of one of them, it is the second or third case; a single S against itself adds zeta_S.
- *Is reader 8's version the same?* The same idea and the same wider Lemma 2. Theirs is a sketch with phi_X; the letter has the full induction for several open clusters at once. **The Claim of the letter, as in part 12, version 5, should stand, and only this one.**

## 3. The supremum over y
**One clause isn't quite enough.** That Phi - F\* and the error in Theorem 4.1 don't depend on y is right. But D_1 is defined "with places". If X carries its places, the sum over X contains an integral over them, and the integral of sup_y diverges: for every position of X in space there is a field y that fits. It is right if X is only the pattern with A and k, and the places are integrated inside w_X before the supremum. Nothing else changes: whether a term exists doesn't depend on the places.

## 4. Section 7 of the one text, and which form the induction needs
- The induction needs the local statement. "In a ball B(x,d(x)/2)" is what one uses, but alone it isn't passed on either, since old terms can depend on J. "diam < d(x)/2" is true and not passed on. Both texts now have the local statement and the ball as its consequence: the same form.
- My points on the earlier draft are built in and right as written: innermost layer, shape of U_X, the outer terms taken out first, the weaker share, the border of the set f = 0, small terms as factors of X, chains around the torus.
- Identity: every configuration once. Count: m cancels, no constant grows.
- 6.1: "edge" still says 𝓛; it has to be 𝓛 + #D\*, as in section 7. The ball B' of radius <= 2 diam B: exists, checked.

## 5. The list: these sentences, at these places
[P] = part 12, version 5. [T] = section 7 of the one text (there B for S, U_X for B(X)).

**1. The local statement.** [P] section 0, "Local". [T] "Hypothesis 2".
> "Call a site marked for step i if it belongs to D_1, to a cell of A or to a layer joined before step i. Whether a term of step i with support S exists, and which function it is, depends only on the pattern in S, on which sites within 3 rho_i of S are marked, and on the pattern within M rho_i of these marked sites."

**2. Crystal terms, with the clause on layers.** [P] section 0, the bracket after "exactly those of the perfect crystal". [T] first point under "What follows from 2".
> "S contains a ball of radius (M-1) rho_i, so all of B(x,d(x)/2) is at least (M-1) rho_i - C away from D_1 and A. Layers joined before step i lie within rho_i/10 of D_1 and A. So nothing marked lies within 3 rho_i of S, only the pattern in S counts, and by N1 (i) that is a piece of the lattice."

**3. Passed on.** [P] end of section 2, "Local, at the next step". [T] "The new terms are of the same kind", Hypothesis 2.
> "X is lonely if no site marked for step j is nearer to X than M rho_j. In the pattern without X such a site lies within 3 rho_j of the ball of radius (M-1) rho_j around the place of X: X has diameter <= rho_j, and ways through X are shorter than in the crystal by a factor of about sqrt 2 at most. The way from it to X stays within M rho_j of it. Whether X can be left at step j is decided within rho_j/5 of X. The surroundings, the share, and all cells and small terms that meet B(X) lie in the ball. An old S' of step i < j, also one that exists only with J, sees two kinds of marked sites: those of the pattern without J, which lie within 3 rho_j of the new support, and those of an X in J; all within M rho_i of the latter lies in the new ball of X. Layers joined at step i or later aren't marked for S'."

**4. Missing and extra terms.** [P] section 1, in place of "Outside B(X) the two patterns agree ... meets B(X)". [T] third point under "What follows from 2", and the sentence on small ones.
> "The patterns with and without X differ only at X, and marked sites of the rest are at least M rho_j away from X. So an S of step i that is missing with X, or exists only with X, comes within 3 rho_i of X and meets B(X). A small one ends before the first layer."

**5. The supremum.** [P] section 2, "One X". [T] "It converges for every y", after "by Claim A".
> "Here X is the pattern of the cluster with A and k. The places of its D_1 are integrated inside w_X, before the supremum over y is taken. The sum over all X at one place of sup_y |w_X(y)| is at most u, since Phi - F\* and the error in Theorem 4.1 don't depend on y."

**6. The sign.** [P] section 1, in place of the bracket after |K_Gamma|. [T] after "its weights are means over the insides of the U_X".
> "|w_X| means the quotient with |G_X| in place of G_X; this is what Theorem 4.1 bounds."

**7. Lemma 2.** [P] stays. [T] add at the end of the lemma:
> "(B may also meet balls of clusters of P.)"

**8. Families.** [P] stays; add the last two sentences. [T] in place of "A family is found step by step ... is counted, too."
> "*Families* ([OS], Claim). Let P be a pattern and Q a finite set of clusters in it. Sum over all sets J of clusters put into P, and all sets of big B that hang on Q through the balls they meet: the products of all weights add up to at most e^|Q|. (Let the pattern grow cluster by cluster and use the lemma each time. A second B between the same two clusters meets nothing new.) So all families with X weigh at most e times X. This e is paid once, in the count of the new terms of this step. It doesn't multiply from step to step."

**9. The same S twice.** [P] section 2, after the three ways.
> "The same S in both families is one of these cases, or a single S against itself, which adds zeta_S."

**10. Edge.** [T] 6.1: "a small multiple of 𝓛 + #D\* and of sum dist_sigma^2".

Sentences 1 to 4 are new in this form and read by nobody; reader 1 is asked. 5 is mine, too.

## 6. Not checked
Theorem 4.1, Corollary 6.2, N1 to N3 as proofs. That distances in patterns of the class agree with those in space up to a factor near 1 is taken from Lemma N3; the number 3 rests on it. Part 12, sections 4 and 5. Novelty.

## 7. Correction, 17 December 2026, after part 12, version 7
**The number 3 stays; my reason for it was wrong.** Found by reader 1. The factor sqrt 2 in section 1 and in sentence 3 holds only for a cluster from one placement, and a grain as wide as rho_j can't occur in a cluster that is taken out: its edge would cost c lambda rho_j^2. The right reason is theirs: X has at most mu g^(j+1) particles of D_1, disjoint balls around them have radii that add up to C mu g^(j+1), and ways are led around these balls. So a marked site is at most (2 + small) rho_j outside the ball. I have checked this, also for clusters with pieces from different placements: take the pieces out one after the other, the smallest first; each time distances between sites outside the balls change by at most C (its number of particles), and these errors add up, they don't multiply.

**Sentence 4 isn't exact.** "The patterns with and without X differ only at X" fails when X is a dislocation loop: seen through the loop and around it, the same site has two labels, so near X it isn't clear which sites both patterns have. They agree outside the balls just named. In place of it:
> "The patterns with and without X agree outside balls that lie within C mu g^(j+1) of X. So an S of step i that is missing with X, or exists only with X, comes within 3 rho_i + C mu g^(j+1) of X and meets B(X). A small one ends before the first layer."

and for the place of X:
> "The place of X is one of the sites just outside these balls, at most C mu g^(j+1) + 2 from X; share X equally among them. (If X has no D_1, the two patterns are the same, and the place is a site of X.)"

No bound changes, as C mu g^(j+1) is a tiny part of rho_j.
