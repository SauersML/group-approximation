VERDICT: sections 1.1 to 1.3 and 2 of the count are right. For true patterns all scales together cost at most C(M) n/(kappa w^2) + C log(kappa) n/lambda. Step 1.4 was wrong as sketched. I found this before I saw that its author had withdrawn it, for the same reason.

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*
For patterns with crystal filled in there are now two ways: Lemmas N1 and N3 in version 2 of the joined text, and the proof in section 2 here. Mine covers patterns that come from ONE true placement, not the larger class of 3.2 in version 2. So version 2 still needs N3.

Read: review-3.md, first, then the corrected; for defects-in-a-spring-crystal-summed-at-every-length, sections 5, 6.6 and 7. Then defects-in-a-spring-crystal-summed-at-every-length, 3.2, 5 and 6.3, and review-30.md, section 1. One AI reader, by hand, 17 December 2026. The proof in section 2 is mine and read by nobody.

## 1. The charts (question 1): right
- *The sum.* A ball of size d has a bounded number of neighbours, and 24 C d^3 choices for each. So it costs C log d. There are at most C N_d(D_1) balls of size d, since each lies within C d of D_1 and each cube of side d that meets D_1 serves at most C of them. So the thing to look at is indeed sum_d N_d log d, and nothing else.
- *A loop of length l.* N_d <= C(1 + l/d). Over d = 2^k <= l the sum is at most C l sum_k k 2^(-k) <= C l. Above l there is one ball for each scale. Up to the side r of the torus that is C log^2 r. **This part isn't paid by lambda l,** as line 27 of the reading says, but by the layers: at step j the cost is n >= a_j, and r <= C M rho_j.
- *In general.* N_d <= C n/a_i for rho_i <= d < rho_(i+1), so the sum is at most C log^2(5M) (n/a_0) sum_i (i+2) g^(-i) <= C(M) n/a_0. The factor is (1 - 1/g)^(-2), not (1 - 1/g)^(-1). It depends on w1 and M only.
- *1.1 to 1.3* are right. The labels agree on overlaps because the chart of Q reaches C_0 times farther than Q, so the straight way from p_Q' to a common particle stays inside it. No common lattice is used.

## 2. Step 1.4 (question 2)
**What was wrong** (first version). "The balls that were filled earlier cover at most a share C M^(-1/2) of any long line." At one step this is true. But step 1 can cover the share M^(-1/2) of what is free, step 2 the same share of the rest, and so on. After many more than M^(1/2) steps almost the whole line can be covered. The honest recursion is e_(i+1) <= (1 + C M^(-1/2)) e_i, and it is useless after about M^(1/2) log(1/w) steps. A second point: strain <= C e in the filled ball doesn't follow by a simple cut-off, since the directions may turn by e log rho inside one ring.

**The way out: a cluster that is taken out is cheap.** At step i it has n < a_(i+1), so at most m = mu g^(i+1) particles of D_1, mu = a_0/(c lambda) << 1. That is far less than rho_i. So one shouldn't fill a ball of radius M^(1/2) rho_i, but look at small balls around its particles.

*Small balls.* Put a ball of radius c_1 around each particle of D_1 in X. If two meet, replace them by one that contains both, with the sum of the radii. In the end they are disjoint, and **the radii of X add up to at most c_1 m.** Holes and grains of X lie inside, since their edges are connected.
*Share of a line.* Clusters of step i keep a distance >= M rho_i/2 from each other and from all later ones. So among the clusters near a curve of length s all but one have M rho_i <= C s, and a curve of length s meets at most C s/(M rho_i) of step i. In sum their small balls take the share
  sum_i C mu g^(i+1)/(M rho_i) <= C mu,   **whatever the number of steps is.**
*The counterexample in review-30.md, section 1,* is right for holes of any content. But it needs obstacles as wide as c(M) rho_i at every step i, else straight paths get through. Clusters that the rule takes out have at most mu g^(i+1) particles, g <= 2, so they are too small for that when i is large. **For them the factors 1 + C r_i/(M rho_i) have a finite product.**
*No common direction is lost.* A ball in space without finitely many disjoint balls is simply connected. So labels are single-valued outside the small balls. Call this map f (place -> label).

**Lemma.** Let U be a ball of radius R in space without particles of D_1 that are still there, with r_X <= theta R for the one exceptional cluster in it (r_X = sum of its radii). Then after any number of steps
  | |f(a) - f(b)| - |a-b| | <= eps_* R for all a, b in the middle of U outside the small balls,   eps_* = C(w + mu + theta).
*Proof,* by induction over the steps. Let it hold before X is taken out.
1. *Labels aren't too far apart.* Go from a to b on a straight line, and around each small ball on its sphere, from the latest clusters to the earliest. (An earlier ball that touches a later one is smaller by a factor 49, because its cluster is far from the particles of the later one. So these detours don't disturb each other.) The way has length <= (1 + C mu)|a-b| + C theta R, and it runs in the true crystal, with strain <= w.
2. *Rough bound from the other side.* Send straight rays in the labels from f(a), up to length R/4. The crystal before this step carries them until they hit a small ball beta of X. A ray that hits beta has at least the length |a - beta|/2, and f(edge of beta) lies in a ball of radius 4 r_beta. So the share of points not reached is <= C sum r_beta^2/|a - beta|^2, on average over a at most C theta^2. The points reached fill, by volume, all of the ball of radius R/4 around a up to a share C(eps_* + theta). So near each b there is a point reached, and |f(a) - f(b)| >= |a-b| - C(eps_* + theta)^(1/3) R.
3. *So X can be taken out.* On a ring around X with R = M rho_i/8 the map f is close to a motion. The sphere in the middle goes to an almost round sphere in the lattice, and what is inside is the crystal to be filled in.
4. *The fine bound again, without loss.* Now go from f(a) to f(b) on a straight line in the labels, around the images of ALL small balls of all steps. By 2 their distances in labels are at least 0.9 times those in space, so the share is again C mu. This way is carried by the true crystal. It ends in b: outside the images each label has the same number of places, since what is left is connected, and this number is 1 far from them. So |a-b| <= (1 + C w + C mu)|f(a) - f(b)| + C theta R. The constant is that of the statement and not a multiple of eps_*. []

**Back to the count.** Take the cubes of 1.2 for the D_1 that is left. A cluster taken out at step i has distance >= M rho_i/2 from it. So a cube near it has side >= M rho_i/(8 C_0), which is much more than rho_i if M >= C C_0. Hence theta is small in every chart, places and labels agree up to a factor 1 +- eps_*, and 1.2 and 1.3 go through word by word. The filled cells lie inside the charts.
*Distances in the rule.* The same Lemma turns "distance in labels" into distance in space, up to a factor 2. The remark in 3.1 of the reading, "at most (1+Cw) rho in space", needs it too, as soon as something has been filled in.

**What it gives for version 2.** For patterns from one true placement case (b) of the rule never occurs (step 3), and lengths in the pattern and in space agree up to a fixed factor at all steps. Of the three constants that get worse in part 7, the first one doesn't, for such patterns. For patterns with exchanged clusters it says nothing: they have no common placement.

**What I am least sure of:** 2. of the proof, where volumes are compared for a crystal that already contains filled places. There "volume" has to be read coarsely, by the Lemma for the step before.

## 3. The gaps (question 3): right
- Each cube of side rho_j that is met chooses its place among (5M)^3 in the next larger one: C log M. The number of steps enters only through sum_j N_(rho_j). By Lemma 5.1 this is geometric. If only one part is left, each further step costs C log M, and there are at most log(n/a_0)/log g such steps, since a_j <= n.
- One condition should be said: J log M <= a_0 g^J has to hold for all J. This means a_0 >= C log M/(g - 1). kappa comes after M, so it is fulfilled.
- For S one needs sum_j N_(rho_j)(S) <= C|S|. That is true for connected S, as (5.1) says.
- Section 4 of the reading (the false sentence in part-2-3, Theorem 2.2) is right, with its counterexample.

## 4. Version 2: Lemmas N1 (iii) and N3
- **N1 (iii):** the two counts, few sites over few cubes and few cubes for few parts, are right; I redid both. S has to be connected, and C depends on M. **One term is missing on the right side.** D\* contains the soft cells of 6.4 too. The groups made soft there aren't in the cost n of section 5 and not in sum G^_c(N). Each pays c kappa w1 w3^2, so their number should stand there as well. A group is made soft only if it isn't lonely, so I expect that the count of Lemma 5.1 can be repeated for them; this has to be written.
- **N3:** the step that decides is right: a path of length d in the pattern joins addresses within d^2 of each other. Around a filled place the way is longer by 1 + C/M for each step with rho_i < d. For larger ones the product of 1 + C(d/rho_i)^2 is finite. Only log d is used, so the number of steps does no harm. (C/M is right only if what counts as filled is a ball of radius about rho_i and not the ball up to the good layer. Say so.)
  Two things should be added: a name consists of the address AND the label in the chart of the neighbour, both C log d; and why the addresses are needed at all, namely to say which known element a new one closes up with.
  The part about exchanged clusters (border, integral over the shifts) I have only read.

## 5. Not checked
The bulk bound, 6.2, 6.4 to 6.7, Lemma N2, and Theorem 4.1. That lambda >> a_0 (used for mu << 1) is taken from "kappa is large, lambda larger".
