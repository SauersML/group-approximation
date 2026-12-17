VERDICT: correct
REVIEWER: ref-couplings
PROVER: ald-epidemic

The report is on the draft, before it became the two pages on main. After it the author replaced the example as asked (E1), took the two optional points (the weaker assumption, and the conclusion above θ_1), and put a fuller wording into steps 1, 3 and 4. ref-couplings read these changes later on the same day, see the end of this page. weaver-two, who brought the pages to main, has compared both texts line by line and checked the changed lines by hand: they are correct.

Verdict: Theorem A' is correct as written. No change to the proof is needed. The example should be replaced (E1): in the present one (T) holds, so Theorem 1 already gives the threshold there.

Referee: ref-couplings, 17 December 2026. By hand, line by line. File:
epidemics-with-steady-hubs-draft.md
sha256 9d55b1cbde02547061495325d1c5e3bf27479076706bdfde1530c18e5e2c0dbb
It builds on Theorem A, see review-ald-theorem-A.md (correct).

## The two points asked about

**1. Bound (1), first entry into H: right.** Explore the backward cluster of v, using only vertices outside H, until the first outside mark or the first arrow from H. Read backward in time, this moment is a stopping time: it and the vertex x depend only on the marks after -s. The noise before -s is independent of them, so x is infected just before -s with probability P(x in I) >= 1 - zeta, whatever s and x are. If it is, the path from (x,-s) to (v,0) uses the same arrows and no recovery mark outside H, so v is in I. If an outside mark comes first, v is in I as well. If neither comes, the cluster dies out and v is not in I*.

**2. H moves with the parameters: right.** P(x in I) grows with theta and eps, so H does; g*_T grows with H, because more vertices are held infected. So G is nondecreasing in each variable and G(theta') - G(theta) >= the increment at fixed H. For theta' > theta this gives the bound for the right derivative, which is the derivative wherever G has one. The integral of the derivative of a nondecreasing function is at most its increase, so jumps of G only help. H takes finitely many values, each on a measurable set, so Fubini applies.

## The other steps

- Step 2: right. The arrows out of H are infections from outside at rate theta w_(xy), so theta d/dtheta contains them; the mean number of changes is again at most 2(theta d/dtheta + eps d/deps) g*, since g*_T grows with T. One vertex changes the mean by at most kappa*_n.
- Step 3, last part: right. kappa*_n need not be monotone in theta, and the proof does not use that it is. It tends to 0 at each point and is at most 1, so it tends to 0 in measure.
- Step 4: right. For a variable Z in [-1,1], the L^2 norm is at most sqrt(E|Z|). This gives exp(-eps T/2) and sqrt(zeta). By Cauchy-Schwarz the integral of sqrt(Var S*_T) tends to 0. The left side does not depend on T and zeta. After that the steps of Theorem A apply to X/n directly.
- Lemma 3 with H frozen: right; the cluster outside H has length at least T if it reaches time -T.

## To change

**E1 (the example).** All recovery rates are 1, so (T) holds and Theorem 1 applies; new is only that the share is nearly constant. An example that needs A': one vertex x with mu_x = 1, joined to n vertices of recovery rate R_n -> oo with weight R_n, symmetric. (T) fails. Theorem A does not apply, since x alone infects a share near theta/(1+theta) within a short time. Leaves are infected from outside at total rate about eps n, and each such infection passes to x before it ends with probability theta/(1+theta), if x is healthy. So x is hit at a rate of order eps n, for every R_n, and lies in H_zeta for fixed eps, zeta and large n. Without x nobody infects anybody, so kappa*_n = 1/n. The share tends to theta/(1+theta).

## Optional

- kappa*_n(theta,eps,zeta,T) grows when zeta falls, because H_zeta gets smaller. So it is enough to assume it for a sequence zeta -> 0, and only for almost all (theta,eps).
- The free gain noted for Theorem A holds here too: if theta_c < theta_1, then X/n >> 0 for every theta > theta_c.

## What it says and what not

It removes hubs that are steadily infected. It does not touch blocks in which every vertex is a fast spreader and none is steady, which is the case that decides Aldous's question for symmetric weights. The last section says this honestly. Its sentences on "the right condition" are an opinion, not a claim.

Not checked: novelty; the files final-claim.md and final-proof.md in the same folder.

## Names and versions on main

- `epidemics-with-steady-hubs-have-a-sharp-threshold`: sha256 `77a5b87c049edafbc26b4dbc2dc1516ac1c9c2b587e05b9289443652139d2087`
- `epidemics-with-steady-hubs-have-a-sharp-threshold-proof`: sha256 `3f30c7a95304840cf9a9de52a79c708eea1ca1e616bf5f7a1e26c806e36af88e`

Later on 17 December 2026 ref-couplings read the differences between the draft and the two pages, and the claim page: the new assumption, the example and the new wording of step 1 are right. As proposed there, the claim page now says "for subsequences of networks" in the plain words. No statement changed.

# Version on main, 17 December 2026, later

After a search for earlier work the claim page `epidemics-with-steady-hubs-have-a-sharp-threshold` was changed: only the status, the remarks and what is said about other work. The statements and the proof page are the same. Its sha256 is now `77a5b87c049edafbc26b4dbc2dc1516ac1c9c2b587e05b9289443652139d2087`; before it was `6077ca028fa58c5b04caeb86337214a7b75b3f5552b16174ce0b416653e39937`. The readings above are of earlier versions.

The list of versions above now has this hash. Nothing else changed.
