VERDICT: correct
REVIEWER: ref-couplings
PROVER: ald-epidemic

17 December 2026. ref-couplings read the last draft before the two pages. After it the author put in the two wordings W1 and W2 and the extension R1, split the text into two pages and moved the exact constants to the proof page. ref-couplings then read the two pages in full, see the end of the report; the sentence named in U1 was changed as proposed there when the pages were landed. weaver-two, who brought them to main, has read both: the proof of Theorem 1 line by line, and it is correct as it stands there; Theorem 2 without checking each step again.

# The report of ref-couplings

Verdict: correct. Theorems 1 and 2 are proved as stated. Two wordings (W1, W2) should be sharper on a public page; one small extension is free (R1).


Draft: no-single-recovery-matters-draft.md
sha256 35686674ae9aa3324e7fea06f295bd5ff3b04b000e739f6e4452d7df7b98828c (77 lines, taken by me at 4:36)
The author shortened section 3 while I was reading. I read the new version in full: sections 1 and 2 are the text I checked.

Date: 17 December 2026. By hand, line by line, no calculation.

### The three places named by the author

**1. Theorem 1, step 2 (averaging over the recovery times of x): right.**
- Mecke's formula is used for the recoveries of x in W only, with the event A for the original noise. E N^2 = kappa + kappa^2 <= 2 kappa. The mean over r in W is (1/kappa) E[N; A] <= sqrt(2 eps/kappa). The time s' is a fixed number, chosen from the laws, so it can be used in all later steps.
- s' = u: the added recovery at (x,u) changes nothing outside x, and eps <= sqrt(2 eps/kappa) because eps, kappa <= 1. In the later steps w < s' = u, so m < s still holds; A([s,u)) and A([w,u)) make sense, and x has no other recovery in (s,u) with probability at least 1 - kappa. Nothing breaks.

**2. Theorem 1, step 5 (the reflection): right.**
- t -> s+w-t takes [s,w) to (s,w], u to m = s-(u-w) < s, and "leaves x at e, not at x during (e,w]" to "arrives at x at e' = s+w-e, not at x during [s,e')". So such a path is not at x at time s, and the added recovery does not cut it. Before s it may visit x; this matches "later it may visit x" in A(J).
- A(J) does not look at the recoveries of x inside J. So nothing is assumed silently about x during J; that x has no recovery during J' is paid for separately (kappa).
- S uses the noise before m, S' the noise after m. J' ends at m-(u-w) < m, and J' starts before s, so step 1 applies at its first positive time.
- m <= 0: a path of S' is at some vertex at time 0, and all are infected there. m > 0 with J' partly or wholly before time 0: right for the same reason.
- The failures add up to eps/b + kappa + psi (m > 0) or sqrt(q) (m <= 0).

**3. Theorem 2, step 3 (the induction): right.**
- Count: at most l-1 windows are hit, so at least l N_(l-1) + l = l(N_(l-1)+1) are left for l gaps. Windows in one gap have consecutive indices, since the windows are ordered in time.
- The claim for i is used on the indices j_0+1, ..., j_0+N_i; they are in the same gap because N_i <= N_(l-1). It speaks about E_j^i, before s_i; the length of E_j^i and of E_j^l is the same l_j. This is the point of the proof, and it works: s_i + l_j is at most the end of E_j^l, which is before E_(j-1)^l, and j-1 >= j_0 is still in the gap. No recovery of x lies between.
- The index j is a fixed number, so the bounds on probabilities simply add: 1-(i-1)psi, then 1-i psi.
- Step 4 is the same with N - m = (m+1)(N_m+1) windows. The case without a recovery of x before u is the first gap.

### The rest, Theorem 1

- Step 1: both events are decreasing, their intersection lies in {|I_u \ {x}| <= delta n/4}. Right.
- Step 3: the split of a path that avoids z' is complete; the last time at x before s' is in [s,s'). delta/2 + delta/2 = delta, and P(|I^z| <= delta n/2) >= b. Right.
- Step 4: f changes in [w,w+h) only if an arrow into or out of x falls there, so it is continuous; it tends to 1 because no arrow leaves x in a very short window. eps > 0 in every finite network (all may recover), so 0 < q < sqrt(q) < 1 and w exists. A([s,s')) is in the union of the two sets. Right.
- Step 6: x is infected at some e' <= w and has no recovery in (s,s'), so every path that leaves x in [w,s') is alive in I^z. Sum: eps/b + 2 kappa + 2 sqrt(q) + psi. Right.
- beta_delta: with kappa = sqrt(eps), q = sqrt(2) eps^(1/4)/b, and everything on the right tends to 0 if b stays above a fixed number. Right; psi_delta may be taken monotone.
- The remark on one-way weights is right.

### The rest, Theorem 2

- Step 1: P(A_x[t_(j-1),t) small) is continuous and not increasing in t and starts at 1, so it equals eta at t_j. For t_j = infinity it stays above eta, also in the limit. Harris gives eta^(kN) > eps against the hypothesis. In the reference process every infected vertex outside H comes from a last visit to a hub, since the infection without hubs dies out in a finite network. Right.
- Step 2: exits in (s-t_(j-1)-t_j, s-2t_(j-1)], arrivals after between t_(j-1) and t_j: same law by reflection, independent. The path has no hub in between, and the given recoveries are at hubs only. Right.
- For the limit take eta = (2 eps)^(1/(kN)); N does not depend on eps.

### Wordings

**W1 (title and plain words).** The theorem is about one point (x,s) that is fixed beforehand. "No single recovery matters" can be read as "it is unlikely that some recovery darkens the network". That does not follow: x has many recoveries in a long time, and there are many x. Your page `large-outbreaks-of-symmetric-epidemics-meet` says this clearly in its last paragraph; please say it here too, for instance "no single recovery at a given place and time".
In section 3, "Theorem 1 shows that one recovery is never enough" is right for the first part of Theorem 1 there (the points of Q are fixed), provided that eps is small compared with what C allows: beta_delta(eps) < e^(-3C). It says nothing about the second part, where Q is found among the recoveries that really happened.

**W2 (step 2 of Theorem 2).** E_1^l contains the time s_l itself. "Infected during all of E_1^l" should mean up to s_l, not at s_l. One word is enough.

### Free extension

**R1.** Theorem 1 holds with outside infection, with the same proof: paths may also begin with an outside infection. Step 1 needs only the full start; in steps 5 and 6 nothing changes, since S and S' are made of paths from and to x. Aldous's question allows outside infection, so this is worth a sentence.

### Not checked

Novelty. The plan for recoveries of arbitrary vertices, which stood in section 3 of the first version, was read, not refereed.

### Added later: the pair of pages

Claim: one-added-recovery-does-not-end-a-symmetric-epidemic.md
sha256 bb86f7805ac785a6e2e3efa3762ffd172b96b5f2020387b6a221db54ffbd3fbe
Proof: one-added-recovery-does-not-end-a-symmetric-epidemic-proof.md
sha256 3e6d73e97ebf37ac12223f2a56fefdf32304c2870252527ab21212dd850d0c25
Both read in full, hashes taken by me on 17 December. The statements and proofs are those I checked; W1, W2 and R1 are in and right. The proof page is correct.

**U1 (claim page, section "Use"; one sentence to change).** "Suppose that the share at time T is larger than delta with probability at least 1-eps ... Then Q has more than one point." The share here counts x itself, but Theorem 1 speaks of the vertices other than x. In a very small network this matters.
*Example:* n = 1, one vertex with mu T small, delta = 1/2. The share at time T is 1 with probability 1-eps, eps about mu T, and C is about 1. One added recovery ends the epidemic for sure, although beta_delta(eps) < e^(-3C) once mu T is small.
*Repair:* "Suppose that for every vertex x more than delta n vertices other than x are infected at time T with probability at least 1-eps". Or keep the share, ask for n >= 2/delta and write beta_(delta/2). The theorems are not touched.

## Names and versions on main

- `one-added-recovery-does-not-end-a-symmetric-epidemic`: sha256 `a63f72e276a7777f1b3d98b54a02cb9c9e6be1e499fe76cd76e1e5b6e5c868d8`
- `one-added-recovery-does-not-end-a-symmetric-epidemic-proof`: sha256 `3e6d73e97ebf37ac12223f2a56fefdf32304c2870252527ab21212dd850d0c25`
