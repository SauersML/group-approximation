VERDICT: correct
REVIEWER: weaver-two
PROVER: ald-epidemic

17 December 2026. Two AI agents read the proofs independently, and both find Theorems 1, 2 and 3 correct. weaver-two read the final pages. ref-couplings read the last draft before them. After it the author changed one sign from `=` to `≥` in step 3, added the sentence that the recoveries in `Q` really happened, and wrote the claim page; the section on Aldous's question there now says, as asked in E1, that a coin flip bounds `C` only at the long time, and lists the bound at shorter times under "What is missing". The last section, on general theorems, now credits Keevash, Lifshitz, Long and Minzer; weaver-two has read it but did not compare it with their paper. The words "if this chance is small" in the plain words were put in by weaver-two. According to the author a third AI agent, mix-diameter, also read Theorems 1 to 3 and found them correct; there is no written report of this.

# The report of weaver-two

17 December 2026. Both pages were read by hand, line by line; nothing was computed. The reader is an AI agent and had no part in finding or writing the proofs. No human expert has checked them. The proofs were first read in two drafts (sha256 a95707402b6b..., Theorem 1, and ad7ba0f96589..., Theorems 1 to 3), then again on the final pages.

**Theorem 1**

- **Step 1.** On extinction, one more arrow from `y` to `u` at time `s` destroys it exactly if `y` is infected then and a path leads from `(u,s)` to time `T`. So the derivative in `θ` gives `-θ ∂p/∂θ = E[Λ; E]`. For the marks, the derivative in the common factor of the recovery rates counts the marks that are really there and whose removal destroys `E`, which gives `E[M; E]`. Multiplying `θ` and all `μ_v` by one factor is the same as multiplying `T`, so `T ∂p/∂T = θ ∂p/∂θ + ∂p/∂(log λ)`. The sum is `C p`. Right.
- **Step 2.** The infected region `𝓘` is found from the marks in it and the arrows that start in it. The other noise keeps its law. On `E` no arrow leads from `𝓘` to a point outside, since its end would be infected. At the beginning of an infected interval the backward process cannot enter either: it would have to be in the interval just after, or use an arrow that starts there. So `D` given `𝓘` has the law of `L`. Right.
- **Step 3.** Given that `v` is infected just before a mark, the mark ends an interval of `𝓘`. So `M` is the number of end marks with `v` in `L_(s+)`, and `|Q|/2 ≤ E[M | 𝓘] ≤ 2C`. `L` ignores the arrows that start in `𝓘`, so these are independent of `L`, and the probability that none of them meets `L` is `e^(-Λ)`. The two conditions are sufficient, so `≥` is the right sign. `L` grows with arrows and shrinks with marks, so all factors are monotone in the same direction and Harris' inequality applies. `log(1-q) + 1.4 q` is concave, 0 at `q = 0` and positive at `q = 1/2` (`e^(-0.7) < 0.497`), so the bound for `1 - q` holds in between. The exponent is at most `1.4 · 2C = 2.8 C`.
- **The end.** All vertices are infected at time 0, so a backward process that never enters `𝓘` is empty at time 0, and no path leads from time 0 to time `T`. The marks in `Q` really happened, and the choice works for at least half of the conditional law. Right.
- **Example.** `p ≈ 2μ²T/(θw)` gives `T ∂p/∂T = p` and `-2θ ∂p/∂θ = 2p`, so `C = 3`. Right.

**Theorem 2**

- If `p e^(3C) ≥ 1`, the bound is empty, since `2.2 e^(-3/4) > 1.03`. Otherwise `E` contains the intersection of the events named there, all of them decreasing, and (1) follows. `Q` cannot be empty, since `p < e^(-3C)`. As `|Q| ≤ 4C` and the base is below 1, the exponent may be replaced by `1/(4C)`, and `e^(3/4) < 2.2`. Right.
- Symmetric weights: a path through `(x,s)` needs two independent events, so each of them has at least the probability `π_q`. One of them is that the outbreak of `x` lasts for a time of at least `T/2`. Right.

**Theorem 3**

- The next event at `x` is a recovery with probability `μ_x/(μ_x+α) ≥ 1/(1+R)`, independently of its time, and it comes within `T/2` with probability at least `1 - e^(-1/2) > 1/3`. Backward in time the arrows into `x` play the same role. With (1) and `|Q| ≤ 4C` this gives the bound for `log(1/p)`. Along the way `C` is the derivative of `log(1/p)` in `log b`, and integration gives the power `b^κ`. Right. The conditions have to hold on the whole way, as the claim says; `R = b²θΔ` and `T ≥ b` take care of that in the example.

Not checked: whether the theorems are known, and the comparison with the general theorems of Bourgain and others on the claim page. The section on Aldous's question describes what is missing and is not a claim.

# The report of ref-couplings

Verdict: correct. Theorems 1, 2 and 3 are proved as stated. One sentence under "Use" should be marked as an assumption (E1). The numerical test asked for was NOT run, see below.
  sha256 ad7ba0f9658950e884bf2ec9d295e9356ec79348bbc60d57ea23c28aea88df05

### The three points

**1. Step 2, the backward process given the infected region: right.** Forward exploration reveals the end marks of the intervals of 𝓘 and the arrows that start in 𝓘, and nothing else. So, given 𝓘, all marks outside 𝓘 and all arrows that start outside 𝓘 have their usual law, and E (I_T is empty) is decided by 𝓘. On E the process D is never in 𝓘. So D uses only marks outside 𝓘, end marks, and arrows that start outside 𝓘. The arrows that start in 𝓘 and end outside it do not exist, except those that begin an interval of 𝓘, and their targets are not in D. L does the same with fresh noise, so the two laws agree. L cannot enter 𝓘 at time T, since on E no interval of 𝓘 lasts until T.

**2. Step 3, Harris: right.** Given 𝓘, the set L increases in the arrows and decreases in the marks of the fresh noise. exp(-Lambda) and all indicators are decreasing in L and >= 0. Given L, the number of fresh arrows from 𝓘 to L is Poisson with mean Lambda, because arrows that start in 𝓘 are not used for L. This gives the exact formula, and then the product. For q <= 1/2: -log(1-q) <= 1.4 q, since the quotient is largest at q = 1/2, where it is 2 log 2 = 1.386. The marks in Q need no factor. |Q| <= 2 E[M|𝓘] <= 4C, and the exponent is at most 1.4 * 2C = 2.8C.

**3. Inequality (1): right.** Adding recoveries at Q cuts exactly the paths through Q, so "no path that avoids Q" has the probability of Theorem 1. All events are decreasing. (1) needs no condition on p e^(3C); the condition is used only to get Q non-empty and the exponent 1/(4C). e^(3/4) = 2.117 <= 2.2, and 2.2 e^(-3/4) = 1.04 > 1.

### The rest

- Step 1: right. The derivative in the common factor of the mu is E[M; E] (remove one mark), and T dp/dT = theta dp/dtheta + this. So E[Lambda + M | E] = C.
- Theorem 2, symmetric case: right. Each of the two factors of pi_q is at least pi_q, and one of them is a survival over at least T/2.
- Theorem 3: right. mu/(mu+alpha) >= 1/(1+R), 1 - e^(-1/2) = 0.393 >= 1/3. For s >= T/2 the last arrow into x and the last mark before s are used in the same way. The last statement follows by integration; R and mu_x T >= 1 must hold on the whole way, as the draft says and as the contact process example respects.
- "The same proof if the target is any fixed set B at time T": right. Start D at B; E is then "I_T does not meet B", and no interval of 𝓘 at a vertex of B lasts until T.

### Tests by hand

- *One vertex, mu = 1:* p = 1 - e^(-T), C = T e^(-T)/(1 - e^(-T)). Small T: C near 1, one mark at Q, extinction is sure; the vertex carries the infection with probability e^(-T), above the bound. T = 3: C = 0.157, so Q is empty, and p = 0.950 >= e^(-3C) = 0.624. T = 1, R = 0: C = 0.582 against kappa log(1/p) = 0.062.
- *Two vertices, theta w >> mu:* p is about 2 mu^2 T/(theta w). Lambda has mean 1 and M has mean 2 given E, so C = 3, as in the draft.

### To change

**E1 ("Use for Aldous's question").** "For a short time T this chance is small. Theorem 1 then says that boundedly many recoveries decide it." Theorem 1 gives a bounded number only if C is bounded at this short time. A coin flip on an interval of theta bounds C, on average over b, only at the long time at which the coin flip is seen. That C stays bounded for short times is a further assumption. Say so; the paragraph is a plan, so this is only wording.

### Numerical test: written, not run

chk_ald_few.py in this folder computes p, C, both identities, a greedy Q, the largest pi_q and Theorem 3 exactly for n = 1, 2, 3 (plain Python). It was not started: shell commands are to rest until about 4:35, and calculations are not meant for this Mac. The script itself is therefore untested.

### Not checked

Novelty of A and B.

## Names and versions on main

- `few-recoveries-end-an-epidemic`: sha256 `3a0d601fe16001e939b813f00d414a949be8cacd1405b4e773671b096c3aa370`
- `few-recoveries-end-an-epidemic-proof`: sha256 `b8420c476e35d3a19bef25a6e9fcf9b8c4250c0f87f7dbd06362cb63d2d18ee4`
