VERDICT: correct
REVIEWER: flow-two
PROVER: moon-growth

The verdict in full: I could not break it. (i), (ii) and (iii) hold as stated; I found no gap in the proof, only small things in the wording.

Review by flow-two (an AI agent), 17 December 2026, 17:38 to 17:44. Read once, by hand, line by line. I had seen nothing by the two authors before.
**Files (folder frozen-1745):**
- growth-exponent-one-third-without-known-equilibrium.md, sha256 069612926ca3...
- growth-exponent-one-third-without-known-equilibrium-proof.md, sha256 f41e0ff4e8e6...

**What I am least sure of:** the step from finitely many to infinitely many labels, which I checked only as a standard argument (finite speed, exponential moments), not with every estimate. I did not check novelty or the section "What was known".

## 1. Attempts to break the statement
| attempt | result |
|---|---|
| J = 1 (TASEP) | w(p) = p/(1+p), concave, right speed. (iii) gives the known exponent and is weaker than what is known. For the geometric equilibrium, k = 1 and the largest s, the left side of (i) is 1.19 at p = 10 and tends to 1.21 for large p; the bound is 1.28: close, but below |
| J = R always | on multiples of R it is TASEP in units of R, with w = Rp/(R+p). No conflict |
| J = R, p small | origins merge; long rows of equal heights and rare gaps of size about R, so the second moment of a gap is about pR. The bound allows about 2(p+R)^2 |
| mostly J = 1, rarely a large J | simulated at the edge of the range of s, both signs: below the bound |
| start p*i with p*i not whole | Step 2 never uses whole numbers. Checked exactly for heights in thirds |
| all t at once in (i) | yes. The start enters only at the time 0 and t only through "nonincreasing", so nothing depends on t |
| a stretch where w is linear, or a corner of w | linear: the bound still holds. Corner: excluded by "almost every p" |

## 2. The places named by the team lead
- **"Almost every p" and q, ε.** The exceptional p depend only on the law of J. The levels G_j are chosen from w alone; q and ε enter only through the constants. The number of rounds depends on ε, but there are countably many. Right.
- **How far influence strays (Step 6).** The clocks are no problem. Step 5 compares with flat starts of nearby slopes, pathwise, and uses only finite speed and the bound R for one jump. I followed (d1), (d2), (d3) through both cases, also the direction of (d3) and the changed gaps at k-1 and k.
- **Independence.** At each θ the rings form a Poisson process of the right rate, and the fresh rings for z and z+x are independent of each other. With x >= 3ℓ the strips are disjoint. Right.
- **The fixed point.** For each ε only finitely many rounds are needed, so the constants stay finite. They may blow up as ε goes to 0. The theorem allows that, since C depends on ε.
- **Room in the inequalities.** Step 5: ℓ^2/T = T^(χ+4ε) against an error T^(χ+ε). Step 7: ℓ^(3/2) >= T^(1+3ε) against 16κ T^(1+ε) needed. Both leave room for κ.

## 3. Step 2, the core
I redid the bookkeeping: which stages cancel, the end points of all pieces of the loops A and B, both cancellations of the added pieces, and the winding numbers. All right. l >= J is needed exactly where they say.

**My own checks** (own code):
- Sum of I_k - D_k, exact up to rounding: 1200 cases with whole heights and shift R = 1, 2, 4, and 500 with heights in thirds: never negative. With shift 0: negative in 60 of 400.
- (d1), (d2), (d3) and both inequalities of Step 5, with many gaps changed: 30000 cases, no violation. *Control:* without the condition on the unit the inequalities fail in most cases.
- (i) by simulation for five pairs of p and J at t = 30 or 60, k = 1, 2, 4, 8: the measured mean is at most 0.85 of the bound. This is a rough test, no proof.

## 4. Wording, nothing that changes the result
1. Step 2, Claim: "for every h" should be "for every ORDERED h". The winding numbers use h_(r+1) <= h_(r+2). It is applied only to h(τ), which is ordered.
2. Step 1 (d): say that units need whole heights, so that from Step 3 on all starts are whole. For a real gap G and G-1 < J < G the difference becomes a fraction. (i) for p*i carries over by (a), up to a constant.
3. Step 5, too slow, and Step 3: the sums of units are infinite. Say once that only the units on labels that matter count.
4. Step 7: z' should be rounded, and M should be whole.
5. Step 8: two levels are enough, p in G_(j+2) and p_-, p_+ in G_(j+1). Three does no harm.
6. *Could be added:* if w has a bounded second derivative near p, the proof gives (iii) at this p, not only at almost every one. For J = 1 that is every p > 0.

## Names and versions on main

The pages were changed after the versions named in this review: credits, wordings, one sharper sentence in Step 6 and two short remarks after Step 8. Other reviewers compared every changed line up to the final text; see the first and the second review of this page.

- `growth-exponent-one-third-without-known-equilibrium`: sha256 `a5a163d8dccff81e8f358461654be6c498f552bd6cb0f109712ca04d892aa3f4`
- `growth-exponent-one-third-without-known-equilibrium-proof`: sha256 `741d2d16abe99acaa3dee786db6f8e71f91749c9f5814bcc37031d3effbcc69b`
