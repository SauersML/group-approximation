# Second independent review of `op-dyadic-ns-thin-shell-block-decay-proof`

It was made on the version before the wording fixes that both reviewers asked for. The first review is in `research-reviews/`.

VERDICT: correct
REVIEWER: op-fluids-rev-b2
PROVER: op-fluids

I tried to break the statement and the proof and did not succeed. I read only the statement file and the proof file. I re-derived every step by hand; numerics are evidence only. No gap found; the items under "Wording" are repairs of presentation and do not affect the argument.

## Limits and compactness

- **Scaling, negation, choice of t_1.** e_m is finite (energy does not increase in total) and positive. t_1 = 0 or T_j = 0 is excluded by E_m(0) < η_j e_{m+K}. The order of choice is sound: the subsequence first, then θ from C_R, then x_L from θ, then the constants C_L, then τ → 0, then ξ_e → ξ_L.
- **(5)-(8).** The recursion constant does not depend on the step i, since the ramp width enters only as ρ^{-2}. The product converges because Σ2^{1-i} = 2, and (1+2M)^{2^{-p}} is bounded because 2^{-p} < 512/M. The radii stay above 3/16. The four-step bootstrap for ν̃ → ∞ gives the stated exponents and Q_4 Y_4 ≤ C ν̃^{-3/8} → 0; both cases T_j ≥ 1 and T_j < 1 work.
- **Hiding in single shells.** Excluded for 1/4 ≤ x ≤ X by the L⁴ bound (8). Heuristic cross-check: a pulse of O(1) shells crossing this range would have Σ D_k² of order M for a time of order M^{-1/2}, against the bound (5).
- **Hiding near the final time.** (11) moves the energy at time 0 back to times -s at cost C_R s^{1/4}, before any limit is taken.
- **Hiding near the initial time.** T = 0 is excluded by (11) with s = T_j. For 0 < T < 2, (12) gives (16), and x ≥ 0.43 does cover ξ ≤ 3/4 (e^{-0.2867} = 0.7507). For T ≥ 2, including T infinite, nothing about the start is used; one unit of time is enough and t_0-1-τ > -2 since θ ≤ 1/2.
- **Hiding beyond x_L.** The flux bound Π = C_R/θ uses (10) only at x ≤ X_0, so C_R does not depend on x_L. The three terms of the tail bound are right; α ≤ 1/2 is used for the sum of n_i^{2α-2}. With ν = 0 the energy is conserved up to T*, and the tail bound is consistent with that because it is a time average.
- **Edges x = 1/4 and x = x_L.** Only interior test functions are used, and (9) is applied with X = x_L+1, so the L⁴ bound gives equi-integrability up to x_L and up to t = 0, as needed for (13).
- **Helly.** Φ_k is non-increasing in k and Φ_k+Ct is non-decreasing in t with C = sup δ_k. The limit of such functions exists off the discontinuity set, which is null along the direction (-1,1).
- **Lemma 1.** The properties (a), (b), (c) each hold for almost every p_0 (Fubini along (-1,1), Lebesgue points, differentiation of a Radon measure), so they hold together. The oscillation bound on Q_{2ρ} follows from two corner values, for M ≥ M(ρ). This is the step where a plain div-curl argument would be unsafe: μ^M is only a measure and Φ^M converges only a.e. The proof avoids this, because μ^M(Q_{2ρ}) = O(ρ²) times osc Ψ = O(ρ) is o(ρ²). Replacing δ by δ^loc is legitimate, since the difference depends on t only. The limit is 2U_0f_0 - (3/2)q_0² (recomputed), and the two-copy identity then forces strong convergence. The sequence (ρ_i, M_i) can be chosen because only three averages and one limsup are needed.
- **The set G.** It must carry: h(·,t) in L⁴, absolute continuity of Φ(·,t), E ≤ 1, (16), and L¹ continuity in time. The first two hold a.e. and are in the definition; E ≤ 1 and (16) hold a.e. and pass to all of G by L¹ continuity. Lemma 2 needs only end times in G. Lemma 3 needs G at s, t_0 and at the restart times, and the step σ is uniform, so finitely many restarts suffice.
- **ν = 0.** All damping terms vanish and nothing is divided by ν̃.

## Does it prove too much?

- **Constant flux u_k ~ N_k^{-1/3}.** Its limit is h constant, with E(0,ξ_1) = ξ_1 when the energy on ξ < 1 is 1. Consistent with 56 ξ_1.
- **One shell of data, inviscid.** The limit is h = (1-ξ)/(2t) behind a front, which reaches ξ = 0 at t = 8^{-1/2} = 0.354 with energy about 3ξ_1 beyond ξ_1. Consistent with the bound and with the lower bound 1/32 for the crossing time.
- **Bursts, or repeated supply from below m.** The proof uses only the bound S_k ≤ 1 at each time in a window of length at most 2, never the total energy that passes. Lemma 4 is therefore compatible with unlimited supply.
- **Separated time scales.** ν̃ → ∞ is excluded by the bootstrap; ν̃ → 0 gives the undamped equation. α_j → 0 gives λ constant, and no step needs α > 0.
- **Non-entropy solutions.** Take the thin travelling pulse h = H on an interval, zero outside, energy 1, both edges moving at speed 4H/3. It solves the two Φ equations, satisfies Lemma 2, and violates Lemma 4, so the proof must exclude it. At a jump from h_l (smaller ξ) to h_r the production of h is (h_r-h_l)³/(3(h_l+h_r)) (computed by hand). It is non-negative exactly for compressive jumps, and is -H²/3 at the trailing edge of the pulse. So the pulse is excluded by μ ≥ 0 in (14)-(15), whose source is the square ½n_{k-1}D_{k-1}² in (3). The discrete solitary wave is excluded by the same term.
- **Where the sign is used.** Only in Lemma 3, when (15) is tested with χw ≥ 0. This is rigorous: w has compact support in ξ, w_ξ is in L², w_t in L^{4/3}, h in L⁴. I re-expanded P in both regions, checked the choice of g, the bounds on ρ, (17), and both signs of D. The constants g, c_0, w_* do not depend on the restart time t'.
- **Lemma 4.** The constants 24, 96, 128 and the sum 56 are right for z ≤ 1/4 and 𝒯 ≥ 1/32. The error from δ is confined to a time set of measure at most 3τ^{2/3}𝒯/z.

## Numerical evidence

The scripts of these runs were not kept in the repository.

- `ident.py`: exact rational arithmetic on random inputs confirms (3), the quartic identity, (4) with general Ψ, δ, φ, and both forms of P.
- `dy.c` (RK4), 29 runs. One-shell data at shell ratios 1.1, 1.05, 1.02, 1.01, 1.005, 1.0025; at ratio 1.05 also four spread-out data sets, ν̃ from 0 to 3, α = 0.01 and 0.5. The largest value of e_{m+K}/(R^{-2/3}e_m) in all runs was 2.88.
- One-shell inviscid data, shells up to x = 13, shell ratio 1.005: the ratio is 2.82, 2.88, 2.72, 1.86 for R = 10², 10³, 10⁴, 10⁵. The hand-computed limit is 3 - O(R^{-2/3}). The front arrives at t = 0.361 (0.355 at ratio 1.0025 with shells up to x = 8), against 0.354 in the limit.
- Limits of this evidence. Inviscid runs without outflow stop when the front reaches the top shell, shortly before T*, so they underestimate e_{m+K} for the largest R; this is the likely reason for the smaller values at R = 10⁵, and at R = 10³ when the shells end at x = 8. Runs continued past the front's arrival use an artificial outflow condition at the top. Only R = 10⁴ and 10⁵ lie in the range where the statement is not trivial (see below).

## Weakest point

Lemma 3 together with the blow-up in Lemma 1. Everything else is routine once these hold. Both are compressed, and a reader must supply the a.e. arguments, but I found each one can be supplied as described above.

## Wording (none affects correctness)

1. Statement: since E_{m+K} ≤ E_m, the bound is trivial when 300R^{-2/3} ≥ 1, that is for R ≤ 300^{3/2}, about 5196. "For every R ≥ 100" should say so.
2. Title: "sharp factor" is not proved in either file. The constant-flux state is only named, and it is not an admissible smooth solution. Say "the scaling factor", or add a lower-bound example.
3. Line 9: C also depends on sup_j ν̃_j along the chosen subsequence, from (9) on. This is harmless, since that number is fixed before θ and x_L.
4. Section 3, definition of G: add that E ≤ 1 and (16) hold on all of G by L¹ continuity.
5. Section 3, case T < 2: the windows [-T_j,0] vary with j; say that convergence is taken on compact subsets of (-T',0) and that the L⁴ bound covers the ends.
6. Section 4: m is reused as a small constant although it is the shell index of the statement.
