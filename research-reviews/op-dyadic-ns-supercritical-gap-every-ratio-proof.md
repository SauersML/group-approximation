VERDICT: correct
REVIEWER: op-fluids-rev-a
PROVER: op-fluids

This review describes the second version of the two files (after the prover's corrections of my first report). I read only the statement file and the proof file, redid every line by hand, and opened the cited papers. I found no error in the proof. One clause in the statement's literature paragraph is false for shell ratios absurdly close to 2^{1/2}; it came from my own first report, and the theorem does not depend on it (see "Still to change").

## What I checked

**Normalization.** v = N_0 u, ν' = ν N_0^{2α} does turn the system into the one with N_k = Λ^k.

**Step 0, local theory.** N_k^{s+1} u_k u_{k+1} ≤ Λ^{-s} N_k^{1-s} ‖u‖_s² and N_k^s N_{k-1} u_{k-1}² ≤ Λ^s N_{k-1}^{1-s} ‖u‖_s², both bounded for s ≥ 1 because N_k ≥ 1. The nonlinearity is a bounded bilinear map on the weighted sup space and the damping factors are ≤ 1, so the fixed point works with lifespan ≥ c/‖h‖_1. Positivity: the source N_{k-1}u_{k-1}² is a square, so the integrating factor formula gives u_k ≥ 0. The Gronwall bound for ‖u‖_s in terms of sup ‖u‖_1 is right, so the continuation criterion (T* finite implies ‖u‖_1 unbounded) is right.

**Energy identity (1).** For smooth solutions the termwise derivative series converges uniformly on compact time intervals and the flux at infinity is zero, so telescoping is legitimate. E_0 is non-increasing, hence e_k ≤ ‖h‖².

**Step 1, occupation lemma.** Rechecked: dissipation average ≤ Π (uses only 0 ≤ E_k ≤ e at the endpoints); ⟨F_i⟩ ≤ Π for i ≥ k; Cauchy-Schwarz u_i u_{i+1} = (u_i u_{i+1}^{1/2}) u_{i+1}^{1/2} with 2N_i⟨u_i²u_{i+1}⟩ ≤ Π gives (N_iΠ/2)^{1/2} e^{1/4}; ν N_i^{2α}⟨u_i²⟩ ≤ Π/2 gives the second term. After division by N_i/Λ the sums are N_k^{-b}/(Λ^b − 1) with b = 1/2, 1−α, 1, all with b ≥ 1/2, so the common constant A = Λ/(Λ^{1/2}−1) is valid. This is the only place where α ≤ 1/2 is used in the lemma. A ≥ 4 with equality at Λ = 4.

**Step 2, one-step inequality.** The trivial cases e_{k-1} = 0 and 2E_{k-1}(0) > e_{k-1} are now stated and are right, since e_k ≤ e_{k-1}. Order of choices: e = sup over all of [0,T*) of E_{k-1}; t is any time with E_k(t) > qe; s is the last earlier time with E_k(s) = pe. It exists because E_k(0) ≤ e/2 < pe < qe < E_k(t) (q > p since ε' < ε) and E_k is continuous. On [s,t] we then know E_k ≥ pe, E_{k-1} ≤ e, so u_{k-1}² ≤ εe and u_k² ≤ e. Everything used later on [s,t] follows from these.
- (3): 2νN_k^{2α} pe τ ≤ 2ν∫ΣN_i^{2α}u_i² ≤ ∫F_{k-1} since E_k(t) ≥ E_k(s). Correct, and ε/p ≤ 1/1023.
- Short time: with τ ≥ 1/(2εN_k e^{1/2}) one gets Π/2 ≤ 2εN_k e^{3/2}, and the three terms of (2) are (2ε)^{1/2}e, at most ε^{1/2}e, and 2εe. The sum is ≤ 2.48 ε^{1/2} e, so ⟨E_k⟩ ≤ 0.31 e (the proof claims only 1/2). Contradiction with pe is valid.
- Left behind: decay rate of u_{k-1} at most (3/2)N_k e^{1/2}; squared over time τ < 32A²/(N_k e^{1/2}) gives e^{96A²}. Then (q−p)e < 64A² e^{96A²} u_{k-1}(t)² and u_{k-1}(t)² < (1−q)e, so ε < ε'(1 + 64A²e^{96A²}) = ε. Valid contradiction.
- All constants ε, p, ε', q depend on A only, so on Λ only: not on ν, α, k, the data or T*. The powers of N_k and e cancel exactly at each use.

**Step 3, induction.** q Λ^{2δ} = 1, so e_k N_k^{2δ} ≤ max(e_{k-1}N_{k-1}^{2δ}, 2N_k^{2δ}E_{k-1}(0)); the last sequence is bounded for smooth data. Bound is uniform on [0,T*), and the constant for u_k is C(h)^{1/2}, as now written.

**Step 4, bootstrap.** Exponent 1 − 2γ − 2α = c − 2γ, so γ − c becomes 2(γ − c). Starts positive because c < δ. The h_k term is absorbed since h decays faster than any power, as now said. C' also depends on γ, which is harmless because finitely many steps are used. Finitely many steps reach γ ≥ 1, which contradicts blow-up. Constants here depend on ν and h, which is harmless.

**Edge cases.** k = 1 (the lemma and (1) need only F_0 and the equations for i ≥ 2; the term N_{-1}u_{-1}² dropped in u_0' is zero); α = 1/2 (c = 0 < δ); Λ near 1 and Λ large (A tends to infinity, constants degenerate but stay finite and positive); zero data and e_{k-1} = 0 (trivial); u_{k-1}(t) = 0 (then the flux on [s,t] is zero, contradiction at once).

**Numbers.** A small script confirmed the constant inequality in step 2 and the geometric sums for Λ from 1.0001 to 10^4. A crude truncated simulation (Λ = 1.3, 2, 8; α between 0.45 and 0.5) gave sup E_k / sup E_{k-1} clearly below 1. This is only a sanity check, not evidence for the proof.

**Attempts at a counterexample.** (a) Blow-up for α < 1/3: no conflict, since δ is far below 1/3 (below 10^{-673} for every Λ, see "Size of δ"). (b) Inviscid case ν = 0, where E_k cannot decrease while the solution is smooth: the short-time step then just forces blow-up soon after, which is the known behaviour, and the remark at the end of the proof is consistent. (c) Data concentrated in one high shell: covered by the term 2E_{k-1}(0). (d) The stationary cascade u_k ~ N_k^{-1/3}: the lemma scales exactly right on it. (e) Zhang's theorem gives regularity in an overlapping range for Λ > 2^{1/2}, so there is no conflict there; I did not referee that preprint and rechecked only the interior cancellation in its weighted identity. No counterexample found.

## Weakest point

The step "something is left behind" together with "the time is short" carries the whole result. It depends on E_{k-1} ≤ e holding for all times up to T*, on non-negativity (F_i ≥ 0 and the lower bound for u_{k-1}'), and on the lemma being uniform in ν. I checked these three uses separately and they hold. The price is a tiny δ, so the theorem is qualitative.

## Size of δ

The sentence "below 10^{-600} for every Λ" is correct for the δ of the proof. Put x = Λ^{1/2}, so A = x²/(x−1) ≥ 4. From ε' < e^{-96A²} ε/(64A²) = e^{-96A²}/(64A²)² and 1/log x ≤ x/(x−1) ≤ A,

  δ = −log(1−ε')/(4 log x) ≤ (A/4) ε'/(1−ε') ≤ e^{-96A²}/(16384 A³ (1−ε')) ≤ e^{-1536}/(2^{20}(1−ε')) < 10^{-673}.

A numerical scan puts the maximum at about 10^{-673.5}, near Λ = 4. As Λ tends to 1, log δ = −(384 + o(1))/(log Λ)². (My first report wrote this as exp(−384/(log Λ)²) "up to lower-order factors"; the next term in the exponent is about −576/log Λ, so that wording was too loose.)

## Corrections since the first version

All five small fixes I asked for are done and correct: the trivial cases and p < q in step 2, the use of N_{k-1} ≤ N_k, the constant C(h)^{1/2} in step 3, the absorption of h_k and the dependence of C' in step 4, and the size of δ in the statement. The rest of the proof is unchanged in substance.

## Still to change (not in the proof)

1. Statement, literature paragraph: "for Λ > 2^{1/2} this contains a much larger interval than the one here" is not true for every Λ > 2^{1/2}. Zhang's interval below 1/2 is ((1+ρ)/4, 1/2) for ρ = log 2/(2 log Λ) ≥ 1/3, of length (1−ρ)/4, and this tends to 0 as Λ decreases to 2^{1/2}, while the δ of the proof stays near 10^{-2336} there. So for Λ/2^{1/2} − 1 below roughly 10^{-2336} the present interval is the longer one. The clause and "So the new range is 1 < Λ ≤ 2^{1/2}" copy a careless remark in my first report. Suggested wording: "for Λ > 2^{1/2} this allows an interval below 1/2 which, unless Λ is within about 10^{-2300} of 2^{1/2}, is much larger than the one here; for Λ ≤ 2^{1/2} it allows no α < 1/2. So the result is new essentially for 1 < Λ ≤ 2^{1/2}, where ...".
2. Cosmetic: the final remark of the proof uses C(h) for the bound on N_k^δ u_k, where step 3 now has C(h)^{1/2}.

## Literature remarks

- Cheskidov (read in the arXiv version math/0601074v2; Crossref confirms the journal version, Trans. AMS 360, 5101-5120, same title): general λ > 1, global regularity for α ≥ 1/2, blow-up for large non-negative data when α < 1/3. Described correctly.
- arXiv 1007.3401 (Barbato, Morandin, Romito): λ_n = 2^n, dissipation λ_n², coefficient λ_n^β, Theorem A for 2 < β ≤ 5/2 and non-negative ℓ² data. With N = λ^β this is α = 1/β, Λ = 2^{1/α}, 2/5 ≤ α < 1/2. Described correctly.
- arXiv 1403.2852 (same authors), Theorem 5: k_n = 2^{βn} for every β > 0, so every shell ratio, dissipation k_n/g_n with g_n non-decreasing, k_n/g_n eventually non-decreasing and Σ 1/g_n = ∞, for example g_n = n. "Every shell ratio with a logarithmic weakening of the dissipation at α = 1/2" is a correct description. It does not contain the present theorem, which lowers the power.
- arXiv 2609.21312 (Zhang, v1, 18 Sep 2026), Theorem 1.2: α ≥ 1/3 and 4α − 1 > log 2/(2 log Λ), non-negative smooth data. The conditions and "for Λ ≤ 2^{1/2} it allows no α < 1/2" are correct; the comparison for Λ > 2^{1/2} needs the change above.
- I read the statements of these theorems, not their full proofs. My search for earlier work was short (two web searches, these papers and the survey arXiv 2209.10203), so it does not prove novelty; the statement now says its search was not exhaustive.
- Possible confusion to pre-empt: the survey arXiv 2209.10203 (section 3.2.1) quotes the result of 1007.3401 without repeating the restriction λ = 2. The original paper fixes λ = 2 and its invariant region is checked with explicit numbers, so it does not cover other shell ratios as written.
