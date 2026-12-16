---
rg: 2
id: op-dyadic-ns-thin-shell-block-decay-proof
kind: route
title: Rescaled thin-shell solutions converge to a damped Burgers equation whose energy near high frequency is controlled by comparing two shifted characteristics
target: op-dyadic-ns-thin-shell-block-decay
requires: []
---
C denotes constants that never depend on the index j; they depend on R, on x_L once that is fixed, on sup_jν̃_j once that is known to be finite, and in the lemmas on the point p_0 or on the parameters named there. Absolute continuity, sums and derivatives of sums are harmless because the solutions are smooth.

## 0. Contradiction and scaling
All u_k stay ≥ 0, because (u_k exp(∫(N_ku_{k+1}+νN_k^{2α})))' ≥ 0. For R ≤ 300^{3/2} the statement is trivial, since e_{m+K} ≤ e_m.
Let the statement fail for some R ≥ 100. Then there are Λ_j → 1, η_j → 0, parameters α_j, ν_j, N_0, data and m = m_j with e_{m+K} > 300R^{−2/3}e_m and E_m(0) < η_j e_{m+K} ≤ η_j e_m. Put e = e_m > 0, M = 1/log Λ_j → ∞, x_k = k/M, n_k = e^{x_k}, and pick t_1 < T* with E_{m+K}(t_1) ≥ 300R^{−2/3}e. For k ≥ 0 set

  a_k(t) = (M/e)^{1/2} u_{m+k}( t_1 + t M^{3/2}/(N_m e^{1/2}) ), −T_j ≤ t ≤ 0, T_j = t_1N_me^{1/2}M^{−3/2}, ν̃ = ν N_m^{2α−1}M^{3/2}e^{−1/2}.

Then for k ≥ 1
(1) a_k' = M(n_{k−1}a_{k−1}² − n_k a_k a_{k+1}) − ν̃ n_k^{2α} a_k,
and with S_k = M^{−1}Σ_{i≥k}a_i², F_k = 2n_k a_k²a_{k+1}, d_k = 2ν̃M^{−1}Σ_{i≥k}n_i^{2α}a_i²,
(2) S_k' = F_{k−1} − d_k (k ≥ 1), S_k ≤ 1 (k ≥ 0), so a_k² ≤ M; S_0(−T_j) ≤ η_j; S_K(0) ≥ 300R^{−2/3} =: 𝜘, with K = ⌈M X_0⌉, X_0 = log R > 4.6.
Let W = [−min(T_j,2), 0].

**Identities.** Let J_k = ½a_k² + a_ka_{k+1}, D_k = a_k − a_{k+1}. Then
(3) n_{k−1}a_{k−1}² − n_ka_ka_{k+1} = n_{k−1}J_{k−1} − n_kJ_k + ½n_{k−1}D_{k−1}² + ½(n_k − n_{k−1})a_k².
Let Ψ_k(t) satisfy Ψ_k' = F_{k−1} − δ_k and Ψ_k − Ψ_{k+1} = a_k²/M, let φ_k(t) be finitely supported in k ≥ 1, c constant. Summation by parts and 2x³y − (½x²+xy)y² = ½x⁴ − ½(y⁴−x⁴) + (x−y)²(½y²−x²) give
(4) d/dt M^{−1}Σφ_ka_k(Ψ_{k+1}−c) = M^{−1}Σφ_k'a_k(Ψ_{k+1}−c) + Σn_kJ_k(φ_{k+1}−φ_k)(Ψ_{k+2}−c) + ½Σφ_k[n_{k−1}D_{k−1}² + (n_k−n_{k−1})a_k²](Ψ_{k+1}−c) + M^{−1}Σφ_kn_k[½a_k⁴ − ½(a_{k+1}⁴−a_k⁴) + D_k²(½a_{k+1}²−a_k²)] − M^{−1}Σφ_ka_kδ_{k+1} − ν̃M^{−1}Σφ_kn_k^{2α}a_k(Ψ_{k+1}−c).

## 1. Uniform bounds
Fix X ≥ X_0. All cut-offs are φ_k = φ(x_k), 0 ≤ φ ≤ 1, φ Lipschitz with support in [1/16, X+2]; C may depend on X, and the dependence on Lip φ is at most a factor 1 + Lip φ.

*Mass.* M^{−1}Σφ_ka_k ≤ C. By (1), (3) its derivative is ≥ ½Σφ_kn_{k−1}D_{k−1}² − C(1+Lip φ) − Cν̃M^{−1}Σ_{supp φ}a_k. Hence, with μ = ∫_W M^{−1}Σ_{supp φ}a_k dt,
(5) ∫_W Σφ_kn_{k−1}D_{k−1}² dt ≤ C(1+Lip φ)(1+ν̃μ).

*Fourth powers.* Use (4) with Ψ = S, δ = d, c = 0. The left side is the derivative of a quantity in [0,C]. The term with S_{k+1} ≥ 0 in the third sum is ≥ 0; the second sum is ≥ −C Lip φ; the telescoping quartic sum is ≥ −C(1+Lip φ)M^{−2}Σa_k⁴ ≥ −C(1+Lip φ) as a_k² ≤ M; the D_k² term is ≥ −Σφ_kn_kD_k² (as a_k² ≤ M), bounded by (5) for the shifted cut-off φ(x−1/M); the δ term is ≥ −C d_{k_0}, k_0 = min supp φ, since d_k is non-increasing in k. So
(6) ∫_W M^{−1}Σφ_kn_ka_k⁴ dt ≤ C(1+Lip φ)(1 + ν̃μ + ∫_W d_{k_0}dt).
Also ∫_W d_{k_0} ≤ ∫_W d_k ≤ 1 + ∫_W F_{k−1} for k ≤ k_0; averaging over a block of ≥ ρM indices k ≤ k_0 and using Cauchy-Schwarz,
(7) ∫_W d_{k_0}dt ≤ 1 + Cρ^{−1}(Q Y)^{1/2}, where Q, Y are ∫_W M^{−1}Σa_k² dt, ∫_W M^{−1}Σa_k⁴dt over the block (enlarged by one index).
Let Y(r) = ∫_W M^{−1}Σ_{r≤x_k≤X}a_k⁴dt. With an increasing ramp on [r+ρ, r+2ρ], a decreasing one on [X,X+1] and the block [r,r+ρ] we get, as Q ≤ 2,
 1 + Y(r+2ρ) ≤ Cρ^{−2}(1+ν̃)(1+Y(r))^{1/2} (ρM ≥ 8).
Start at r = 1/4 and go down with ρ_i = 2^{−i−5}, i = 1,…,p, where p is the largest number with ρ_pM ≥ 8; all radii stay ≥ 1/8. Since Y ≤ 2M always, 1+Y(1/4) ≤ Π_{i≤p}[C4^i(1+ν̃)]^{2^{1−i}} (1+2M)^{2^{−p}} and 2^{−p} ≤ C/M, so
(8) ∫_W M^{−1}Σ_{1/4≤x_k≤X}a_k⁴dt ≤ C(1+ν̃)².

*Large ν̃ is impossible.* Suppose ν̃_j → ∞ along a subsequence. Take X = X_0. For r_i = 1/4 + i/16 let Q_i = ∫_W S_{k}dt at k = ⌈r_iM⌉, Y_i = Y(r_i). As d_k ≥ 2ν̃S_k and μ ≤ CQ^{1/2}, (6), (7) with fixed ramps give Q_{i+1} ≤ Cν̃^{−1}(1+(Q_iY_i)^{1/2}) and Y_{i+1} ≤ C(1+ν̃Q_i^{1/2}+(Q_iY_i)^{1/2}). From Q_0 ≤ 2, Y_0 ≤ Cν̃²: (Q_1,Y_1) ≤ C(1,ν̃), (Q_2,Y_2) ≤ C(ν̃^{−1/2},ν̃), (Q_3,Y_3) ≤ C(ν̃^{−3/4},ν̃^{3/4}), (Q_4,Y_4) ≤ C(ν̃^{−1},ν̃^{5/8}), so Q_4 → 0 and (Q_4Y_4)^{1/2} → 0. For t' ∈ W and x_k ∈ [0.6,1] we have S_K(0) ≤ S_k(0) ≤ S_k(t') + ∫_W F_{k−1}; averaging in k, S_K(0) ≤ S_{⌈M/2⌉}(t') + C(Q_4Y_4)^{1/2}. If T_j ≥ 1 choose t' with S_{⌈M/2⌉}(t') ≤ Q_4; if T_j < 1 take t' = −T_j, where S ≤ η_j. So S_K(0) → 0, contradicting (2).

Hence, passing to a subsequence, ν̃_j → ν̃ ∈ [0,∞), α_j → α ∈ [0,1/2], T_j → T ∈ [0,∞], and by (8), (5), (7)
(9) ∫_W [ M^{−1}Σ_{1/4≤x_k≤X}a_k⁴ + Σ_{1/4≤x_k≤X}D_k² ]dt ≤ C.

## 2. Short times and the tail
By (9) and Hölder, for a block 𝔅 of indices with x-length in [0.1, 1] inside [1/4,X] and an interval I ⊂ W: |𝔅|^{−1}Σ_{𝔅}∫_I F_{k−1} ≤ C|I|^{1/4}. (10)
Let 𝔅 = {k: X_0−1 ≤ x_k ≤ X_0}. As S_K ≤ S_k for k ∈ 𝔅, for 0 ≤ s ≤ min(T_j,2)
(11) 𝜘 ≤ S_K(0) ≤ |𝔅|^{−1}Σ_{k∈𝔅}S_k(−s) + C_R s^{1/4}.
If T = 0, take s = T_j: the right side tends to 0, a contradiction. So T > 0; put T' = min(T,2). In the same way, if T < 2, then for −T_j ≤ t ≤ 0 and x_k ≥ 0.43
(12) S_k(t) ≤ η_j + C(t+T_j)^{1/4}.

*Tail.* Let 0 < θ ≤ T'/3, J = [−θ,0], ⟨·⟩ the average over J, x_L ≥ X_0, L = ⌈Mx_L⌉. For i ≥ L and k ∈ 𝔅, ∫_JF_i ≤ 1 + ∫_JF_k (energy of the shells k+1..i), and ∫_J d_L ≤ 1 + ∫_J F_{L−1} ≤ 2 + ∫_J F_k. Averaging over k ∈ 𝔅 and using (10), ⟨F_i⟩, ⟨d_L⟩ ≤ Π := C_R/θ, where C_R does not depend on x_L. Integrate (1) over J for i ≥ L+1, using a_i ≤ M^{1/2} and ⟨a_ia_{i+1}⟩ ≤ ⟨a_i²a_{i+1}⟩^{1/2}⟨a_{i+1}⟩^{1/2}:
 Mn_{i−1}⟨a_{i−1}²⟩ ≤ Mn_i(Π/2n_i)^{1/2}⟨a_{i+1}²⟩^{1/4} + ν̃n_i^{2α}⟨a_i²⟩^{1/2} + M^{1/2}/θ.
Divide by M²n_{i−1} and sum over i > L. By Hölder with M^{−1}Σ⟨a_i²⟩ ≤ 1, resp. Cauchy-Schwarz with ν̃M^{−1}Σn_i^{2α}⟨a_i²⟩ ≤ Π/2,
 ⟨S_L⟩ ≤ CΠ^{1/2}e^{−x_L/2} + CM^{−1}(ν̃Π)^{1/2} + CM^{−1/2}θ^{−1}, C absolute.
Average (11) over s ∈ (0,θ) and write E_{[k,L)} = M^{−1}Σ_{k≤i<L}a_i². First choose θ ≤ min(1/2,T'/3) so small that C_Rθ^{1/4} ≤ 𝜘/8, then x_L so large that CΠ^{1/2}e^{−x_L/2} ≤ 𝜘/8. For large j
(13) 𝜘/2 ≤ θ^{−1}∫_{−θ}^0 |𝔅|^{−1}Σ_{k∈𝔅}E_{[k,L)}(t)dt.
θ and x_L are now fixed; use (9) with X = x_L + 1. The rest of the proof shows that the limit of the right side is at most 56e^{2/3}R^{−2/3} < 110R^{−2/3} < 𝜘/2, which is the contradiction.

## 3. The limit
For k ≤ L let Φ_k = E_{[k,L)} + ∫_{min W}^t F_{L−1}. Then Φ_k' = F_{k−1} − δ_k with δ_k = 2ν̃M^{−1}Σ_{k≤i<L}n_i^{2α}a_i² ∈ [0,C], Φ_k − Φ_{k+1} = a_k²/M, 0 ≤ Φ_k ≤ C. So Φ_k is non-increasing in k and Φ_k + Ct is non-decreasing in t. Write a^M(x,t) = a_{⌊Mx⌋}(t), etc. On Ω = (1/4,x_L)×(−T',0) (if T_j < T', the functions are defined only for t ≥ −T_j → −T'; then all convergence is meant on compact time intervals in (−T',0]), after passing to a subsequence: a^M ⇀ U in L⁴, (a^M)² ⇀ q in L², (a^M)³ ⇀ f in L^{4/3}, δ^M ⇀ δ weak-* in L^∞, Φ^M → Φ a.e. (Helly, for functions monotone in both variables), and ½Mn_{k−1}D_{k−1}²dxdt ⇀ μ ≥ 0 as measures. By (9), ∬(a_k−a_{k+1})²dxdt ≤ C/M, so neighbouring indices may be exchanged in quadratic and cubic terms. Hence by (1), (3)
(14) Φ_x = −q, Φ_t = 2e^xf − δ, U_t + (3/2)(e^xq)_x = ½e^xq − ν̃e^{2αx}U + μ, μ ≥ 0.

**Lemma 1.** q = U² and f = U³ a.e.; hence a^M → U in L²_loc, and in L^p for p < 4.
Proof. For a.e. p_0 = (x_0,t_0): (a) Φ+Ct, being monotone along the direction (−1,1), is differentiable at p_0 along it, so its increment from p_0 − s(−1,1) to p_0 + s(−1,1) is ≤ C's for small s, and Φ^M → Φ at p_0 ± s(−1,1) for a.e. s; (b) p_0 is a Lebesgue point of U, q, f with values U_0, q_0, f_0; (c) μ(Q̄_{3ρ}) = O(ρ²), Q_ρ the square of half-side ρ about p_0. By (a) and monotonicity, for small ρ and M ≥ M(ρ) (large enough also that the few neighbouring indices used below stay in the squares named) the oscillation of Φ^M over Q_{2ρ} is ≤ C'ρ; in particular a_k²/M ≤ C'ρ there. Let L' = ⌈M(x_0+2ρ)⌉ and Ψ_k = Φ_k + ∫_{t_0}^t(δ_k−δ_k^{loc}), δ_k^{loc} = 2ν̃M^{−1}Σ_{k≤i<L'}n_i^{2α}a_i². The added function depends on t only and is Lipschitz, Ψ_k' = F_{k−1} − δ_k^{loc}, and on Q_{2ρ} we have δ_k^{loc} ≤ C(Φ_k−Φ_{L'}) ≤ C'ρ and osc Ψ ≤ C'ρ (new C').
Fix 0 ≤ φ ∈ C_c^∞ of the unit square, ∬φ = 1, φ_ρ(p) = φ((p−p_0)/ρ), and integrate (4) in time with φ_k(t) = φ_ρ(x_k,t) and c = c_ρ, the mean of Ψ^M over Q_ρ. The left side gives 0. The third sum, the D_k² terms, the δ^{loc} term and the ν̃ term are at most C'ρ times [μ^M(Q_{2ρ}) + ∬_{Q_{2ρ}}(1+a²)], and the telescoping quartic term tends to 0 as M → ∞. Letting M → ∞ along a subsequence that realizes the limsup and along which Ψ^M converges (weak times strong convergence in the first two sums),
 limsup_M ½∬φ_ρe^x(a^M)⁴ ≤ −∬∂_tφ_ρU(Ψ−c_ρ) − (3/2)∬∂_xφ_ρe^xq(Ψ−c_ρ) + O(ρ³).
Ψ_x = −q and Ψ_t = 2e^xf − δ^{loc} with 0 ≤ δ^{loc} ≤ C'ρ, so by (b) and Poincaré (Ψ−c_ρ)/ρ, which is bounded, converges in L¹ to −q_0y + 2e^{x_0}f_0τ in the variables (y,τ) = (p−p_0)/ρ. Dividing by ρ²e^{x_0} and letting ρ → 0,
 limsup_ρ limsup_M ½⟨(a^M)⁴⟩_ρ ≤ 2U_0f_0 − (3/2)q_0², ⟨g⟩_ρ = ρ^{−2}∬φ_ρg.
Choose ρ_i → 0 and M_i such that w_i = a^{M_i}(p_0+ρ_i·) has ⟨w_i⟩ → U_0, ⟨w_i²⟩ → q_0, ⟨w_i³⟩ → f_0 (averages with weight φ) and limsup⟨w_i⁴⟩ ≤ 4U_0f_0 − 3q_0². For two independent copies, ⟨⟨(w−w')⁴⟩⟩ = 2⟨w⁴⟩ − 8⟨w⟩⟨w³⟩ + 6⟨w²⟩² has limsup ≤ 0. So w_i → U_0 in L⁴(φ), q_0 = U_0², f_0 = U_0³. Weak convergence of a^M and (a^M)² to U and U² gives strong L²_loc convergence; with the L⁴ bound on Ω the last assertion follows. ∎

In particular δ(x,t) = 2ν̃∫_x^{x_L}e^{2αy}U²dy, and E_{[k,L)}(t) → ∫_x^{x_L}U²dy for x_k → x in L¹(Ω).

**New variables.** ξ = e^{−2x/3} ∈ (ξ_L, e^{−1/6}), e^{−1/6} > 0.84, h = e^{x/3}U, λ(ξ) = ν̃ξ^{−3α}. Then U²dx = (3/2)h²dξ and (14) becomes, on that interval times (−T',0),
(15) Φ_ξ = (3/2)h², Φ_t = 2h³ − δ, δ(ξ,t) = ∫_{ξ_L}^ξ3λh²dζ, h_t − (h²)_ξ + λh ≥ 0 (distributions),
with h ≥ 0, h ∈ L⁴, 0 ≤ δ ≤ C_L, and (3/2)∫h²(ζ,t)dζ ≤ 1 for a.e. t. Let G be the set of t with: h(·,t) ∈ L⁴, Φ(·,t) absolutely continuous with derivative (3/2)h²(·,t), and Φ(·,t') → Φ(·,t) in L¹ as t' → t in G. G has full measure (Φ+Ct is monotone in t, so it is continuous in t with values in L¹ up to countably many t). Φ(ξ_L,t) denotes the limit ξ ↓ ξ_L; it is non-decreasing on G, because Φ_t ≥ −δ and δ(ξ,·) → 0 in L¹ as ξ ↓ ξ_L. Write E(ξ,ξ';t) = Φ(ξ',t)−Φ(ξ,t) ≤ 1. If T < 2, (12) gives E(ξ_L,3/4;t) ≤ C(t+T)^{1/4}. (16) Both bounds hold for a.e. t and then for all t ∈ G by the L¹ continuity.

## 4. Two inequalities for Φ
**Lemma 2 (lower).** Let t_n < t_0 in G and let ζ:[t_n,t_0] → (ξ_L,3/4] be non-increasing and piecewise linear with speeds v = −ζ' ≥ 0. Then Φ(ζ(t_0),t_0) ≥ Φ(ζ(t_n),t_n) − ∫(v³/8 + δ(ζ(t),t))dt.
Proof. For a.e. small shift ω, t ↦ Φ(ζ(t)+ω,t) is absolutely continuous with derivative 2h³ − δ − (3/2)vh² ≥ −v³/8 − δ (the minimum over h ≥ 0 is at h = v/2). The end values are the ones in the lemma shifted by ω, because t_n, t_0 ∈ G; let ω → 0 and use the continuity of Φ(·,t_n), Φ(·,t_0) and δ(·,t) in ξ. ∎

**Lemma 3 (upper).** Let s < t_0 in G, τ = t_0 − s ≤ 1/50, ξ_L < ξ_0 ≤ 1/2, 0 < ε < 1. There is y ∈ [ξ_0,3/4] with
 Φ(y,s) ≥ Φ(ξ_0,t_0) + (y−ξ_0)³/(8τ²) + ∫_s^{t_0}δ(ξ_0,t)dt − ε.
Proof. Suppose not. For small η, ς > 0 let
 B(ξ,t) = Φ(ξ_0,t_0) − ε/2 + (ξ−ξ_0)_+³/(8(t_0+η−t)²) + (ξ_0−ξ)_+³ + ∫_t^{t_0}δ(ξ_0,·) − 2ς(t_0−t).
Let b = (ξ−ξ_0)_+/(2(t_0+η−t)) and β = (2/3)B_ξ. Then β = b² for ξ ≥ ξ_0, β = −2(ξ_0−ξ)² for ξ ≤ ξ_0, both b and β are Lipschitz, and B_t = 2b³ − δ(ξ_0,t) + 2ς. For η, ς small, B ≥ Φ + ε/4 at time s on (ξ_L,3/4] (for ξ < ξ_0 because Φ is non-decreasing in ξ). Near ξ = 3/4 we have B > Φ + 1/2 for all t ∈ G∩[s,t_0], since Φ(ξ,t) ≤ Φ(ξ_L,t)+1 ≤ Φ(ξ_L,t_0)+1 ≤ Φ(ξ_0,t_0)+1 while (1/4)³/(8·50^{−2}) > 4. We show w := (Φ−B)_+ = 0 for all t ∈ G∩[s,t_0]; at (ξ_0,t_0) this is absurd.

*Small steps in time.* For every w_* > 0 there is σ > 0 such that Φ ≤ B at time t ∈ G implies w ≤ w_* at all times t' ∈ G∩[t,t+σ]: for ξ ≤ 3/4−ϱ, by monotonicity and (15), ϱΦ(ξ,t') ≤ ∫_ξ^{ξ+ϱ}Φ(·,t') ≤ ∫_ξ^{ξ+ϱ}Φ(·,t) + C(ϱσ)^{1/4} ≤ ϱB(ξ+ϱ,t) + C(ϱσ)^{1/4}, and B(ξ+ϱ,t) ≤ B(ξ,t') + C(ϱ+σ) as B is Lipschitz; take first ϱ, then σ small. For ξ within ϱ of 3/4 we have w = 0 by the previous paragraph. So it is enough to prove: if w = 0 at time t' ∈ G and w ≤ w_* on [t',t''], then w = 0 on [t',t''], where w_* is a small number depending on ε, η, ς, h but not on t'. (Then a finite chain of steps between times of G leads from s to t_0.)

*Support.* For ξ < ξ_0, Φ(ξ)−B(ξ) ≤ Φ(ξ_0)−B(ξ_0)−(ξ_0−ξ)³ ≤ w_* − (ξ_0−ξ)³. So w has compact support in (ξ_0−w_*^{1/3}, 3/4) ⊂ (ξ_L,3/4). Where w > 0 and ξ < ξ_0, δ(ξ_0,t)−δ(ξ,t) ≤ C(Φ(ξ_0,t)−Φ(ξ,t)) ≤ C(B(ξ_0,t)+w_*−B(ξ,t)) ≤ Cw_* ≤ ς. Hence on {w > 0}, with ρ := ς + ½(δ(ξ,t)−δ(ξ_0,t)),
 w_ξ = (3/2)(h²−β), w_t = 2h³ − 2b³ − 2ρ, ς/2 ≤ ρ ≤ C.
w is bounded, w_ξ ∈ L², w_t ∈ L^{4/3}.

*The functional.* Let 0 < g < 1 be constant with 4g(b+g)(2g+3b) ≤ ς/2 everywhere, κ = b + g, D(t) = ∫(h−κ)w dξ. Testing the inequality in (15) with χ(t)w, χ ≥ 0 (allowed, as h ∈ L⁴, h² ∈ L²), and differentiating ∫κw directly,
 D' ≥ ∫_{w>0}[(h−κ)(2h³−2b³−2ρ) − (3/2)h²(h²−β)]dξ − ∫(λh+κ_t)w dξ.
Let ϑ = −(3/2)|β| − 3gb − ρ/κ. For a.e. t, ϑ and w are in W^{1,2} in ξ and w has compact support, so ∫_{w>0}ϑ(h²−β) = (2/3)∫ϑw_ξ = −(2/3)∫ϑ_ξw, and |ϑ_ξ| ≤ C(1+h²) since ρ_ξ = (3/2)λh². So D' ≥ ∫_{w>0}P − C∫(1+h²)w with
 P = ½h⁴ − 2κh³ + (3/2)βh² − 2(b³+ρ)(h−κ) − ϑ(h²−β).
If ξ ≥ ξ_0, put z = h−b; expanding,
 P = ½z⁴ − 2gz²(z+3b/2) + (ρ/κ)[(z−g)² + g² + 2gb].
If ξ < ξ_0, then b = 0, κ = g, β ≤ 0 and P = ½h⁴ − 2gh³ + (ρ/g)[(h−g)²+g²] + |ϑ||β|, at least the same expression with b = 0. As ½z⁴−2gz³ ≥ −2g²z² and (z−g)²+g² ≥ ¼z²+½g²,
 P ≥ z²[ρ/(4κ) − 2g² − 3gb] + ρg²/(2κ) ≥ ςg²/(4κ) ≥ c_0 > 0.
Next, for Lipschitz ψ(ξ), ∫h²wψ = ∫βwψ + (2/3)∫ww_ξψ = ∫βwψ − (1/3)∫w²ψ_ξ, (17) so ∫(1+h²)w ≤ C∫w ≤ Cw_*|{w>0}|. If w_* is small, D' ≥ ½c_0|{w(·,t)>0}| ≥ 0 in the sense of distributions, so D agrees a.e. with a non-decreasing function.
On the other hand 2κ(h−κ) = h²−κ²−(h−κ)² and (17) with ψ = 1/(2κ) give
 D ≤ ∫(β−κ²)w/(2κ) + C∫w² ≤ −(g²/2κ − Cw_*)∫w ≤ 0 for small w_*, because κ²−β ≥ g².
Finally |D(t)| ≤ C∫(1+h²)w ≤ C∫w(·,t) → 0 as t ↓ t' in G, by the L¹ continuity at t'. So D ≥ 0, hence D = 0 and ∫w = 0 for a.e. t in [t',t''], and by the L¹ continuity for all t ∈ G there. ∎

## 5. The energy bound for the limit
**Lemma 4.** Let ξ_1 ∈ (ξ_L,1/4]. For all t_0 ∈ G∩(−θ,0): E(ξ_L,ξ_1;t_0) ≤ 56ξ_1.
Proof. Let ξ_e ∈ (ξ_L,ξ_1), z = ξ_1−ξ_e, and τ > 0 small. Put y_0 = ξ_1 and apply Lemma 3 with ε = τ² repeatedly: times t_0 > t_1 > … in G with τ_i = t_i−t_{i+1} ∈ [τ/2,τ] and points y_0 ≤ y_1 ≤ …,
 Φ(y_{i+1},t_{i+1}) ≥ Φ(y_i,t_i) + (y_{i+1}−y_i)³/(8τ_i²) + ∫_{t_{i+1}}^{t_i}δ(y_i,t)dt − τ².
Stop at the first n (n ≥ 1 for small τ) with (i) y_n ≥ 1/2, or (ii) t_0−t_n ≥ 1, or (iii) T < 2 and t_n+T ≤ 2τ. (If T ≥ 2 then T' = 2 and t_0−1−τ > −2.) So nτ² ≤ 4τ.
In case (iii), Φ(ξ_1,t_0) ≤ Φ(y_n,t_n)+4τ and Φ(ξ_L,t_0) ≥ Φ(ξ_L,t_n), so by (16) E(ξ_L,ξ_1;t_0) ≤ Cτ^{1/4}+4τ; if this happens for a sequence τ → 0 we are done.
In cases (i), (ii) let 𝒯 = t_0−t_n and v_i = (y_{i+1}−y_i)/τ_i. Since Φ(y_n,t_n) − Φ(y_0,t_0) ≤ Φ(ξ_L,t_n)+1−Φ(ξ_L,t_0) ≤ 1, summation gives Στ_iv_i³ ≤ 8(1+4τ) ≤ 16. So y_{i+1}−y_i ≤ (16τ²)^{1/3} ≤ 3τ^{2/3}, Στ_iv_i² ≤ 16^{2/3}𝒯^{1/3}, Στ_iv_i ≤ 16^{1/3}𝒯^{2/3}. In case (i) the last sum is ≥ 1/4, so 𝒯 ≥ 1/32; in case (ii) 𝒯 ≥ 1.
Let Y(t) be the piecewise linear path with Y(t_i) = y_i and ζ(t) = Y(t) − z(t−t_n)/𝒯. Then ζ is non-increasing, ζ ≥ ξ_1−z = ξ_e, ζ(t_n) = y_n, ζ(t_0) = ξ_e, with speeds v_i+z/𝒯. By Lemma 2 and the inequalities above,
 Φ(ξ_1,t_0) − Φ(ξ_e,t_0) ≤ (1/8)Στ_i[(v_i+z/𝒯)³−v_i³] + 4τ + Σ∫_{t_{i+1}}^{t_i}(δ(ζ(t),t)−δ(y_i,t))dt.
On [t_{i+1},t_i], ζ(t) ≤ y_i + 3τ^{2/3} − z(t−t_n)/𝒯, and δ is non-decreasing in ξ, so the last integrand is ≤ 0 except for a set of t of measure ≤ 3τ^{2/3}𝒯/z, where it is ≤ C_L. The first sum is at most
 (1/8)[3·16^{2/3}z𝒯^{−2/3} + 3·16^{1/3}z²𝒯^{−4/3} + z³𝒯^{−2}] ≤ 24z + 96z² + 128z³ ≤ (24+24+8)z = 56z, for z ≤ 1/4 and 𝒯 ≥ 1/32.
Let τ → 0, then ξ_e → ξ_L: E(ξ_L,ξ_1;t_0) ≤ 56ξ_1. ∎

## 6. End
For k ∈ 𝔅 we have x_k ≥ X_0−1, so E_{[k,L)} ≤ E_{[⌈M(X_0−1)⌉,L)}, and by Lemma 1 (for U² in L¹, the integrals ∫_x^{x_L}U²dy are continuous in x uniformly in L¹(dt), so the convergence holds at the fixed point x = X_0−1) the limit of the right side of (13) is at most θ^{−1}∫_{−θ}^0E(ξ_L,ξ_1;t)dt with ξ_1 = e^{−2(X_0−1)/3} = e^{2/3}R^{−2/3} ≤ 1.95·100^{−2/3} < 1/4. By Lemma 4 it is ≤ 56·1.95R^{−2/3} < 110R^{−2/3} < 150R^{−2/3} = 𝜘/2. This contradicts (13). ∎
