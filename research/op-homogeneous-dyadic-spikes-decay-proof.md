---
rg: 2
id: op-homogeneous-dyadic-spikes-decay-proof
kind: route
title: Rescaled solutions converge to a weak solution of a scalar conservation law on the whole space-time plane whose mass can only increase, this one entropy inequality forces the limit to vanish, and monotonicity of the energy tails brings the conclusion back to single shells
target: op-homogeneous-dyadic-spikes-decay
requires: []
---
Notation: S_k(t) = Σ_{i≥k} u_i(t)², the energy tail. "Solution" is meant as in the claim (u_k ≥ 0, finite energy).

## 0. Basic facts

**Energy.** For k ≤ K, (Σ_{i=k}^K u_i²)' = 2u_{k−1}²u_k − 2u_K²u_{K+1}. Integrate over [s,t] and let K → ∞: the last term is bounded and tends to 0 pointwise, so by dominated convergence S_k(t) − S_k(s) = ∫_s^t 2u_{k−1}²u_k, that is

  S_k' = 2u_{k−1}²u_k ≥ 0.  (2)

Letting k → −∞ in the same way, Σ_k u_k² is constant.

**Continuation.** A solution on [0,T] extends to [0,∞). The map F(u)_k = u_{k−1}² − u_ku_{k+1} is locally Lipschitz on ℓ²(Z) and Σ_k u_kF(u)_k = 0, so u' = F(u) with initial value u(T) ∈ ℓ² has a solution for all later times. It stays non-negative, since u_k' + u_{k+1}u_k = u_{k−1}² ≥ 0 gives u_k(t) ≥ u_k(T)exp(−∫_T^t u_{k+1}). By (1) the two pieces fit together to C¹ functions.

**Monotonicity.** If the energy is at most 1, then 0 ≤ S_k(t) ≤ 1, S_k(t) is nonincreasing in k and, by (2), nondecreasing in t.

## 1. The main theorem and how the claim follows

**Theorem.** Let u^n be solutions on [−T_n,∞) with energy ≤ 1, let N_n → ∞ be integers with T_n/N_n^{3/2} → ∞, and let ℓ_n ≥ 1 be integers with ℓ_n/N_n → 0. Then Σ_{0≤k<ℓ_n} u^n_k(0)² → 0.

*(W) follows.* Suppose (W) fails for some w. Taking δ = 1/n and T_0 = n, we get T_n ≥ n, a solution on [0,T_n] with energy ≤ 1, and a block of ℓ_n ≤ max(1, T_n^{2/3}/n) shells with energy > w at time T_n. Continue the solution to [0,∞), and shift time and shells so that T_n becomes time 0 and the block becomes {0,…,ℓ_n−1}. Let r_n = ℓ_nT_n^{−2/3}; then r_n ≤ max(T_n^{−2/3}, 1/n) → 0. Put N_n = ⌈(ℓ_nT_n^{2/3})^{1/2}⌉. Then N_n ≥ T_n^{1/3} → ∞ and ℓ_n/N_n ≤ r_n^{1/2} → 0. Since ℓ_nT_n^{2/3} ≥ 1, also N_n ≤ 2(ℓ_nT_n^{2/3})^{1/2}, so N_nT_n^{−2/3} ≤ 2r_n^{1/2} → 0, that is T_n/N_n^{3/2} → ∞. The Theorem contradicts "energy of the block > w".

*(L) follows* from (W) with blocks of one shell and T(w) = T_0.

*(A) follows:* if u is a solution on (−∞,0] with energy ≤ 1, then for every t ≤ 0 and w > 0, (L) on [t−T(w), t] gives u_k(t)² ≤ w. So u = 0.

The rest proves the Theorem. It is enough to show that every subsequence has a further subsequence along which the conclusion holds, so we may pass to subsequences. We drop the index n and write N = N_n, ℓ = ℓ_n.

## 2. Rescaling and the interaction identity

Put V_k(t) = N^{1/2}u_k(N^{3/2}t); **from now on S_k(t) stands for the old S_k(N^{3/2}t).** Let d_k = V_{k−1} − V_k and J_k = V_k²/2 + V_kV_{k+1}. Then

  S_k − S_{k+1} = V_k²/N ≤ 1, (1/N)Σ_kV_k² ≤ 1, (1/N)Σ_kJ_k ≤ 3/2,  (3)
  S_k' = 2V_{k−1}²V_k,  (4)
  V_k' = N(V_{k−1}² − V_kV_{k+1}) = N(J_{k−1} − J_k) + (N/2)d_k².  (5)

(For (5): J_{k−1} − J_k + d_k²/2 = V_{k−1}²/2 + V_{k−1}V_k − V_k²/2 − V_kV_{k+1} + V_{k−1}²/2 − V_{k−1}V_k + V_k²/2.) The rescaled time domain is [−T_n/N^{3/2},∞), so it contains any given bounded interval once n is large.

**Interaction identity.** Let φ_k(t) be C¹ in t, zero for all but finitely many k, and let c ∈ R. Then

  d/dt (1/N)Σφ_kV_k(S_{k+1}−c)
   = (1/N)Σφ_k'V_k(S_{k+1}−c)
   + (1/N)Σφ_k[ V_k⁴/2 − (V_{k+1}⁴−V_k⁴)/2 + d_{k+1}²(V_{k+1}²/2 − V_k²) ]
   + ½Σφ_kd_k²(S_{k+1}−c)
   + ΣJ_k(φ_{k+1}−φ_k)(S_{k+2}−c).  (6)

Proof. By (5) and summation by parts, the terms with V_k' give ½Σφ_kd_k²(S_{k+1}−c) and
 ΣJ_k[φ_{k+1}(S_{k+2}−c) − φ_k(S_{k+1}−c)] = ΣJ_k(φ_{k+1}−φ_k)(S_{k+2}−c) − (1/N)Σφ_kJ_kV_{k+1}².
By (4) the terms with S_{k+1}' give (1/N)Σφ_k·2V_k³V_{k+1}. With x = V_k, y = V_{k+1} it remains to use

  2x³y − (x²/2+xy)y² = x⁴/2 − (y⁴−x⁴)/2 + (y−x)²(y²/2−x²),

which is checked by expanding: the right side is x⁴ − y⁴/2 + [y⁴/2 − x²y² − xy³ + 2x³y + x²y²/2 − x⁴]. ∎

## 3. Bounds

**Lemma 1.** For every integer R ≥ 1 there is C_R such that for all large n

  ∫_{−R}^{R} [ Σ_{|k|≤RN} d_k² + (1/N)Σ_{|k|≤RN} V_k⁴ ] dt ≤ C_R.

Proof. Let φ_k = φ(k/N) with φ = 1 on [−R,R], φ = 0 outside [−2R,2R], φ linear in between; so |φ_{k+1}−φ_k| ≤ 1/N.

*First part.* m = (1/N)Σφ_kV_k satisfies 0 ≤ m ≤ ((4RN+1)/N)^{1/2} ≤ (5R)^{1/2} by Cauchy-Schwarz and (3). By (5) and (3), m' = ΣJ_k(φ_{k+1}−φ_k) + ½Σφ_kd_k² ≥ ½Σφ_kd_k² − 3/2. Integrating, ∫_{−R}^RΣ_{|k|≤RN}d_k² ≤ 2(5R)^{1/2} + 6R ≤ 11R.

*Second part.* Use (6) with c = 0. The quantity differentiated lies in [0,(5R)^{1/2}]. On the right: the φ_k' term is 0; ½Σφ_kd_k²S_{k+1} ≥ 0; the J-term is ≥ −3/2 by (3); the telescoping term is −(1/2N)ΣV_k⁴(φ_{k−1}−φ_k) ≥ −(1/2N)(1/N)ΣV_k⁴ ≥ −1/2, because V_k² ≤ N; and (1/N)φ_kd_{k+1}²(V_{k+1}²/2−V_k²) ≥ −φ_kd_{k+1}², again because V_k² ≤ N. So

  (1/2N)∫_{−R}^RΣφ_kV_k⁴ ≤ (5R)^{1/2} + 4R + ∫_{−R}^RΣφ_kd_{k+1}² ,

and the last integral is ≤ 33R by the first part with 3R in place of R. ∎

## 4. The limit

Let U^N(x,t) = V_{⌊Nx⌋}(t), S^N(x,t) = S_{⌊Nx⌋}(t), and let μ^N be the measure with density (N/2)d_{⌊Nx⌋}(t)². By Lemma 1, on each compact set and for n large, U^N is bounded in L⁴ and μ^N has bounded mass. Pass to a subsequence such that

- U^N ⇀ U weakly in L⁴_loc, (U^N)² ⇀ q weakly in L²_loc, (U^N)³ ⇀ f weakly in L^{4/3}_loc, all on R²;
- μ^N → μ weakly-* as Radon measures, μ ≥ 0;
- S^N → S almost everywhere, where S: R² → [0,1] is nonincreasing in x and nondecreasing in t.

*Proof of the last item.* Write p ≺ p' if x ≥ x' and t ≤ t' for p = (x,t), p' = (x',t'); then S^N(p) ≤ S^N(p'). By a diagonal choice S^N(r) → S°(r) for all rational points r. Let S(p) be the supremum of S°(r) over rational r = (x_r,t_r) with x_r > x, t_r < t. S is monotone as stated, and S^N(p) → S(p) at every continuity point p of S (compare with rational points on both sides). Let e = (−1,1). If s ↦ S(p+se) is continuous at s = 0 then S is continuous at p, because p−se ≺ p' ≺ p+se whenever |p'−p|_∞ ≤ s. On each line of direction e this fails for at most countably many points. The set of discontinuities of S is an F_σ set, so by Fubini it is a null set. ∎

**Neighbouring shells may be exchanged.** By Lemma 1, ∬_Q d_{⌊Nx⌋}² dx dt ≤ C_Q/N for compact Q. Hence V_kV_{k+1} − V_k² and V_{k−1}²V_k − V_k³ (with k = ⌊Nx⌋) tend to 0 in L¹_loc: their absolute values are V_k|d_{k+1}| and V_k(V_{k−1}+V_k)|d_k|, and Cauchy-Schwarz applies with the L⁴ bound. Since V_kV_{k+1} is bounded in L²_loc and V_{k−1}²V_k in L^{4/3}_loc, they have the weak limits q and f, and J_{⌊Nx⌋} ⇀ (3/2)q weakly in L²_loc.

**Limit equations.** In the sense of distributions on R²

  S_x = −q, S_t = 2f, U_t + (3/2)q_x = μ ≥ 0.  (7)

The second is (4). For the first, ∬S^Nψ_x dx dt = ∫Σ_kS_k[ψ((k+1)/N,t) − ψ(k/N,t)]dt = ∫Σ_kψ(k/N,t)V_{k−1}²/N dt → ∬ψq for ψ ∈ C_c^∞. For the third, multiply (5) by ψ(k/N,t)/N, sum and integrate:
 −∫(1/N)Σ∂_tψ(k/N,t)V_k dt = ∫(1/N)ΣJ_k·N[ψ((k+1)/N,t) − ψ(k/N,t)]dt + ∫½Σψ(k/N,t)d_k² dt,
and let N → ∞.

## 5. The limit has no oscillation

**Lemma 2.** q = U² and f = U³ almost everywhere.

Proof. Let e = (−1,1) and Q_r(p) = {p' : |p'−p|_∞ ≤ r}. Almost every p_0 = (x_0,t_0) has the following properties.

- (a1) There is K < ∞ with S(p_0+se) − S(p_0−se) ≤ Ks for all small s > 0. Indeed on each line of direction e, S is a monotone function of one variable, hence differentiable at almost every point (Lebesgue). The exceptional set is measurable, since by monotonicity in s it is enough to test rational s; so Fubini applies.
- (a2) S^N(p_0±se) → S(p_0±se) for almost every s > 0 (Fubini again).
- (b) p_0 is a Lebesgue point of U, q, f, with values U_0, q_0, f_0.
- (c) μ(Q_{2ρ}(p_0)) ≤ Mρ² for some M < ∞ and all small ρ > 0 (differentiation of Radon measures).

Fix such a p_0; we show q_0 = U_0² and f_0 = U_0³.

*Small oscillation.* Let ρ > 0 be small. By (a2) choose s ∈ (2ρ,3ρ) with S^N(p_0±se) → S(p_0±se). For p' ∈ Q_{2ρ}(p_0) we have p_0−se ≺ p' ≺ p_0+se. So for n ≥ n(ρ) both S^N and S map Q_{2ρ}(p_0) into the interval [S(p_0−se)−ρ, S(p_0+se)+ρ], whose length is at most K'ρ with K' = 3K+2. In particular V_k(t)²/N = S_k(t) − S_{k+1}(t) ≤ K'ρ if (k/N,t) and ((k+1)/N,t) are in Q_{2ρ}(p_0).

*Use of (6).* Let 0 ≤ φ ∈ C_c^∞((−1,1)²) with ∬φ = 1, φ_ρ(x,t) = φ((x−x_0)/ρ,(t−t_0)/ρ), and let c_ρ be the mean of S over Q_ρ(p_0). Take φ_k(t) = φ_ρ(k/N,t) and c = c_ρ in (6) and integrate over all t; the left side gives 0. If φ_k(t) ≠ 0 and 3/N ≤ ρ, all points and cells that occur below lie in Q_{2ρ}(p_0). As n → ∞ with ρ fixed:

- the φ_k' term tends to ∬∂_tφ_ρ U(S−c_ρ), because U^N ⇀ U weakly in L⁴ and S^N(x+1/N,t) → S strongly in L^{4/3}_loc (S^N → S boundedly a.e., and S_{k+1}−S_k = −V_k²/N → 0 in L²_loc);
- the J-term tends in the same way to (3/2)∬∂_xφ_ρ q(S−c_ρ);
- the telescoping term is (1/2N)∫ΣV_k⁴(φ_k−φ_{k−1})dt = O(1/(ρN)) → 0;
- |S_{k+1}−c_ρ| ≤ K'ρ and |V_{k+1}²/2−V_k²|/N ≤ K'ρ, so the two terms with d² are together at most 3‖φ‖_∞K'ρ μ^N(Q_{2ρ}(p_0)), and limsup_n μ^N(Q_{2ρ}(p_0)) ≤ μ(Q_{2ρ}(p_0)) as Q_{2ρ}(p_0) is compact;
- (1/N)∫Σφ_kV_k⁴dt differs from ∬φ_ρ(U^N)⁴ by O(1/(ρN)).

Therefore

  limsup_n ½∬φ_ρ(U^N)⁴ ≤ −∬[∂_tφ_ρ U + (3/2)∂_xφ_ρ q](S−c_ρ) + 3‖φ‖_∞K'ρ μ(Q_{2ρ}(p_0)).  (8)

*Blow-up.* Write (x,t) = p_0 + ρ(y,τ), U_ρ(y,τ) = U(x,t), q_ρ(y,τ) = q(x,t), S_ρ(y,τ) = (S(x,t)−c_ρ)/ρ, and divide (8) by ρ². The first term on the right becomes −∬[φ_τU_ρ + (3/2)φ_yq_ρ]S_ρ dy dτ, and the second is O(ρ) by (c). As ρ → 0, U_ρ → U_0 and q_ρ → q_0 in L¹((−1,1)²) by (b). By (7), S ∈ W^{1,1}_loc and ∇S_ρ = (−q_ρ, 2f_ρ) → (−q_0, 2f_0) in L¹; S_ρ has mean 0, so S_ρ → L := −q_0y + 2f_0τ in L¹ by the Poincaré inequality. Also |S_ρ| ≤ K'. So the limit of the first term is −∬[φ_τU_0 + (3/2)φ_yq_0]L = 2U_0f_0 − (3/2)q_0². With ⟨g⟩ := ∬φ g dy dτ and w^{N,ρ}(y,τ) := U^N(p_0+ρ(y,τ)) this says

  limsup_{ρ→0} limsup_n ½⟨(w^{N,ρ})⁴⟩ ≤ 2U_0f_0 − (3/2)q_0².

*Conclusion.* For fixed ρ, ⟨(w^{N,ρ})^j⟩ tends as n → ∞ to ⟨U_ρ⟩, ⟨q_ρ⟩, ⟨f_ρ⟩ for j = 1, 2, 3, and these tend to U_0, q_0, f_0 as ρ → 0. So there is a diagonal sequence w_i with ⟨w_i⟩ → U_0, ⟨w_i²⟩ → q_0, ⟨w_i³⟩ → f_0 and limsup⟨w_i⁴⟩ ≤ 4U_0f_0 − 3q_0². Expand (a−a')⁴ = a⁴ + a'⁴ − 4a³a' − 4aa'³ + 6a²a'² with a = w_i(y,τ), a' = w_i(y',τ'), and average with φ(y,τ)φ(y',τ'):

  ⟨⟨(a−a')⁴⟩⟩ = 2⟨w_i⁴⟩ − 8⟨w_i⟩⟨w_i³⟩ + 6⟨w_i²⟩²,

whose limsup is at most 2(4U_0f_0−3q_0²) − 8U_0f_0 + 6q_0² = 0. By Jensen ⟨(w_i−⟨w_i⟩)⁴⟩ → 0. So w_i → U_0 in L⁴(φ dy dτ), and therefore q_0 = lim⟨w_i²⟩ = U_0², f_0 = lim⟨w_i³⟩ = U_0³. ∎

So 0 ≤ U ∈ L⁴_loc(R²), 0 ≤ S ≤ 1, and on all of R²

  S_x = −U², S_t = 2U³, U_t + (3/2)(U²)_x ≥ 0.  (9)

## 6. Rigidity: (9) forces U = 0

**Good times.** Since S has the weak derivative S_x = −U² ∈ L²_loc, for almost every t the function S(·,t) agrees almost everywhere with a locally absolutely continuous function whose derivative is −U(·,t)². As S(·,t) is monotone, it agrees with it everywhere.

For rational b > 0 put F_b(z,t) = S(z+3bt,t) + b²(z+3bt) − 2b³t. By (9),

  ∂_tF_b = 2U³ − 3bU² + b³ = (U−b)²(2U+b) ≥ 0, with U taken at (z+3bt,t).  (10)

Let 𝒟 be a countable set of non-negative functions in C_c^∞(R) that contains bumps supported in arbitrarily small neighbourhoods of each point. For ψ ∈ 𝒟 the function g_{b,ψ}(t) = ∫F_b(z,t)ψ(z)dz has the non-negative distributional derivative ∫∂_tF_bψdz ∈ L¹_loc(R), so it agrees for almost every t with a continuous nondecreasing function g̃_{b,ψ}. Let G be the set of all t for which S(·,t) is locally absolutely continuous with derivative −U(·,t)² ∈ L¹_loc and g_{b,ψ}(t) = g̃_{b,ψ}(t) for all rational b > 0 and ψ ∈ 𝒟. G has full measure, and testing the continuous functions F_b(·,t) with 𝒟 shows for t, t_0 ∈ G:

- (G1) if t < t_0 then F_b(z,t) ≤ F_b(z,t_0) for all z;
- (G2) if t → t_0 in G then ∫F_b(z,t)ψ(z)dz → ∫F_b(z,t_0)ψ(z)dz for all ψ ∈ 𝒟.

**Claim.** S(·,t_0) is convex for every t_0 ∈ G.

Suppose not. Then there are x_1 < x_2 < x_3 such that S(x_2,t_0) lies strictly above the chord through (x_1,S(x_1,t_0)) and (x_3,S(x_3,t_0)). The slope of the chord is ≤ 0. It is not 0, since then S(·,t_0) would be constant on [x_1,x_3] by monotonicity. Raising the chord a little and changing its slope a little, we find a rational b > 0 and a ∈ R such that

  S(x,t_0) − (a − b²x) is < 0 at x_1 and at x_3 and > 0 at x_2.  (11)

*Moving frame.* For t ≤ t_0 let x = z + 3b(t−t_0), V(z,t) = U(x,t), and

  F(z,t) = S(x,t) − [a − b²x + 2b³(t−t_0)] = F_b(z−3bt_0,t) − a + 2b³t_0.

By (9) and (10), in the sense of distributions,

  F_z = b² − V² ∈ L²_loc, F_t = 2V³ − 3bV² + b³ ∈ L^{4/3}_loc, V_t + ((3/2)V² − 3bV)_z ≥ 0.  (12)

By (11) and continuity there is r > 0 with F(·,t_0) < 0 on A := [x_1,x_1+r] ∪ [x_3−r,x_3], where x_1+r < x_2 < x_3−r. By (G1), F(·,t) < 0 on A for all t < t_0 in G. Choose θ ∈ C_c^∞((x_1,x_3)), 0 ≤ θ ≤ 1, θ = 1 on [x_1+r,x_3−r], and put Φ = θF_+ on R × (−∞,t_0), F_+ = max(F,0). Since θ' vanishes outside A, θ'F_+ = 0 almost everywhere, so

  Φ_z = θ1_{F>0}(b²−V²) ∈ L²_loc, Φ_t = θ1_{F>0}F_t ∈ L^{4/3}_loc.

Also θ = 1 wherever Φ > 0 (for t ∈ G, t < t_0).

*Key inequality.* Let 0 ≤ χ ∈ C_c^∞((−∞,t_0)). The function χΦ is non-negative, bounded, compactly supported, with t-derivative in L^{4/3} and z-derivative in L². Its mollifications are admissible in the last inequality of (12), and their derivatives converge in L^{4/3} and L². Since V ∈ L⁴_loc and (3/2)V² − 3bV ∈ L²_loc, we may pass to the limit:

  ∬Vχ_tΦ + ∬χθ1_{F>0}[ VF_t + ((3/2)V²−3bV)F_z ] ≤ 0.

Add −b∬(χΦ)_t = 0 and (3/2)b²∬χΦ_z = 0. The brackets combine to

  VF_t + ((3/2)V²−3bV)F_z − bF_t + (3/2)b²F_z
   = [2V⁴ − 3bV³ + b³V] + [−(3/2)V⁴ + 3bV³ + (3/2)b²V² − 3b³V] + [−2bV³ + 3b²V² − b⁴] + [(3/2)b⁴ − (3/2)b²V²]
   = ½V⁴ − 2bV³ + 3b²V² − 2b³V + ½b⁴ = ½(V−b)⁴.

With D(t) := ∫(V−b)Φ dz ∈ L¹_loc((−∞,t_0)) this says ∬(V−b)Φχ_t + ½∬χθ1_{F>0}(V−b)⁴ ≤ 0 for all such χ, that is

  D' ≥ ½∫θ1_{F>0}(V−b)⁴ dz ≥ 0 as distributions on (−∞,t_0).  (13)

*D ≤ 0.* Let t ∈ G, t < t_0. Then Φ(·,t) is absolutely continuous with compact support, and ΦΦ_z = Φ(b²−V²) = −Φ(V−b)(2b+(V−b)), because θ = 1 where Φ > 0. Integrating, 0 = 2bD(t) + ∫Φ(V−b)²dz, that is

  D(t) = −(1/(2b))∫(V−b)²Φ dz ≤ 0.  (14)

*D = 0 at early times.* Let t ∈ G and t_0 − t ≥ b^{−3}. For z ∈ (x_1,x_3) the bracket in the definition of F equals a − b²z + b³(t_0−t), and a − b²z ≥ a − b²x_3 > S(x_3,t_0) ≥ 0 by (11). So F(z,t) < 1 − b³(t_0−t) ≤ 0, Φ(·,t) = 0 and D(t) = 0.

*End of the proof of the claim.* By (13) D agrees almost everywhere with a nondecreasing function, which is 0 at early times; so D ≥ 0 almost everywhere on (−∞,t_0). By (14) D = 0 almost everywhere, and then (14) shows that for almost every t < t_0, V(·,t) = b almost everywhere on {Φ(·,t) > 0}. So Φ_z(·,t) = 0 almost everywhere, and Φ(·,t) = 0 since it has compact support. Hence F(·,t) ≤ 0 on [x_1,x_3], that is F_b(·,t) ≤ a − 2b³t_0 on [x_1−3bt_0, x_3−3bt_0], for almost every t < t_0. Let t → t_0 in G through such times and use (G2) with ψ ∈ 𝒟 supported in this interval: F_b(·,t_0) ≤ a − 2b³t_0 there, that is F(·,t_0) ≤ 0 on [x_1,x_3]. This contradicts F(x_2,t_0) > 0. ∎

A bounded convex function on R is constant. So for almost every t_0 the function S(·,t_0) is constant and U(·,t_0) = 0 almost everywhere. Thus U = 0, and by (9) S is almost everywhere equal to a constant c on R².

## 7. Back to single shells

By Sections 4 and 6, S^N → c almost everywhere on R². Choose x', t' > 0 such that S^N → c at both points (−x',t') and (x',−t'); almost every (x',t') will do. S_k(t) is nonincreasing in k and nondecreasing in t. The shell ⌊−Nx'⌋ is ≤ 0 and, since ℓ/N → 0, the shell ⌊Nx'⌋ is ≥ ℓ for large n. So

  S_0(0) ≤ S^N(−x',t') → c and S_ℓ(0) ≥ S^N(x',−t') → c.

Time 0 is not moved by the rescaling, so Σ_{0≤k<ℓ}u_k(0)² = S_0(0) − S_ℓ(0) has limsup ≤ 0, and it is ≥ 0. This proves the Theorem. ∎

**Remark.** For bounded solutions of a scalar conservation law with strictly convex flux it is known that one strictly convex entropy inequality already singles out the entropy solution (E. Yu. Panov, Math. Notes 55 (1994); C. De Lellis, F. Otto, M. Westdickenberg, Quart. Appl. Math. 62 (2004)). In the variable q = U², (9) is such a law, q_t + 2(q^{3/2})_x = 0, with the entropy −q^{1/2}. Section 6 is a direct argument for the case needed here, where U is only in L⁴_loc; it does not use those results.
