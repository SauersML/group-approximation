import GroupApproximation.SmoothCAT.Links

/-!
# Piecewise linear maps on cones

* `exists_radial`: a piecewise affine map `f` is affine on all short segments that start at a given
  point `x`. For small `v` the difference `f (x + v) - f x` is one of finitely many linear functions
  of `v`. So `t⁻¹ • (f (x + t • v) - f x)` is a continuous function of `t` with finitely many
  values.
* `exists_homogeneous`: if a cone is piecewise linearly homeomorphic to a vector space, then there
  is such a homeomorphism that is homogeneous. It is the old one near `0`, magnified.
-/

open scoped Topology

namespace SmoothCAT

/-! ### More piecewise affine maps -/

namespace IsPiecewiseAffineOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem const (c : F) (s : Set E) : IsPiecewiseAffineOn (fun _ : E => c) s :=
  ⟨continuousOn_const, fun _ _ => ⟨Set.univ, Filter.univ_mem, {AffineMap.const ℝ E c}, fun _ _ =>
    ⟨_, Finset.mem_singleton_self _, rfl⟩⟩⟩

theorem smul {f : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) (r : ℝ) :
    IsPiecewiseAffineOn (fun x => r • f x) s :=
  (of_linear (r • ContinuousLinearMap.id ℝ F) Set.univ).comp hf fun _ _ => Set.mem_univ _

/-- It is enough to know the map near each point. -/
theorem of_local {f : E → F} {s : Set E}
    (h : ∀ x ∈ s, ∃ N ∈ 𝓝 x, ∃ f' : E → F, IsPiecewiseAffineOn f' s ∧ Set.EqOn f f' (N ∩ s)) :
    IsPiecewiseAffineOn f s := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨N, hN, f', hf', e⟩ := h x hx
    have e' : f =ᶠ[𝓝[s] x] f' := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with y h1 h2
      exact e ⟨h1, h2⟩
    exact (hf'.1 x hx).congr_of_eventuallyEq e' (e ⟨mem_of_mem_nhds hN, hx⟩)
  · obtain ⟨N, hN, f', hf', e⟩ := h x hx
    obtain ⟨N', hN', A, hA⟩ := hf'.2 x hx
    refine ⟨N ∩ N', Filter.inter_mem hN hN', A, fun y hy => ?_⟩
    obtain ⟨a, ha, k⟩ := hA y ⟨hy.1.2, hy.2⟩
    exact ⟨a, ha, (e ⟨hy.1.1, hy.2⟩).trans k⟩

theorem sum_abs {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    IsPiecewiseAffineOn (fun z : ι → ℝ => ∑ i, |z i|) s := by
  classical
  have h1 : ∀ i, IsPiecewiseAffineOn (fun z : ι → ℝ => |z i|) s := by
    intro i
    obtain ⟨p, hp⟩ : ∃ p : (ι → ℝ) →ᵃ[ℝ] ℝ, ∀ z, p z = z i :=
      ⟨(LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap, fun _ => rfl⟩
    have c : Continuous fun z : ι → ℝ => |z i| := (continuous_apply i).abs
    refine ⟨c.continuousOn, fun _ _ => ⟨Set.univ, Filter.univ_mem, {p, -p}, fun z _ => ?_⟩⟩
    rcases abs_choice (z i) with h | h
    · exact ⟨p, Finset.mem_insert_self _ _, h.trans (hp z).symm⟩
    · exact ⟨-p, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        h.trans (congrArg Neg.neg (hp z).symm)⟩
  have h2 : ∀ S : Finset ι, IsPiecewiseAffineOn (fun z : ι → ℝ => ∑ i ∈ S, |z i|) s := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact (const (0 : ℝ) s).congr fun z _ => Finset.sum_empty
    | insert a S ha ih => exact ((h1 a).add ih).congr fun z _ => Finset.sum_insert ha
  exact h2 Finset.univ

end IsPiecewiseAffineOn

namespace PLCone

/-! ### Estimates -/

theorem exists_large {ε : ℝ} (hε : 0 < ε) (r : ℝ) : ∃ M : ℝ, 0 < M ∧ r < ε * M := by
  obtain ⟨M, hM⟩ := exists_gt (max 0 (r / ε))
  exact ⟨M, (le_max_left _ _).trans_lt hM, (div_lt_iff₀' hε).1 ((le_max_right _ _).trans_lt hM)⟩

theorem exists_small {a b ε δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t * a < ε ∧ t * b < δ := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_lt hε a
  obtain ⟨d, hd, k⟩ := exists_pos_mul_lt hδ b
  refine ⟨min c d, lt_min hc hd, ?_, ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (min_le_left c d) ha).trans_lt h
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (min_le_right c d) hb).trans_lt k

theorem norm_smul_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
    (ht : 0 ≤ t) (x : E) : ‖t • x‖ = t * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg ht]

theorem norm_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} {σ K ε : ℝ}
    (h0 : 0 < σ) (hK : 0 < K) (h : 1 < ε * K) (hv : ‖v‖ ≤ σ) : ‖(K * σ)⁻¹ • v‖ < ε := by
  have h1 : 0 < K * σ := mul_pos hK h0
  have h2 : 1 * σ < ε * K * σ := mul_lt_mul_of_pos_right h h0
  rw [norm_smul_of_nonneg (inv_pos.2 h1).le, inv_mul_lt_iff₀ h1]
  linarith

theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (z : ι → ℝ) : ‖z‖ ≤ ∑ i, |z i| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (z i))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |z i|) (fun i _ => abs_nonneg (z i)) (Finset.mem_univ i)

theorem norm_le_sum {ι : Type*} [Fintype ι] {y : ι → ℝ} (h : ∀ i, 0 ≤ y i) : ‖y‖ ≤ ∑ i, y i := by
  refine (norm_le_sum_abs y).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h i)

/-! ### Short segments -/

section Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A piecewise affine map is affine on short segments that start at `x`.** -/
theorem exists_radial [FiniteDimensional ℝ E] {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) {x : E} (hx : x ∈ s) :
    ∃ ε > 0, ∀ v : E, ‖v‖ < ε → (∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ s) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (x + t • v) = f x + t • (f (x + v) - f x) := by
  obtain ⟨N, hN, A, hA⟩ := hf.2 x hx
  -- near `x` only the affine maps with the right value at `x` occur
  have h1 : ∀ a ∈ A, ∀ᶠ y in 𝓝[s] x, f y = a y → a x = f x := by
    intro a _
    by_cases e : a x = f x
    · exact Filter.Eventually.of_forall fun _ _ => e
    · have ca : ContinuousWithinAt (fun y => f y - a y) s x :=
        (hf.1 x hx).sub a.continuous_of_finiteDimensional.continuousWithinAt
      have n : f x - a x ≠ 0 := sub_ne_zero.2 (Ne.symm e)
      exact (ca.tendsto.eventually_ne n).mono fun y hy h => absurd (sub_eq_zero.2 h) hy
  have h2 : ∀ᶠ y in 𝓝[s] x, ∀ a ∈ A, f y = a y → a x = f x :=
    (Filter.eventually_all_finset A).2 h1
  have h3 : ∀ᶠ y in 𝓝 x, y ∈ s → y ∈ N ∧ ∀ a ∈ A, f y = a y → a x = f x := by
    filter_upwards [eventually_nhdsWithin_iff.1 h2, hN] with y k1 k2 hy
    exact ⟨k2, k1 hy⟩
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨ε, hε, fun v hv hs => ?_⟩
  -- the difference quotient has finitely many values
  obtain ⟨T, hT, hAT⟩ : ∃ T : Set F, T.Finite ∧ ∀ a ∈ A, a.linear v ∈ T :=
    ⟨(fun a : E →ᵃ[ℝ] F => a.linear v) '' (A : Set (E →ᵃ[ℝ] F)), A.finite_toSet.image _,
      fun a ha => ⟨a, ha, rfl⟩⟩
  have h5 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t⁻¹ • (f (x + t • v) - f x) ∈ T := by
    intro t ht
    have k0 : dist (x + t • v) x < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    have k1 := hs t ⟨ht.1.le, ht.2⟩
    obtain ⟨k2, k3⟩ := h4 k0 k1
    obtain ⟨a, ha, e⟩ := hA _ ⟨k2, k1⟩
    have e1 : a (t • v + x) = a.linear (t • v) + a x := a.map_vadd x (t • v)
    have e2 : f (x + t • v) = t • a.linear v + f x := by
      rw [e, add_comm x (t • v), e1, a.linear.map_smul, k3 a ha e]
    rw [e2, add_sub_cancel_right, inv_smul_smul₀ ht.1.ne']
    exact hAT a ha
  have c1 : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc 0 1) :=
    continuousOn_inv₀.mono fun t ht => ht.1.ne'
  have c2 : Continuous fun t : ℝ => x + t • v := by fun_prop
  have c3 : ContinuousOn (fun t : ℝ => f (x + t • v)) (Set.Ioc 0 1) :=
    hf.1.comp c2.continuousOn fun t ht => hs t ⟨ht.1.le, ht.2⟩
  have c4 : ContinuousOn (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (Set.Ioc 0 1) :=
    c1.smul (c3.sub continuousOn_const)
  -- so it is constant
  have h6 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t⁻¹ • (f (x + t • v) - f x) = f (x + v) - f x := by
    intro t ht
    have o : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have k' := isPreconnected_Ioc.constant_of_mapsTo hT.isDiscrete c4 (fun t ht => h5 t ht) ht o
    have k : t⁻¹ • (f (x + t • v) - f x) = (1 : ℝ)⁻¹ • (f (x + (1 : ℝ) • v) - f x) := k'
    rw [inv_one, one_smul, one_smul] at k
    exact k
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, zero_smul, zero_smul, add_zero, add_zero]
  · rw [← h6 t ⟨h0, ht.2⟩, smul_inv_smul₀ h0.ne', add_sub_cancel]

/-! ### Homogeneous maps -/

/-- A piecewise affine map on a cone, minus its value at `0`, is near `0` equal to a homogeneous
piecewise affine map. -/
theorem exists_hom [FiniteDimensional ℝ E] {f : E → F} {C : Set E} (h0 : (0 : E) ∈ C)
    (hC : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (hf : IsPiecewiseAffineOn f C) :
    ∃ f' : E → F, IsPiecewiseAffineOn f' C ∧
      (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → f' (t • x) = t • f' x) ∧
      ∃ ε > 0, ∀ x ∈ C, ‖x‖ < ε → f' x = f x - f 0 := by
  obtain ⟨ε, hε, hr⟩ := exists_radial hf h0
  have h1 : ∀ v ∈ C, ‖v‖ < ε → ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t • v) - f 0 = t • (f v - f 0) := by
    intro v hv hn t ht
    have k := hr v hn (fun t ht => by
      rw [zero_add]
      exact hC v hv t ht.1) t ht
    rw [zero_add, zero_add] at k
    rw [k, add_sub_cancel_left]
  -- the magnified map does not depend on the factor
  have h2 : ∀ x ∈ C, ∀ N N' : ℝ, 0 < N → N ≤ N' → ‖x‖ < ε * N →
      N' • (f (N'⁻¹ • x) - f 0) = N • (f (N⁻¹ • x) - f 0) := by
    intro x hx N N' hN hNN hn
    have hN' : 0 < N' := hN.trans_le hNN
    have n : ‖N⁻¹ • x‖ < ε := by
      rw [norm_smul_of_nonneg (inv_pos.2 hN).le, inv_mul_lt_iff₀ hN, mul_comm]
      exact hn
    have k := h1 (N⁻¹ • x) (hC x hx _ (inv_pos.2 hN).le) n (N'⁻¹ * N)
      ⟨mul_nonneg (inv_pos.2 hN').le hN.le, (inv_mul_le_one₀ hN').2 hNN⟩
    have e : (N'⁻¹ * N) • N⁻¹ • x = N'⁻¹ • x := by
      rw [mul_smul, smul_inv_smul₀ hN.ne']
    rw [e] at k
    rw [k, mul_smul, smul_inv_smul₀ hN'.ne']
  choose M hM0 hM using fun r : ℝ => exists_large hε r
  obtain ⟨f', hf'⟩ : ∃ f' : E → F, ∀ x, f' x = M ‖x‖ • (f ((M ‖x‖)⁻¹ • x) - f 0) :=
    ⟨_, fun _ => rfl⟩
  have h3 : ∀ x ∈ C, ∀ N : ℝ, 0 < N → ‖x‖ < ε * N → f' x = N • (f (N⁻¹ • x) - f 0) := by
    intro x hx N hN hn
    rw [hf']
    rcases le_total N (M ‖x‖) with h | h
    · exact h2 x hx N (M ‖x‖) hN h hn
    · exact (h2 x hx (M ‖x‖) N (hM0 _) h (hM _)).symm
  refine ⟨f', IsPiecewiseAffineOn.of_local fun x _ => ?_, fun x hx t ht => ?_, ε, hε,
    fun x hx hn => ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = M (‖x‖ + 1) := ⟨_, rfl⟩
    have N0 : 0 < N := by
      rw [hN]
      exact hM0 _
    have N1 : ‖x‖ + 1 < ε * N := by
      rw [hN]
      exact hM _
    have k1 : IsPiecewiseAffineOn (fun y => f (N⁻¹ • y)) C :=
      hf.comp (IsPiecewiseAffineOn.of_linear (N⁻¹ • ContinuousLinearMap.id ℝ E) C) fun y hy =>
        hC y hy _ (inv_pos.2 N0).le
    have k2 : IsPiecewiseAffineOn (fun y => N • (f (N⁻¹ • y) + -f 0)) C :=
      (k1.add (IsPiecewiseAffineOn.const (-f 0) C)).smul N
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, _, k2, fun y hy => ?_⟩
    have n1 : ‖y - x‖ < 1 := by
      rw [← dist_eq_norm]
      exact hy.1
    have n2 := norm_sub_norm_le y x
    have k3 := h3 y hy.2 N N0 (by linarith)
    rw [sub_eq_add_neg] at k3
    exact k3
  · rcases eq_or_lt_of_le ht with e | t0
    · rw [← e, zero_smul, zero_smul, hf', smul_zero, sub_self, smul_zero]
    · have n : ‖t • x‖ < ε * (t * M ‖x‖) := by
        rw [norm_smul_of_nonneg ht]
        calc t * ‖x‖ < t * (ε * M ‖x‖) := mul_lt_mul_of_pos_left (hM _) t0
          _ = ε * (t * M ‖x‖) := by ring
      have e : (t * M ‖x‖)⁻¹ • t • x = (M ‖x‖)⁻¹ • x := by
        rw [mul_inv_rev, mul_smul, inv_smul_smul₀ t0.ne']
      rw [h3 (t • x) (hC x hx t ht) (t * M ‖x‖) (mul_pos t0 (hM0 _)) n, e, hf' x, mul_smul]
  · have k := h3 x hx 1 one_pos (by rwa [mul_one])
    rw [inv_one, one_smul, one_smul] at k
    exact k

/-- **A piecewise linear homeomorphism from a cone to a vector space can be chosen homogeneous.** -/
theorem exists_homogeneous [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F} {g : F → E}
    {C : Set E} (h0 : (0 : E) ∈ C) (hC : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (h : IsPLHomeo f g C Set.univ) :
    ∃ (f' : E → F) (g' : F → E), IsPLHomeo f' g' C Set.univ ∧
      (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → f' (t • x) = t • f' x) ∧
      ∀ y, ∀ t : ℝ, 0 ≤ t → g' (t • y) = t • g' y := by
  obtain ⟨f', f1, f2, ε, hε, f3⟩ := exists_hom h0 hC h.affine
  have hG : IsPiecewiseAffineOn (fun p => g (p + f 0)) Set.univ :=
    h.affine_inv.comp ((IsPiecewiseAffineOn.of_linear (ContinuousLinearMap.id ℝ F) Set.univ).add
      (IsPiecewiseAffineOn.const (f 0) Set.univ)) fun _ _ => Set.mem_univ _
  obtain ⟨g', g1, g2, δ, hδ, g3⟩ := exists_hom (Set.mem_univ 0) (fun _ _ _ _ => Set.mem_univ _) hG
  have g4 : ∀ y, ‖y‖ < δ → g' y = g (y + f 0) := by
    intro y hy
    have k : g' y = g (y + f 0) - g (0 + f 0) := g3 y (Set.mem_univ y) hy
    rw [zero_add, h.left_inv 0 h0, sub_zero] at k
    exact k
  have mem : ∀ y, g' y ∈ C := by
    intro y
    obtain ⟨t, t0, t1, -⟩ := exists_small (norm_nonneg y) (norm_nonneg y) hδ hδ
    have k := g4 (t • y) (by rwa [norm_smul_of_nonneg t0.le])
    rw [g2 y (Set.mem_univ y) t t0.le] at k
    have k1 : t • g' y ∈ C := by
      rw [k]
      exact h.mapsTo_inv (Set.mem_univ _)
    have k2 := hC _ k1 t⁻¹ (inv_pos.2 t0).le
    rwa [inv_smul_smul₀ t0.ne'] at k2
  refine ⟨f', g', ⟨fun _ _ => Set.mem_univ _, fun y _ => mem y, fun x hx => ?_, fun y _ => ?_, f1,
    g1⟩, f2, fun y => g2 y (Set.mem_univ y)⟩
  · obtain ⟨t, t0, t1, t2⟩ := exists_small (norm_nonneg x) (norm_nonneg (f' x)) hε hδ
    have k1 := f3 (t • x) (hC x hx t t0.le) (by rwa [norm_smul_of_nonneg t0.le])
    rw [f2 x hx t t0.le] at k1
    have k2 := g4 (t • f' x) (by rwa [norm_smul_of_nonneg t0.le])
    rw [g2 _ (Set.mem_univ _) t t0.le, k1, sub_add_cancel, h.left_inv _ (hC x hx t t0.le)] at k2
    exact smul_right_injective E t0.ne' k2
  · obtain ⟨t, t0, t1, t2⟩ := exists_small (norm_nonneg y) (norm_nonneg (g' y)) hδ hε
    have k1 := g4 (t • y) (by rwa [norm_smul_of_nonneg t0.le])
    rw [g2 y (Set.mem_univ y) t t0.le] at k1
    have k2 := f3 (t • g' y) (hC _ (mem y) t t0.le) (by rwa [norm_smul_of_nonneg t0.le])
    rw [f2 _ (mem y) t t0.le, k1, h.right_inv _ (Set.mem_univ _), add_sub_cancel_right] at k2
    exact smul_right_injective F t0.ne' k2

end Radial

/-! ### The cone over a complex -/

theorem zero_mem_cone {U : Type*} (L : Cx U) : (0 : U → ℝ) ∈ L.cone :=
  ⟨fun _ => le_rfl, Or.inl rfl⟩

theorem smul_mem_cone {U : Type*} {L : Cx U} {x : U → ℝ} (hx : x ∈ L.cone) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ L.cone := by
  refine ⟨fun v => mul_nonneg ht (hx.1 v), ?_⟩
  rcases hx.2 with e | ⟨s, hs, h⟩
  · left
    rw [e, smul_zero]
  · refine Or.inr ⟨s, hs, fun v hv => h v fun e => hv ?_⟩
    show t * x v = 0
    rw [e, mul_zero]

end PLCone

end SmoothCAT
