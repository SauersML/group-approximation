/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Range projections as limits of polynomials

For `0 ≤ A` with `‖A‖ ≤ 1` the operators `1 - (1 - A)ᵏ` tend to the projection onto the closure of
the range of `A`. For a contraction `T` the operators `Vₖ = T† √(∑_{m<k} (1 - T T†)ᵐ)` satisfy
`Vₖ† Vₖ = 1 - (1 - T T†)ᵏ` and `Vₖ Vₖ† = 1 - (1 - T† T)ᵏ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexOrder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem spectrum_subset {A : E →L[ℂ] E} (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1) :
    spectrum ℝ A ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg h0 hx, ?_⟩
  rcases subsingleton_or_nontrivial E with h | h
  · exact absurd (spectrum.of_subsingleton (R := ℝ) A) (fun e => by rw [e] at hx; exact hx)
  · exact (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans h1)

theorem cfc_one_sub_pow {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (k : ℕ) :
    cfc (fun x : ℝ => (1 - x) ^ k) A = (1 - A) ^ k := by
  rw [cfc_pow (fun x : ℝ => 1 - x) k A, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x => x) A,
    cfc_const_one ℝ A, cfc_id' ℝ A]

theorem norm_one_sub_pow_le {A : E →L[ℂ] E} (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1) (k : ℕ) :
    ‖(1 - A) ^ k‖ ≤ 1 := by
  rw [← cfc_one_sub_pow (IsSelfAdjoint.of_nonneg h0)]
  refine norm_cfc_le zero_le_one fun x hx => ?_
  have h := spectrum_subset h0 h1 hx
  rw [norm_pow, Real.norm_of_nonneg (by linarith [h.2])]
  exact pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])

theorem mul_one_sub_pow_le (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 - x) ^ k * x ≤ 1 / (k + 1) := by
  have hb : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have hc : (1 - x) ^ k * (1 + (k : ℝ) * x) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have hp : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  have h2 : x * (k + 1) ≤ 1 + (k : ℝ) * x := by nlinarith
  calc (1 - x) ^ k * x * (k + 1) = (1 - x) ^ k * (x * (k + 1)) := by ring
    _ ≤ (1 - x) ^ k * (1 + (k : ℝ) * x) := mul_le_mul_of_nonneg_left h2 hp
    _ ≤ 1 := hc

theorem norm_one_sub_pow_mul_le {A : E →L[ℂ] E} (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1) (k : ℕ) :
    ‖(1 - A) ^ k * A‖ ≤ 1 / (k + 1) := by
  have hA := IsSelfAdjoint.of_nonneg h0
  have e : cfc (fun x : ℝ => (1 - x) ^ k * x) A = (1 - A) ^ k * A := by
    rw [cfc_mul (fun x : ℝ => (1 - x) ^ k) (fun x => x) A, cfc_one_sub_pow hA, cfc_id' ℝ A]
  rw [← e]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  have h := spectrum_subset h0 h1 hx
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [h.2]) _) h.1)]
  exact mul_one_sub_pow_le k h.1 h.2

/-- **The range projection** of a positive contraction is a limit of polynomials. -/
theorem tendsto_one_sub_pow {A : E →L[ℂ] E} (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (hr : ∀ w, A w ∈ K)
    (hd : K ≤ (LinearMap.range (A : E →ₗ[ℂ] E)).topologicalClosure) (v : E) :
    Tendsto (fun k : ℕ => v - ((1 - A) ^ k) v) atTop (𝓝 (K.starProjection v)) := by
  set u := K.starProjection v with hu
  -- the part orthogonal to the range is fixed
  have hker : A (v - u) = 0 := by
    refine ext_inner_left ℂ fun w => ?_
    rw [inner_zero_right, ← adjoint_inner_left,
      (IsSelfAdjoint.of_nonneg h0).adjoint_eq]
    exact Submodule.inner_right_of_mem_orthogonal (hr w)
      (K.sub_starProjection_mem_orthogonal v)
  have hfix : ∀ k : ℕ, ((1 - A) ^ k) (v - u) = v - u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      have e : (1 - A) (v - u) = v - u := by
        rw [_root_.sub_apply, one_apply_eq_self, hker, sub_zero]
      rw [e, ih]
  have hzero : Tendsto (fun k : ℕ => ((1 - A) ^ k) u) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hm : u ∈ closure (Set.range fun w => A w) := by
      have h := hd (K.starProjection_apply_mem v)
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h
      exact h
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 hm (ε / 2) (half_pos hε)
    have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) * ‖w‖) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖w‖
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h2 : ‖((1 - A) ^ k) (A w)‖ ≤ 1 / (k + 1) * ‖w‖ :=
      (le_of_opNorm_le _ (norm_one_sub_pow_mul_le h0 h1 k) w)
    have h3 : ‖((1 - A) ^ k) (u - A w)‖ ≤ ‖u - A w‖ := by
      simpa using le_of_opNorm_le _ (norm_one_sub_pow_le h0 h1 k) (u - A w)
    have h4 := hN k hk
    rw [Real.dist_eq, sub_zero] at h4
    rw [dist_eq_norm] at hw ⊢
    rw [sub_zero]
    have e : ((1 - A) ^ k) u = ((1 - A) ^ k) (u - A w) + ((1 - A) ^ k) (A w) := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    linarith [le_abs_self (1 / ((k : ℝ) + 1) * ‖w‖)]
  have e : (fun k : ℕ => v - ((1 - A) ^ k) v) = fun k => u - ((1 - A) ^ k) u := by
    funext k
    have h := hfix k
    rw [map_sub] at h
    have h' : ((1 - A) ^ k) v = ((1 - A) ^ k) u + (v - u) := by
      rw [← h]; abel
    rw [h']; abel
  rw [e]
  simpa using tendsto_const_nhds.sub hzero

/-! ### The factorisation -/

/-- `√(∑_{m<k} (1 - x)ᵐ)`. -/
def sq (k : ℕ) (x : ℝ) : ℝ := √(∑ m ∈ range k, (1 - x) ^ m)

theorem continuous_sq (k : ℕ) : Continuous (sq k) := by
  unfold sq
  fun_prop

theorem comp_adjoint_nonneg (T : F →L[ℂ] E) : 0 ≤ T ∘L adjoint T :=
  nonneg_iff_isPositive.2 (isPositive_self_comp_adjoint T)

theorem norm_comp_adjoint_le (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) : ‖T ∘L adjoint T‖ ≤ 1 := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_one₀ h (norm_nonneg _) h

/-- The operator `Vₖ`. -/
def Vk (T : F →L[ℂ] E) (k : ℕ) : E →L[ℂ] F := adjoint T ∘L cfc (sq k) (T ∘L adjoint T)

theorem sq_mul_sq {A : E →L[ℂ] E} (h0 : 0 ≤ A) (h1 : ‖A‖ ≤ 1) (k : ℕ) :
    cfc (sq k) A * cfc (sq k) A = ∑ m ∈ range k, (1 - A) ^ m := by
  have hA := IsSelfAdjoint.of_nonneg h0
  rw [← cfc_mul (sq k) (sq k) A (continuous_sq k).continuousOn (continuous_sq k).continuousOn]
  have e : cfc (fun x => sq k x * sq k x) A = cfc (∑ m ∈ range k, fun x : ℝ => (1 - x) ^ m) A := by
    refine cfc_congr fun x hx => ?_
    have h := spectrum_subset h0 h1 hx
    simp only [sq, Finset.sum_apply]
    exact Real.mul_self_sqrt (sum_nonneg fun m _ => pow_nonneg (by linarith [h.2]) _)
  rw [e, cfc_sum _ A _ fun m _ => by fun_prop]
  exact sum_congr rfl fun m _ => cfc_one_sub_pow hA m

theorem adjoint_Vk (T : F →L[ℂ] E) (k : ℕ) :
    adjoint (Vk T k) = cfc (sq k) (T ∘L adjoint T) ∘L T := by
  have hS : IsSelfAdjoint (cfc (sq k) (T ∘L adjoint T)) := cfc_predicate _ _
  rw [Vk, adjoint_comp, adjoint_adjoint, hS.adjoint_eq]

theorem mul_sum_one_sub_pow (A : E →L[ℂ] E) (k : ℕ) :
    A * ∑ m ∈ range k, (1 - A) ^ m = 1 - (1 - A) ^ k := by
  have h := mul_neg_geom_sum (1 - A) k
  rwa [sub_sub_cancel] at h

theorem adjoint_Vk_comp_Vk (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (k : ℕ) :
    adjoint (Vk T k) ∘L Vk T k = 1 - (1 - T ∘L adjoint T) ^ k := by
  set A := T ∘L adjoint T with hA
  set S := cfc (sq k) A with hS
  have e : adjoint (Vk T k) ∘L Vk T k = S * A * S := by
    rw [adjoint_Vk]
    rfl
  have hc : Commute S A := (Commute.refl A).cfc_real (sq k)
  rw [e, hc.eq, mul_assoc, hS, sq_mul_sq (comp_adjoint_nonneg T) (norm_comp_adjoint_le T h),
    mul_sum_one_sub_pow]

theorem adjoint_comp_pow (T : F →L[ℂ] E) (m : ℕ) :
    adjoint T ∘L (1 - T ∘L adjoint T) ^ m = ((1 - adjoint T ∘L T) ^ m) ∘L adjoint T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : adjoint T ∘L (1 - T ∘L adjoint T) = (1 - adjoint T ∘L T) ∘L adjoint T := by
      ext v
      simp
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ← comp_assoc, ih, comp_assoc, h]
    rfl

theorem Vk_comp_adjoint_Vk (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (k : ℕ) :
    Vk T k ∘L adjoint (Vk T k) = 1 - (1 - adjoint T ∘L T) ^ k := by
  set A := T ∘L adjoint T with hA
  set B := adjoint T ∘L T with hB
  set S := cfc (sq k) A with hS
  have e : Vk T k ∘L adjoint (Vk T k) = adjoint T ∘L (S * S) ∘L T := by
    rw [adjoint_Vk]
    rfl
  rw [e, hS, sq_mul_sq (comp_adjoint_nonneg T) (norm_comp_adjoint_le T h), ← mul_sum_one_sub_pow]
  have h2 : adjoint T ∘L (∑ m ∈ range k, (1 - A) ^ m) ∘L T =
      (∑ m ∈ range k, (1 - B) ^ m) ∘L B := by
    ext v
    simp only [comp_apply, _root_.sum_apply, map_sum]
    refine sum_congr rfl fun m _ => ?_
    exact DFunLike.congr_fun (adjoint_comp_pow T m) (T v)
  rw [h2]
  have hc : Commute (∑ m ∈ range k, (1 - B) ^ m) B :=
    Commute.sum_left _ _ _ fun m _ => ((Commute.one_left B).sub_left (Commute.refl B)).pow_left m
  exact hc.eq

theorem inner_adjoint_comp_self (V : E →L[ℂ] F) (v : E) :
    RCLike.re ⟪v, (adjoint V ∘L V) v⟫_ℂ = ‖V v‖ ^ 2 := by
  rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]

theorem norm_sq_Vk (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (k : ℕ) (v : E) :
    ‖Vk T k v‖ ^ 2 = RCLike.re ⟪v, v - ((1 - T ∘L adjoint T) ^ k) v⟫_ℂ := by
  rw [← inner_adjoint_comp_self, adjoint_Vk_comp_Vk T h]
  rfl

theorem norm_sq_adjoint_Vk (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (k : ℕ) (w : F) :
    ‖adjoint (Vk T k) w‖ ^ 2 = RCLike.re ⟪w, w - ((1 - adjoint T ∘L T) ^ k) w⟫_ℂ := by
  rw [← inner_adjoint_comp_self, adjoint_adjoint, Vk_comp_adjoint_Vk T h]
  rfl

theorem norm_adjoint_Vk_le (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (k : ℕ) (w : F) :
    ‖adjoint (Vk T k) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [norm_sq_adjoint_Vk T h]
  have h0 : 0 ≤ adjoint T ∘L T :=
    nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self T)
  have h1 : ‖adjoint T ∘L T‖ ≤ 1 := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_one₀ h (norm_nonneg _) h
  have hp : 0 ≤ (1 - adjoint T ∘L T) ^ k := by
    rw [← cfc_one_sub_pow (IsSelfAdjoint.of_nonneg h0)]
    refine cfc_nonneg fun x hx => ?_
    exact pow_nonneg (by linarith [(spectrum_subset h0 h1 hx).2]) _
  have h2 := (nonneg_iff_isPositive.1 hp).re_inner_nonneg_right w
  rw [inner_sub_right, map_sub, inner_self_eq_norm_sq]
  linarith

theorem adjoint_Vk_eq_zero (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (k : ℕ) {w : F} (hw : T w = 0) :
    adjoint (Vk T k) w = 0 := by
  have h1 : ∀ m : ℕ, ((1 - adjoint T ∘L T) ^ m) w = w := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have e : (1 - adjoint T ∘L T) w = w := by
        rw [_root_.sub_apply, one_apply_eq_self, comp_apply, hw, map_zero, sub_zero]
      rw [pow_succ, mul_apply_eq_comp, e, ih]
  have h2 := norm_sq_adjoint_Vk T h k w
  rw [h1, sub_self, inner_zero_right, map_zero] at h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- `Vₖ` is natural for unitaries. -/
theorem Vk_conj (T : F →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (W : F ≃ₗᵢ[ℂ] F) (h : ‖T‖ ≤ 1) (k : ℕ)
    (T' : F →L[ℂ] E) (hT : ∀ w, T' (W w) = U (T w)) (v : E) :
    Vk T' k (U v) = W (Vk T k v) := by
  set A := T ∘L adjoint T with hA
  set A' := T' ∘L adjoint T' with hA'
  have hadj : ∀ u, adjoint T' (U u) = W (adjoint T u) := by
    intro u
    refine ext_inner_left ℂ fun w => ?_
    obtain ⟨w, rfl⟩ := W.surjective w
    rw [adjoint_inner_right, hT, U.inner_map_map, W.inner_map_map, adjoint_inner_right]
  have hAA : ∀ u, A' (U u) = U (A u) := by
    intro u
    rw [hA', hA, comp_apply, comp_apply, hadj, hT]
  have e : A' = U.conjStarAlgEquiv A := by
    ext u
    obtain ⟨u, rfl⟩ := U.surjective u
    rw [hAA, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
  have hcfc : cfc (sq k) A' = U.conjStarAlgEquiv (cfc (sq k) A) := by
    have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg (comp_adjoint_nonneg T)
    have hcont : Continuous (U.conjStarAlgEquiv : (E →L[ℂ] E) → (E →L[ℂ] E)) :=
      (StarAlgEquiv.isometry U.conjStarAlgEquiv).continuous
    rw [e]
    exact (StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) U.conjStarAlgEquiv (sq k) A
      (continuous_sq k).continuousOn hcont hsa (hsa.map _)).symm
  change adjoint T' (cfc (sq k) A' (U v)) = W (adjoint T (cfc (sq k) A v))
  rw [hcfc, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply, hadj]

/-! ### Measurability -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A field of operators is measurable if its values on each vector are. -/
def MeasOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (T : Ω → E →L[ℂ] F) : Prop :=
  ∀ v, StronglyMeasurable fun ω => T ω v

theorem MeasOp.apply {T : Ω → E →L[ℂ] F} (hT : MeasOp T) {u : Ω → E} (hu : StronglyMeasurable u) :
    StronglyMeasurable fun ω => T ω (u ω) := by
  have h : ∀ n, StronglyMeasurable fun ω => T ω (hu.approx n ω) := by
    intro n
    have e : (fun ω => T ω (hu.approx n ω)) = fun ω => ∑ c ∈ (hu.approx n).range,
        (hu.approx n ⁻¹' {c}).indicator (fun ω => T ω c) ω := by
      funext ω
      rw [sum_eq_single (hu.approx n ω)]
      · rw [Set.indicator_of_mem]
        rfl
      · intro c _ hc
        apply Set.indicator_of_notMem
        intro h
        have h' : hu.approx n ω = c := h
        exact hc h'.symm
      · exact fun h => absurd (SimpleFunc.mem_range_self _ _) h
    rw [e]
    exact Finset.stronglyMeasurable_fun_sum _ fun c _ =>
      (hT c).indicator ((hu.approx n).measurableSet_fiber c)
  exact stronglyMeasurable_of_tendsto atTop h (tendsto_pi_nhds.2 fun ω =>
    ((T ω).continuous.tendsto _).comp (hu.tendsto_approx ω))

theorem MeasOp.comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {T : Ω → E →L[ℂ] F}
    {S : Ω → G →L[ℂ] E} (hT : MeasOp T) (hS : MeasOp S) : MeasOp fun ω => T ω ∘L S ω :=
  fun v => hT.apply (hS v)

theorem MeasOp.pow {A : Ω → E →L[ℂ] E} (hA : MeasOp A) (m : ℕ) : MeasOp fun ω => A ω ^ m := by
  induction m with
  | zero => exact fun v => stronglyMeasurable_const
  | succ m ih =>
    intro v
    simp only [pow_succ, mul_apply_eq_comp]
    exact ih.apply (hA v)

theorem MeasOp.aeval {A : Ω → E →L[ℂ] E} (hA : MeasOp A) (p : Polynomial ℝ) :
    MeasOp fun ω => Polynomial.aeval (A ω) p := by
  intro v
  have e : (fun ω => Polynomial.aeval (A ω) p v) = fun ω =>
      ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℂ) • ((A ω ^ i) v) := by
    funext ω
    rw [Polynomial.aeval_eq_sum_range, _root_.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, Complex.coe_smul]
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => (hA.pow i v).const_smul _

theorem MeasOp.cfc {A : Ω → E →L[ℂ] E} (hA : MeasOp A) (h0 : ∀ ω, 0 ≤ A ω) (h1 : ∀ ω, ‖A ω‖ ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) : MeasOp fun ω => cfc f (A ω) := by
  have h : ∀ n : ℕ, ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |p.eval x - f x| < 1 / (n + 1) := fun n =>
    exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn _ (by positivity)
  choose p hp using h
  intro v
  refine stronglyMeasurable_of_tendsto atTop (fun n => (hA.aeval (p n)) v)
    (tendsto_pi_nhds.2 fun ω => ?_)
  have hsa : IsSelfAdjoint (A ω) := IsSelfAdjoint.of_nonneg (h0 ω)
  have hn : ∀ n : ℕ, ‖Polynomial.aeval (A ω) (p n) - _root_.cfc f (A ω)‖ ≤ 1 / (n + 1) := by
    intro n
    rw [← cfc_polynomial (p n) (A ω) hsa,
      ← cfc_sub (p n).eval f (A ω) (p n).continuous.continuousOn hf.continuousOn]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    exact (hp n x (spectrum_subset (h0 ω) (h1 ω) hx)).le
  have ht : Tendsto (fun n => Polynomial.aeval (A ω) (p n)) atTop (𝓝 (_root_.cfc f (A ω))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) hn
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ((ContinuousLinearMap.apply ℂ E v).continuous.tendsto _).comp ht

end RankOneMERigidity.Lib.Pull
