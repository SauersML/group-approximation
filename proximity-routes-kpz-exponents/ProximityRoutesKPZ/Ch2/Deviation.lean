/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Rate
public import ProximityRoutesKPZ.MuGtOne
public import ProximityRoutesKPZ.LinearBound
public import ProximityRoutesKPZ.Ch2.ExpNorm

/-!
# Chapter 2: rotations, and the size of the deviation

The law of `T(x, y)` depends on `|x - y|` only. `tau s` is the cost `T_s = T(0, s) / mu`, and
`qdev s` is `|T_s - s|₁`. It is finite, at most linear in `s`, and `E T_s ≥ s`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology ComplexConjugate

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

/-! ### Rotations -/

lemma norm_rot {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) : ‖u * z‖ = ‖z‖ := by rw [norm_mul, hu, one_mul]

lemma dist_rot {u : ℂ} (hu : ‖u‖ = 1) (x y : ℂ) : dist (u * x) (u * y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_rot hu]

lemma rot_ne_zero {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

lemma rot_injective {u : ℂ} (hu : ‖u‖ = 1) : Function.Injective fun z => u * z :=
  fun _ _ e => mul_left_cancel₀ (rot_ne_zero hu) e

lemma adj_rotate (hE : IsNetworkRule E) {u : ℂ} (hu : ‖u‖ = 1) {x y : ℂ} (h : E V x y) :
    E ((fun z => u * z) '' V) (u * x) (u * y) := by
  have inj := rot_injective hu
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨fun e => h.1 (inj e), ?_⟩
    have e : region S (u * x) (u * y) = (fun z => u * z) '' region S x y := by
      rw [region, region, image_image]
      exact image_congr fun z _ => by ring
    rw [e, disjoint_image_iff inj]
    exact h.2
  · obtain ⟨h1, o, ρ, h2, h3, h4⟩ := h
    refine ⟨fun e => h1 (inj e), u * o, ρ, ?_, ?_, ?_⟩
    · rw [dist_rot hu, h2]
    · rw [dist_rot hu, h3]
    · have e : ball (u * o) ρ = (fun z => u * z) '' ball o ρ := by
        ext w
        have hw : u * (u⁻¹ * w) = w := mul_inv_cancel_left₀ (rot_ne_zero hu) w
        constructor
        · intro h
          refine ⟨u⁻¹ * w, ?_, hw⟩
          rw [mem_ball] at h ⊢
          rwa [← dist_rot hu, hw]
        · rintro ⟨z, hz, rfl⟩
          rw [mem_ball] at hz ⊢
          rwa [dist_rot hu]
      rw [e, disjoint_image_iff inj]
      exact h4

lemma pathLength_map_rot {u : ℂ} (hu : ‖u‖ = 1) :
    ∀ l : List ℂ, pathLength (l.map fun z => u * z) = pathLength l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := pathLength_map_rot hu (b :: l)
    simp only [List.map_cons, pathLength, dist_rot hu] at this ⊢
    rw [this]

lemma T_rotate (hE : IsNetworkRule E) {u : ℂ} (hu : ‖u‖ = 1) (y z : ℂ) :
    Rate.T E ((fun w => u * w) '' V) (u * y) (u * z) = Rate.T E V y z := by
  have sub : ∀ (u : ℂ), ‖u‖ = 1 → ∀ (V : Set ℂ) (y z : ℂ),
      pathLength '' {l | Connects E V (nearest V y) (nearest V z) l}
        ⊆ pathLength '' {l | Connects E ((fun w => u * w) '' V)
          (nearest ((fun w => u * w) '' V) (u * y)) (nearest ((fun w => u * w) '' V) (u * z)) l} := by
    rintro u hu V y z _ ⟨l, hl, rfl⟩
    have near : ∀ y x, x ∈ nearest V y → u * x ∈ nearest ((fun w => u * w) '' V) (u * y) := by
      intro y x hx
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [dist_rot hu, dist_rot hu]
      exact hx.2 w hw
    obtain ⟨s, hs, hsh⟩ := hl.head
    obtain ⟨t, ht, htl⟩ := hl.last
    refine ⟨l.map fun w => u * w, ⟨fun w hw => ?_, ?_, ⟨u * s, near y s hs, ?_⟩,
      ⟨u * t, near z t ht, ?_⟩⟩, pathLength_map_rot hu l⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      exact ⟨v, hl.mem v hv, rfl⟩
    · rw [List.isChain_map]
      exact hl.chain.imp fun _ _ h => adj_rotate hE hu h
    · rw [List.head?_map, hsh]
      rfl
    · rw [List.getLast?_map, htl]
      rfl
  unfold Rate.T routeDist
  congr 1
  refine Subset.antisymm ?_ (sub u hu V y z)
  have hu' : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have h := sub u⁻¹ hu' ((fun w => u * w) '' V) (u * y) (u * z)
  have e : (fun w => u⁻¹ * w) '' ((fun w => u * w) '' V) = V := by
    rw [image_image]
    simp [inv_mul_cancel_left₀ (rot_ne_zero hu)]
  simp only [e, inv_mul_cancel_left₀ (rot_ne_zero hu)] at h
  exact h

/-- A rotated Poisson process is a Poisson process. -/
lemma isPoisson_rotate (h : IsPoissonProcess P ω) {u : ℂ} (hu : ‖u‖ = 1) :
    IsPoissonProcess P fun a => (fun z => u * z) '' ω a := by
  have inj := rot_injective hu
  have hcard : ∀ (a : Ω) (A : Set ℂ),
      (((fun z => u * z) '' ω a) ∩ A).ncard = (ω a ∩ (fun z => u * z) ⁻¹' A).ncard := by
    intro a A
    rw [← image_inter_preimage, ncard_image_of_injective _ inj]
  have hm : ∀ A : Set ℂ, MeasurableSet A → MeasurableSet ((fun z => u * z) ⁻¹' A) :=
    fun A hA => (measurable_const_mul u) hA
  have hb : ∀ A : Set ℂ, Bornology.IsBounded A →
      Bornology.IsBounded ((fun z => u * z) ⁻¹' A) := by
    intro A hA
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 hA
    refine (isBounded_iff_subset_closedBall 0).2 ⟨R, fun z hz => ?_⟩
    have := hR hz
    rw [mem_closedBall_zero_iff] at this ⊢
    rwa [norm_rot hu] at this
  let c : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have hvol : ∀ A : Set ℂ, MeasurableSet A → volume ((fun z => u * z) ⁻¹' A) = volume A := by
    intro A hA
    have hmp := (rotation c).measurePreserving
    have e : ((rotation c : ℂ ≃ₗᵢ[ℝ] ℂ) : ℂ → ℂ) = fun z => u * z :=
      funext fun z => rotation_apply c z
    rw [e] at hmp
    exact hmp.measure_preimage hA.nullMeasurableSet
  refine ⟨fun a R => ?_, fun A hA hAb => ?_, fun n A hA hAb hd k => ?_⟩
  · have e : ((fun z => u * z) '' ω a) ∩ closedBall 0 R
        = (fun z => u * z) '' (ω a ∩ (fun z => u * z) ⁻¹' closedBall 0 R) :=
      (image_inter_preimage _ _ _).symm
    rw [e]
    refine Set.Finite.image _ ?_
    obtain ⟨S, hS⟩ := (isBounded_iff_subset_closedBall 0).1 (hb _ (isBounded_closedBall
      (x := (0 : ℂ)) (r := R)))
    exact (h.locallyFinite a S).subset (inter_subset_inter_right _ hS)
  · simp only [hcard]
    exact h.measurable_count _ (hm A hA) (hb A hAb)
  · have := h.law n (fun j => (fun z => u * z) ⁻¹' A j) (fun j => hm _ (hA j))
      (fun j => hb _ (hAb j)) (fun i j hij => (hd hij).preimage _) k
    simpa only [hcard, fun j => hvol (A j) (hA j)] using this

/-! ### The law of `T(x, y)` -/

variable [IsProbabilityMeasure P]

/-- **The law of `T(x, y)` depends on `|x - y|` only.** -/
lemma map_T_eq (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (x y : ℂ) :
    P.map (fun a => Rate.T E (ω a) x y) = P.map fun a => Rate.T E (ω a) 0 (dist x y : ℂ) := by
  have key : ∀ (ω' : Ω → Set ℂ), IsPoissonProcess P ω' → ∀ y z : ℂ,
      P.map (fun a => Rate.T E (ω' a) y z) = P.map fun a => Rate.T E (ω a) y z := by
    intro ω' h' y z
    have hF : Measurable fun V : Law.Config => Rate.T E V.1 y z :=
      Meas.measurable_routeDist Law.randomPoints hE y z
    have := congrArg (Measure.map fun V : Law.Config => Rate.T E V.1 y z) (Law.map_conf_eq h' h)
    rw [Measure.map_map hF (Law.measurable_conf h'), Measure.map_map hF (Law.measurable_conf h)]
      at this
    exact this
  -- translate `x` to the origin
  have h1 : P.map (fun a => Rate.T E (ω a) x y) = P.map fun a => Rate.T E (ω a) 0 (y - x) := by
    rw [← key _ (Law.translate h x) 0 (y - x)]
    congr 1
    funext a
    have := Rate.T_translate (V := ω a) hE x x y
    rw [sub_self] at this
    exact this.symm
  rw [h1]
  -- rotate `y - x` to the positive axis
  by_cases h0 : y - x = 0
  · have : x = y := (sub_eq_zero.1 h0).symm
    simp [this]
  have hn : (‖y - x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h0).ne'
  set u : ℂ := (y - x) / (‖y - x‖ : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self (norm_pos_iff.2 h0).ne']
  have hmul : u * (dist x y : ℂ) = y - x := by
    rw [dist_comm, dist_eq_norm, hu, div_mul_cancel₀ _ hn]
  rw [← key _ (isPoisson_rotate h hu1) 0 (y - x)]
  congr 1
  funext a
  have := T_rotate (V := ω a) hE hu1 0 (dist x y : ℂ)
  rwa [mul_zero, hmul] at this

/-! ### The deviation -/

/-- The cost `T_s`: the route length from `0` to `s`, divided by `mu`. -/
noncomputable def tau (E : Set ℂ → ℂ → ℂ → Prop) (μ : ℝ) (ω : Ω → Set ℂ) (s : ℝ) (a : Ω) : ℝ :=
  Rate.T E (ω a) 0 (s : ℂ) / μ

/-- `q(s) = |T_s - s|₁`. -/
noncomputable def qdev (E : Set ℂ → ℂ → ℂ → Prop) (μ : ℝ) (P : Measure Ω) (ω : Ω → Set ℂ)
    (s : ℝ) : ℝ :=
  expNorm P fun a => tau E μ ω s a - s

lemma measurable_tau (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (μ s : ℝ) :
    Measurable (tau E μ ω s) :=
  (Rate.measurable_T h hE 0 (s : ℂ)).div_const μ

/-- **`q(s)` is finite**, and at most linear in `s`. -/
theorem exists_expBound_dev : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ E, IsNetworkRule E →
      ∀ μ : ℝ, 1 ≤ μ → ∀ s : ℝ, 1 ≤ s → ExpBound P (fun a => tau E μ ω s a - s) (C * s) := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_bound
  obtain ⟨C, hC, h⟩ := exists_expBound_of_tail.{u} hK hB.le hc
  have hl : (0 : ℝ) < log 2 := log_pos one_lt_two
  refine ⟨2 * C + (log 2)⁻¹, by positivity, fun Ω _ P _ ω hω E hE μ hμ s hs => ?_⟩
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have h1 : ExpBound P (fun a => Rate.T E (ω a) 0 (s : ℂ)) (C * (s + 1)) := by
    refine h Ω P _ s (Rate.measurable_T hω hE 0 (s : ℂ)) (fun a => Rate.T_nonneg _ _) hs0
      fun t ht => ?_
    refine (measure_mono fun a ha => ?_).trans (hb Ω P ω hω E hE 0 (s : ℂ) t ht)
    have e : dist (0 : ℂ) (s : ℂ) = s := by
      rw [dist_zero_left, Complex.norm_real, norm_of_nonneg hs0]
    change K * (dist (0 : ℂ) (s : ℂ) + t) < Rate.T E (ω a) 0 (s : ℂ)
    rw [e]
    exact ha
  have h2 : ExpBound P (tau E μ ω s) (C * (s + 1)) := by
    refine h1.mono' (measurable_tau hω hE μ s).aestronglyMeasurable le_rfl (ae_of_all _ fun a => ?_)
    have h0 : 0 ≤ Rate.T E (ω a) 0 (s : ℂ) := Rate.T_nonneg _ _
    rw [tau, abs_of_nonneg (div_nonneg h0 hμ0.le), abs_of_nonneg h0]
    exact div_le_self h0 hμ
  have h3 : ExpBound P (fun _ : Ω => -s) (s / log 2) := by
    have e : ∀ _a : Ω, exp (|(-s)| / (s / log 2)) = 2 := fun _ => by
      rw [abs_neg, abs_of_nonneg hs0, div_div_cancel₀ (by positivity : s ≠ 0), exp_log two_pos]
    refine ⟨by positivity, aestronglyMeasurable_const, ?_, ?_⟩
    · exact (integrable_const (2 : ℝ)).congr (ae_of_all _ fun a => (e a).symm)
    · rw [integral_congr_ae (ae_of_all _ e)]
      simp
  have h4 := h2.add h3
  simp only [← sub_eq_add_neg] at h4
  refine h4.mono ?_
  have h5 : C * (s + 1) ≤ 2 * C * s := by nlinarith
  have h6 : (2 * C + (log 2)⁻¹) * s = 2 * C * s + s / log 2 := by ring
  linarith

/-- The mean of `T_s` is at least `s`, and the mean deviation is at most `q(s)`. -/
theorem exists_mu_dev (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun s => (∫ a, tau E μ ω s a ∂P) / s) atTop (𝓝 1) ∧
        ∀ s : ℝ, 1 ≤ s → s ≤ ∫ a, tau E μ ω s a ∂P ∧
          (∫ a, |tau E μ ω s a - s| ∂P) ≤ qdev E μ P ω s := by
  obtain ⟨μ, hμ, h⟩ := Fast.exists_mu.{u} E hE
  have hμ0 : 0 < μ := one_pos.trans hμ
  refine ⟨μ, hμ, fun Ω _ P _ ω hω => ?_⟩
  obtain ⟨hlim, hle⟩ := h Ω P ω hω
  have hint : ∀ s : ℝ, ∫ a, tau E μ ω s a ∂P = Rate.f P ω E s / μ := fun s => integral_div _ _
  constructor
  · have h1 := hlim.div_const μ
    rw [div_self hμ0.ne'] at h1
    refine h1.congr fun s => ?_
    rw [hint, div_right_comm]
  · intro s hs
    constructor
    · rw [hint, le_div_iff₀ hμ0, mul_comm]
      exact hle s (one_pos.trans_le hs)
    · obtain ⟨C, _, hb⟩ := exists_expBound_dev.{u}
      exact (hb Ω P ω hω E hE μ hμ.le s hs).integral_abs_le_expNorm

end Ch2
end ProximityRoutesKPZ
