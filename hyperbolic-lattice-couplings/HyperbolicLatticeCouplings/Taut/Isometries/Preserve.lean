/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Isometries.Paths

/-!
# From isometric actions on `L ^ r` to actions on `L ^ q` that come from a measure-preserving action

Let a countable group `Γ` act on `L ^ r` of a sigma-finite space by affine isometries
`f ↦ π γ f + a γ`, `1 ≤ r`, `r ≠ 2`, and let `r < q`. Then there are a space with a sigma-finite
invariant measure, the linear action of `Γ` on `L ^ q` of this space by translation, and a cocycle
`b` for it with

  `‖b γ‖ ^ q = C ‖a γ‖ ^ r`   (`exists_cocycle_preserving`),

where the number `C` is not 0 and not infinite. This is theorem 4.3 of A. Marrakchi and
M. de la Salle, *Isometric actions on `L ^ p`-spaces: dependence on the value of `p`*
(arXiv:2001.02490), for countable groups, real functions and `1 ≤ r`, `r ≠ 2`. The cocycle is
theirs: `b γ` is the difference of `max 0 (1 - |z|)` at two places of an orbit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### Translation -/

section Translation

variable {Γ : Type*} [Group Γ] {Y : Type*} [MeasurableSpace Y] [MulAction Γ Y]
  [MeasurableConstSMul Γ Y]

/-- A measure-preserving action gives a linear action on `L ^ p` by isometries. -/
theorem exists_translation (ν : Measure Y) [SMulInvariantMeasure Γ Y ν] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ∃ L : Γ →* (Lp ℝ p ν ≃ₗᵢ[ℝ] Lp ℝ p ν),
      ∀ γ f, ∀ᵐ y ∂ν, L γ f y = f (γ⁻¹ • y) := by
  obtain ⟨T, hT⟩ : ∃ T : Γ → (Lp ℝ p ν →ₗᵢ[ℝ] Lp ℝ p ν),
      ∀ γ f, ∀ᵐ y ∂ν, T γ f y = f (γ⁻¹ • y) :=
    ⟨fun γ => Lp.compMeasurePreservingₗᵢ ℝ (fun y => γ⁻¹ • y) (measurePreserving_smul γ⁻¹ ν),
      fun γ f => Lp.coeFn_compMeasurePreserving f (measurePreserving_smul γ⁻¹ ν)⟩
  have hmul : ∀ γ δ f, T (γ * δ) f = T γ (T δ f) := fun γ δ f => by
    refine Lp.ext ?_
    filter_upwards [hT (γ * δ) f, hT γ (T δ f),
      (measurePreserving_smul γ⁻¹ ν).quasiMeasurePreserving.ae (hT δ f)] with y h1 h2 h3
    rw [h1, h2, h3, mul_inv_rev, mul_smul]
  have hone : ∀ f, T 1 f = f := fun f => by
    refine Lp.ext ?_
    filter_upwards [hT 1 f] with y h1
    rw [h1, inv_one, one_smul]
  have hsur : ∀ γ, Function.Surjective (T γ) := fun γ f =>
    ⟨T γ⁻¹ f, by rw [← hmul, mul_inv_cancel, hone]⟩
  exact ⟨{  toFun := fun γ => LinearIsometryEquiv.ofSurjective (T γ) (hsur γ)
            map_one' := LinearIsometryEquiv.ext fun f => hone f
            map_mul' := fun γ δ => LinearIsometryEquiv.ext fun f => hmul γ δ f }, hT⟩

end Translation

/-! ### The cocycle -/

variable {Γ : Type*} [Group Γ]

/-- The difference of the tent at two places of an orbit. -/
noncomputable def bump (g : Γ) (F : Path Γ) : ℝ := tent (F g) - tent (F 1)

theorem measurable_bump (g : Γ) : Measurable (bump g) :=
  (continuous_tent.measurable.comp (measurable_eval g)).sub
    (continuous_tent.measurable.comp (measurable_eval 1))

theorem bump_mul (g h : Γ) (F : Path Γ) : bump (g * h) F = bump h (g⁻¹ • F) + bump g F := by
  rw [bump, bump, bump, path_smul_apply, path_smul_apply, inv_inv, mul_one]
  ring

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {r q : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

theorem lintegral_bump (hr : 0 < r) (hq : 0 < q) {a : Γ → Lp ℝ (ENNReal.ofReal r) m}
    (h1 : a 1 = 0) (g : Γ) :
    ∫⁻ F, ‖bump g F‖ₑ ^ q ∂paths a = tentConst r q * ‖a g‖ₑ ^ r := by
  have hm : Measurable fun F : Path Γ => ‖bump g F‖ₑ ^ q := (measurable_bump g).enorm.pow_const q
  have h2 : ∀ᵐ x ∂m, theta r (fun F : Path Γ => ‖bump g F‖ₑ ^ q) (fun k => a k x) =
      ‖a g x‖ₑ ^ r * tentConst r q := by
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal r) m] with x hx
    have h3 : a 1 x = 0 :=
      (congrArg (fun f : Lp ℝ (ENNReal.ofReal r) m => f x) h1).trans hx
    rw [← lintegral_tent_mul hr hq]
    change ∫⁻ t, (∫⁻ z, ‖tent (z + t * a g x) - tent (z + t * a 1 x)‖ₑ ^ q) ∂scale r =
      ∫⁻ t, (∫⁻ z, ‖tent (z + t * a g x) - tent z‖ₑ ^ q) ∂scale r
    simp only [h3, mul_zero, add_zero]
  have h4 : Measurable fun x => ‖a g x‖ₑ ^ r := (measurable_coe (a g)).enorm.pow_const r
  rw [lintegral_paths a hm, lintegral_congr_ae h2, lintegral_mul_const _ h4,
    ← enorm_rpow_eq_lintegral hr, mul_comm]

theorem memLp_bump (hr : 0 < r) (hq : r < q) {a : Γ → Lp ℝ (ENNReal.ofReal r) m} (h1 : a 1 = 0)
    (g : Γ) : MemLp (bump g) (ENNReal.ofReal q) (paths a) := by
  have hq0 : 0 < q := hr.trans hq
  refine ⟨(measurable_bump g).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ofReal_ne_zero' hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le, lintegral_bump hr hq0 h1]
  exact ENNReal.mul_lt_top (tentConst_ne_top hr hq).lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le eNorm_ne_top)

theorem cocycle_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {π : Γ →* (E ≃ₗᵢ[ℝ] E)}
    {a : Γ → E} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) : a 1 = 0 := by
  have h := ha 1 1
  have h2 : π 1 (a 1) = a 1 := congrArg (fun e : E ≃ₗᵢ[ℝ] E => e (a 1)) (map_one π)
  rw [mul_one, h2] at h
  exact add_left_cancel (a := a 1) (h.symm.trans (add_zero _).symm)

/-! ### The part of the measure that is sigma-finite -/

variable (Γ) in
/-- The families along which the tent is not constant. -/
def moved : Set (Path Γ) := {F | ∃ g, bump g F ≠ 0}

theorem smul_mem_moved {F : Path Γ} (h : F ∈ moved Γ) (g : Γ) : g • F ∈ moved Γ := by
  obtain ⟨k, hk⟩ := h
  by_contra hn
  have h0 : ∀ l, bump l (g • F) = 0 := fun l => by_contra fun h1 => hn ⟨l, h1⟩
  have h2 := bump_mul g k (g • F)
  rw [inv_smul_smul, h0, h0, add_zero] at h2
  exact hk h2.symm

theorem preimage_moved (g : Γ) : (fun F : Path Γ => g • F) ⁻¹' moved Γ = moved Γ := by
  ext F
  refine ⟨fun h => ?_, fun h => smul_mem_moved h g⟩
  have h1 := smul_mem_moved (show g • F ∈ moved Γ from h) g⁻¹
  rwa [inv_smul_smul] at h1

theorem lintegral_bump_moved (hq : 0 < q) {ν : Measure (Path Γ)} (hS : MeasurableSet (moved Γ))
    (g : Γ) : ∫⁻ F, ‖bump g F‖ₑ ^ q ∂ν.restrict (moved Γ) = ∫⁻ F, ‖bump g F‖ₑ ^ q ∂ν := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun F => ?_
  by_cases hF : F ∈ moved Γ
  · rw [Set.indicator_of_mem hF]
  · have h0 : bump g F = 0 := by_contra fun h => hF ⟨g, h⟩
    rw [Set.indicator_of_notMem hF, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hq]

variable [Countable Γ]

theorem measurableSet_moved : MeasurableSet (moved Γ) := by
  have h : moved Γ = ⋃ g : Γ, {F | bump g F ≠ 0} := by
    ext F
    constructor
    · rintro ⟨g, hg⟩
      exact Set.mem_iUnion.2 ⟨g, hg⟩
    · intro hF
      obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hF
      exact ⟨g, hg⟩
  rw [h]
  exact MeasurableSet.iUnion fun g => (measurable_bump g (measurableSet_singleton 0)).compl

theorem smulInvariantMeasure_restrict {ν : Measure (Path Γ)}
    (hν : SMulInvariantMeasure Γ (Path Γ) ν) :
    SMulInvariantMeasure Γ (Path Γ) (ν.restrict (moved Γ)) :=
  ⟨fun g s hs => by
    haveI := hν
    have h : (fun F : Path Γ => g • F) ⁻¹' s ∩ moved Γ =
        (fun F : Path Γ => g • F) ⁻¹' (s ∩ moved Γ) := by
      rw [Set.preimage_inter, preimage_moved]
    rw [Measure.restrict_apply (measurable_const_smul g hs), Measure.restrict_apply hs, h]
    exact measure_preimage_smul ν g _⟩

/-- On the families along which the tent is not constant the measure is sigma-finite, because the
differences are in `L ^ q`. -/
theorem sigmaFinite_restrict {ν : Measure (Path Γ)}
    (h : ∀ g : Γ, ∫⁻ F, ‖bump g F‖ₑ ^ q ∂ν ≠ ∞) :
    SigmaFinite (ν.restrict (moved Γ)) := by
  obtain ⟨T, hT⟩ : ∃ T : Γ × ℕ → Set (Path Γ),
      T = fun p => {F | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ ‖bump p.1 F‖ₑ ^ q} := ⟨_, rfl⟩
  have h1 : ∀ s ∈ insert (moved Γ)ᶜ (Set.range T), ν.restrict (moved Γ) s < ∞ := by
    rintro s (rfl | ⟨p, rfl⟩)
    · rw [Measure.restrict_apply measurableSet_moved.compl, Set.compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · have h0 : ((p.2 : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top p.2, ENNReal.one_ne_top⟩)
      have h4 : (0 : ℝ≥0∞) < (p.2 : ℝ≥0∞) + 1 := lt_of_lt_of_le one_pos le_add_self
      have h2 : ((p.2 : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h4.ne'
      have hm : Measurable fun F : Path Γ => ‖bump p.1 F‖ₑ ^ q :=
        (measurable_bump p.1).enorm.pow_const q
      rw [hT]
      exact ((Measure.restrict_apply_le _ _).trans
        (meas_ge_le_lintegral_div hm.aemeasurable h0 h2)).trans_lt (ENNReal.div_lt_top (h p.1) h0)
  refine Measure.sigmaFinite_of_countable ((Set.countable_range T).insert _) h1
    (Set.eq_univ_of_forall fun F => ?_)
  by_cases hF : F ∈ moved Γ
  · obtain ⟨g, hg⟩ := hF
    have h3 : ‖bump g F‖ₑ ^ q ≠ 0 := (ENNReal.rpow_pos (enorm_pos.2 hg) eNorm_ne_top).ne'
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h3
    refine ⟨T (g, n), Set.mem_insert_of_mem _ ⟨(g, n), rfl⟩, ?_⟩
    rw [hT]
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hn.le
  · exact ⟨(moved Γ)ᶜ, Set.mem_insert _ _, hF⟩

/-! ### The theorem -/

variable [Fact (1 ≤ ENNReal.ofReal q)]

/-- **The cocycle in `L ^ q`.** It is enough that the measure on the families is invariant. -/
theorem exists_cocycle_of_invariant (hr : 0 < r) (hq : r < q)
    {a : Γ → Lp ℝ (ENNReal.ofReal r) m} (h1 : a 1 = 0)
    (hP : SMulInvariantMeasure Γ (Path Γ) (paths a)) :
    ∃ ν : Measure (Path Γ), SigmaFinite ν ∧ SMulInvariantMeasure Γ (Path Γ) ν ∧
      ∃ (L : Γ →* (Lp ℝ (ENNReal.ofReal q) ν ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal q) ν))
        (b : Γ → Lp ℝ (ENNReal.ofReal q) ν),
        (∀ γ f, ∀ᵐ F ∂ν, L γ f F = f (γ⁻¹ • F)) ∧
          (∀ γ δ, b (γ * δ) = L γ (b δ) + b γ) ∧
            ∀ γ, ‖b γ‖ₑ ^ q = tentConst r q * ‖a γ‖ₑ ^ r := by
  have hq0 : 0 < q := hr.trans hq
  have hI : ∀ g, ∫⁻ F, ‖bump g F‖ₑ ^ q ∂paths a ≠ ∞ := fun g => by
    rw [lintegral_bump hr hq0 h1]
    exact ENNReal.mul_ne_top (tentConst_ne_top hr hq)
      (ENNReal.rpow_ne_top_of_nonneg hr.le eNorm_ne_top)
  have hσ := sigmaFinite_restrict hI
  have hinv := smulInvariantMeasure_restrict hP
  have hB : ∀ γ : Γ, MemLp (bump γ) (ENNReal.ofReal q) ((paths a).restrict (moved Γ)) :=
    fun γ => (memLp_bump hr hq h1 γ).restrict _
  have hN : ∀ γ : Γ, ∫⁻ F, ‖bump γ F‖ₑ ^ q ∂(paths a).restrict (moved Γ) =
      tentConst r q * ‖a γ‖ₑ ^ r := fun γ =>
    (lintegral_bump_moved hq0 measurableSet_moved γ).trans (lintegral_bump hr hq0 h1 γ)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (paths a).restrict (moved Γ) := ⟨_, rfl⟩
  rw [← hν] at hσ hinv hB hN
  obtain ⟨L, hL⟩ := exists_translation (Γ := Γ) ν (ENNReal.ofReal q)
  obtain ⟨b, hb⟩ : ∃ b : Γ → Lp ℝ (ENNReal.ofReal q) ν, ∀ γ, ∀ᵐ F ∂ν, b γ F = bump γ F :=
    ⟨fun γ => (hB γ).toLp _, fun γ => (hB γ).coeFn_toLp⟩
  refine ⟨ν, hσ, hinv, L, b, hL, fun γ δ => Lp.ext ?_, fun γ => ?_⟩
  · filter_upwards [hb (γ * δ), hL γ (b δ), hb γ, Lp.coeFn_add (L γ (b δ)) (b γ),
      (measurePreserving_smul γ⁻¹ ν).quasiMeasurePreserving.ae (hb δ)] with F k1 k2 k3 k4 k5
    rw [k1, k4, Pi.add_apply, k2, k5, k3, bump_mul]
  · rw [enorm_rpow_eq_lintegral hq0, ← hN γ]
    refine lintegral_congr_ae ?_
    filter_upwards [hb γ] with F hF
    rw [hF]

/-- **Each isometric action on `L ^ r` gives one on `L ^ q`, `r < q`, that comes from an action that
preserves a sigma-finite measure**, and the norms of the cocycles are the same up to powers and a
constant. -/
theorem exists_cocycle_preserving [SigmaFinite m] (hr : 0 < r) (h2 : r ≠ 2) (hq : r < q)
    (π : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal r) m))
    {a : Γ → Lp ℝ (ENNReal.ofReal r) m} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ ν : Measure (Path Γ), SigmaFinite ν ∧ SMulInvariantMeasure Γ (Path Γ) ν ∧
      ∃ (L : Γ →* (Lp ℝ (ENNReal.ofReal q) ν ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal q) ν))
        (b : Γ → Lp ℝ (ENNReal.ofReal q) ν),
        (∀ γ f, ∀ᵐ F ∂ν, L γ f F = f (γ⁻¹ • F)) ∧
          (∀ γ δ, b (γ * δ) = L γ (b δ) + b γ) ∧
            ∀ γ, ‖b γ‖ₑ ^ q = tentConst r q * ‖a γ‖ₑ ^ r :=
  exists_cocycle_of_invariant hr hq (cocycle_one ha) (smulInvariantMeasure_paths hr h2 π ha)

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
