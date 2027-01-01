/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Convex
public import QuaternionicCayleyMERigidity.Taut.Integrable.Sections
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Rounding an almost invariant convex combination to a map

Let `G` act on a probability space `X` with a spectral gap, and let `k x` be an equivariant family
of kernels such that `1 - k x` is a pseudometric and `k x` is almost positive semidefinite. Let `c`
be a convex combination of points of `G` that is almost invariant in the weighted `L ^ r` seminorm.
Then outside of a small set `c` is concentrated near one point `γ x`, and `γ` is an almost
equivariant map from `X` to `G` (`exists_rounding`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

/-! ## Selection -/

/-- A measurable choice of an index. -/
theorem exists_measurable_choice {ι X : Type*} [Countable ι] [MeasurableSpace X] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hcov : ∀ x, ∃ i, x ∈ A i) :
    ∃ γ : X → ι, (∀ i, MeasurableSet {x | γ x = i}) ∧ ∀ x, x ∈ A (γ x) := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  have hex : ∀ x, ∃ n, ∃ i, f i = n ∧ x ∈ A i := fun x => by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨f i, i, rfl, hi⟩
  choose γ hγ1 hγ2 using fun x => Nat.find_spec (hex x)
  refine ⟨γ, fun i => ?_, hγ2⟩
  have h1 : {x | γ x = i} = A i ∩ ⋂ j : ι, ⋂ _ : f j < f i, (A j)ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro hx
      refine ⟨hx ▸ hγ2 x, fun j hj hxj => ?_⟩
      rw [← hx, hγ1 x] at hj
      exact Nat.find_min (hex x) hj ⟨j, rfl, hxj⟩
    · rintro ⟨hx, hmin⟩
      refine hf (le_antisymm ?_ ?_)
      · rw [hγ1 x]
        exact Nat.find_min' (hex x) ⟨i, rfl, hx⟩
      · by_contra hlt
        exact hmin (γ x) (not_le.1 hlt) (hγ2 x)
  rw [h1]
  exact (hA i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hA j).compl)

/-- A small factor for a given bound. -/
theorem exists_small_factor {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ ∀ η', 0 ≤ η' → η' ≤ η → A * η' ≤ b := by
  refine ⟨min 1 (b / (A + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    fun η' h0 h1 => ?_⟩
  have h2 : η' ≤ b / (A + 1) := h1.trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith)] at h2
  nlinarith

/-! ## The mean distance is small -/

/-- The gap inequality, with the constant `K`. -/
def HasGap {G X : Type*} [SMul G X] [MeasurableSpace X] (μ : Measure X) (S : Finset G)
    (K : ℝ) : Prop :=
  ∀ (f : X → ℝ) (C : ℝ), Measurable f → (∀ x, |f x| ≤ C) →
    ∫ x, f x ^ 2 ∂μ ≤ K * ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ + (∫ x, f x ∂μ) ^ 2

/-- A family of kernels that `G` permutes, with values in `[0, 1]`, such that `1 - k x` is a
pseudometric. -/
structure IsCloseFamily {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    (k : X → G → G → ℝ) : Prop where
  measurable : ∀ g h, Measurable fun x => k x g h
  isClose : ∀ x, IsClose (k x)
  equivariant : ∀ x s g h, k (s • x) (s * g) (s * h) = k x g h

section

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] {k : X → G → G → ℝ}

theorem IsCloseFamily.isBdd (hk : IsCloseFamily k) (g h : G) : IsBdd fun x => k x g h :=
  ⟨hk.measurable g h, 1, fun x => (hk.isClose x).abs_le_one g h⟩

/-- `c` is supported in `F`, together with its translates by `S` and the point `1`. -/
structure SupportsIn (S : Finset G) (c : G →₀ ℝ) (F : Finset G) : Prop where
  support : c.support ⊆ F
  translate : ∀ s ∈ S, (translate s c).support ⊆ F
  one : (1 : G) ∈ F

variable [MeasurableConstSMul G X]

theorem exists_height_bound (S : Finset G) {K r C₁ τ : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hC₁ : 0 ≤ C₁) (hτ : 0 < τ) : ∃ η, 0 < η ∧ η ≤ 1 ∧
    ∀ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ], HasGap μ S K →
    ∀ k : X → G → G → ℝ, IsCloseFamily k → ∀ ε, 0 < ε → ε ≤ η →
    ∀ c, IsConvexComb c → ∀ F, SupportsIn S c F → ∀ e : X → ℝ, IsBdd e → (∀ x, 0 ≤ e x) →
      (∀ x, NearPSD F (k x) (e x)) → lrNorm μ r ε e ≤ η →
      (∀ s ∈ S, lrNorm μ r ε (fun x => form (k x) (translate s c - c) (translate s c - c)) ≤ η) →
      lrNorm μ r ε (fun x => form (k x) (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)) ≤ C₁ →
      μ.real {x | τ < 1 - form (k x) c c} ≤ τ * ε := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = τ / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  -- the scale at which the set `θ < h` is controlled
  obtain ⟨σ₁, h1σ₁, h2σ₁, h3σ₁⟩ : ∃ σ₁ : ℝ, 0 < σ₁ ∧ σ₁ ≤ 1 ∧ 15 * σ₁ ≤ θ :=
    ⟨min 1 (θ / 15), lt_min one_pos (by linarith), min_le_left _ _, by
      have := min_le_right 1 (θ / 15)
      linarith⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((σ₁ ^ 2) ^ r)⁻¹ * (C₁ ^ r + 1) := ⟨_, rfl⟩
  have hσ₁r : 0 < (σ₁ ^ 2) ^ r := Real.rpow_pos_of_pos (by positivity) r
  have hC₁r : 0 ≤ C₁ ^ r := Real.rpow_nonneg hC₁ r
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  -- the scale at which the change of `h` is controlled
  have hcard : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hb : 0 < τ * θ ^ 2 / 3 := by positivity
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_small_factor
    (A := K * S.card * (242 * M)) (by positivity) hb
  have hσr : 0 < (σ ^ 2) ^ r := Real.rpow_pos_of_pos (by positivity) r
  obtain ⟨η₁, h1η₁, h2η₁, h3η₁⟩ := exists_small_factor
    (A := K * S.card * (2 * θ ^ 2 * ((σ ^ 2) ^ r)⁻¹)) (by positivity) hb
  obtain ⟨η₂, h1η₂, h2η₂, h3η₂⟩ := exists_small_factor (A := (θ * M) ^ 2) (by positivity) hb
  refine ⟨min η₁ η₂, lt_min h1η₁ h1η₂, (min_le_left _ _).trans h2η₁, ?_⟩
  intro μ _ _ hgap k hk ε hε0 hεη c hc F hF e he he0 hn hen hQs hQ1
  -- the function `h`
  let h : X → ℝ := fun x => 1 - form (k x) c c
  have hform : ∀ a b : G →₀ ℝ, IsBdd fun x => form (k x) a b := isBdd_form hk.isBdd
  have hh : Measurable h := measurable_const.sub (hform c c).measurable
  have hsmall : ∀ {f : X → ℝ} {t D : ℝ}, IsBdd f → 0 < t → lrNorm μ r ε f ≤ D →
      μ.real {x | t < |f x|} ≤ (t ^ r)⁻¹ * D ^ r * ε := by
    intro f t D hf ht hD
    refine (measureReal_lt_abs_le hr0 hε0 hf ht).trans ?_
    have h1 : lrNorm μ r ε f ^ r ≤ D ^ r := Real.rpow_le_rpow (lrNorm_nonneg hε0) hD hr0.le
    have h2 : 0 ≤ (t ^ r)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg ht.le r)
    gcongr
  have hηr : ∀ {f : X → ℝ}, lrNorm μ r ε f ≤ min η₁ η₂ → lrNorm μ r ε f ^ r ≤ η₁ := by
    intro f hf
    have h1 : 0 ≤ lrNorm μ r ε f := lrNorm_nonneg hε0
    have h2 : lrNorm μ r ε f ≤ η₁ := hf.trans (min_le_left _ _)
    calc lrNorm μ r ε f ^ r ≤ lrNorm μ r ε f ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' h1 (h2.trans h2η₁) zero_le_one hr
      _ ≤ η₁ := by rw [Real.rpow_one]; exact h2
  -- the set where `h` is larger than `θ`
  have hA : MeasurableSet {x | θ < h x} := measurableSet_lt measurable_const hh
  have hAμ : μ.real {x | θ < h x} ≤ M * ε := by
    have hσ₁2 : 0 < σ₁ ^ 2 := by positivity
    have h1 : {x | θ < h x} ⊆ {x | σ₁ ^ 2 < |form (k x) (c - Finsupp.single 1 1)
        (c - Finsupp.single 1 1)|} ∪ {x | σ₁ ^ 2 < |e x|} := by
      intro x hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hcon
      have h2 := (hk.isClose x).one_sub_form_le_of_small (hn x) hc hF.support hF.one h1σ₁ h2σ₁
        hcon.1 (he0 x) ((le_abs_self _).trans hcon.2)
      have h3 : θ < 1 - form (k x) c c := hx
      linarith
    have h2 := hsmall (hform (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)) hσ₁2 hQ1
    have h3 := measureReal_lt_abs_le (μ := μ) hr0 hε0 he hσ₁2
    have h4 := (hηr hen).trans h2η₁
    have h5 : ((σ₁ ^ 2) ^ r)⁻¹ * lrNorm μ r ε e ^ r * ε ≤ ((σ₁ ^ 2) ^ r)⁻¹ * 1 * ε := by
      have : 0 ≤ ((σ₁ ^ 2) ^ r)⁻¹ := inv_nonneg.2 hσ₁r.le
      gcongr
    calc μ.real {x | θ < h x} ≤ _ := measureReal_mono h1
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ ((σ₁ ^ 2) ^ r)⁻¹ * C₁ ^ r * ε + ((σ₁ ^ 2) ^ r)⁻¹ * 1 * ε :=
          add_le_add h2 (h3.trans h5)
      _ = M * ε := by rw [hM]; ring
  -- the truncated function
  let f : X → ℝ := fun x => min (max (h x - θ) 0) θ
  have hf : Measurable f := ((hh.sub_const θ).max measurable_const).min measurable_const
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_min (le_max_right _ _) hθ0.le
  have hfθ : ∀ x, f x ≤ θ := fun x => min_le_right _ _
  have hfb : ∀ x, |f x| ≤ θ := fun x => by rw [abs_of_nonneg (hf0 x)]; exact hfθ x
  have hfz : ∀ x, ¬ θ < h x → f x = 0 := fun x hx => by
    have h1 : max (h x - θ) 0 = 0 := max_eq_right (by linarith [not_lt.1 hx])
    simp only [f, h1]
    exact min_eq_left hθ0.le
  have hfd : ∀ x y, |f x - f y| ≤ |h x - h y| := fun x y => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_right]
  have hind : ∀ {B : Set X}, MeasurableSet B → IsBdd (B.indicator fun _ => (1 : ℝ)) :=
    fun {B} hB => ⟨measurable_const.indicator hB, 1, fun x => by
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, abs_one]
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact zero_le_one⟩
  have hint : ∀ {B : Set X}, MeasurableSet B →
      ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real B := fun {B} hB => by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hfint : ∫ x, f x ∂μ ≤ θ * M * ε := by
    have h1 : ∫ x, f x ∂μ ≤ ∫ x, θ * {x | θ < h x}.indicator (fun _ => (1 : ℝ)) x ∂μ := by
      refine integral_mono ((⟨hf, θ, hfb⟩ : IsBdd f).integrable μ)
        (((hind hA).const_mul θ).integrable μ) fun x => ?_
      by_cases hx : θ < h x
      · have h2 : x ∈ {x | θ < h x} := hx
        simp only [Set.indicator_of_mem h2, mul_one]
        exact hfθ x
      · have h2 : x ∉ {x | θ < h x} := hx
        simp only [Set.indicator_of_notMem h2, mul_zero]
        exact (hfz x hx).le
    rw [integral_const_mul, hint hA] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hAμ hθ0.le
  have hfint0 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  -- the change of `f`
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hdf : ∀ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ ≤
      (242 * M * σ + 2 * θ ^ 2 * ((σ ^ 2) ^ r)⁻¹ * η₁) * ε := by
    intro s hs
    let Q : X → ℝ := fun x => form (k x) (translate s c - c) (translate s c - c)
    let B : Set X := {x | σ ^ 2 < |Q x|}
    let E : Set X := {x | σ ^ 2 < |e x|}
    let A : Set X := {x | θ < h x}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (hform _ _).measurable.abs
    have hE : MeasurableSet E := measurableSet_lt measurable_const he.measurable.abs
    have hBμ : μ.real B ≤ ((σ ^ 2) ^ r)⁻¹ * η₁ * ε := by
      refine (measureReal_lt_abs_le hr0 hε0 (hform _ _) hσ2).trans ?_
      have h1 := hηr (hQs s hs)
      have h2 : 0 ≤ ((σ ^ 2) ^ r)⁻¹ := inv_nonneg.2 hσr.le
      gcongr
    have hEμ : μ.real E ≤ ((σ ^ 2) ^ r)⁻¹ * η₁ * ε := by
      refine (measureReal_lt_abs_le hr0 hε0 he hσ2).trans ?_
      have h1 := hηr hen
      have h2 : 0 ≤ ((σ ^ 2) ^ r)⁻¹ := inv_nonneg.2 hσr.le
      gcongr
    have hsm : Measurable fun x : X => s • x := measurable_const_smul s
    let ι : Set X → X → ℝ := fun B => B.indicator fun _ => (1 : ℝ)
    have hι0 : ∀ B x, 0 ≤ ι B x := fun B x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hι1 : ∀ {B : Set X} {x}, x ∈ B → ι B x = 1 := fun hx => Set.indicator_of_mem hx _
    -- the pointwise bound
    have hpt : ∀ x, (f (s • x) - f x) ^ 2 ≤ 121 * σ * (ι A x + ι A (s • x)) +
        θ ^ 2 * (ι B (s • x) + ι E (s • x)) := by
      intro x
      have p1 := hι0 A x
      have p2 := hι0 A (s • x)
      have p3 := hι0 B (s • x)
      have p4 := hι0 E (s • x)
      have hbig : (f (s • x) - f x) ^ 2 ≤ θ ^ 2 := by
        refine sq_le_sq' ?_ ?_
        · linarith [hf0 (s • x), hfθ x]
        · linarith [hf0 x, hfθ (s • x)]
      by_cases hxB : s • x ∈ B
      · have h1 : ι B (s • x) = 1 := hι1 hxB
        rw [h1]
        have h2 : 0 ≤ 121 * σ * (ι A x + ι A (s • x)) := by positivity
        have h3 : θ ^ 2 ≤ θ ^ 2 * (1 + ι E (s • x)) := by
          have : 0 ≤ θ ^ 2 * ι E (s • x) := by positivity
          linarith
        linarith
      by_cases hxE : s • x ∈ E
      · have h1 : ι E (s • x) = 1 := hι1 hxE
        rw [h1]
        have h2 : 0 ≤ 121 * σ * (ι A x + ι A (s • x)) := by positivity
        have h3 : θ ^ 2 ≤ θ ^ 2 * (ι B (s • x) + 1) := by
          have : 0 ≤ θ ^ 2 * ι B (s • x) := by positivity
          linarith
        linarith
      have h4 : 0 ≤ θ ^ 2 * (ι B (s • x) + ι E (s • x)) := by positivity
      by_cases hxA : x ∈ A ∨ s • x ∈ A
      · -- here the change of `h` is small
        have h5 : |h (s • x) - h x| ≤ 11 * σ := by
          have h6 := (hk.isClose (s • x)).abs_form_sub_form_le_of_small (hn (s • x)) hc
            (hc.translated s) hF.support (hF.translate s hs) hσ0 hσ1 (not_lt.1 hxB) (he0 _)
            ((le_abs_self _).trans (not_lt.1 hxE))
          have h7 : form (k (s • x)) (translate s c) (translate s c) = form (k x) c c :=
            form_translate (hk.equivariant x s) c c
          rw [h7] at h6
          have h8 : h (s • x) - h x = form (k x) c c - form (k (s • x)) c c := by
            simp only [h]
            ring
          rw [h8]
          exact h6
        have h6 : (f (s • x) - f x) ^ 2 ≤ (11 * σ) ^ 2 := by
          rw [← sq_abs (f (s • x) - f x)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hfd _ _).trans h5) 2
        have h7 : 1 ≤ ι A x + ι A (s • x) := by
          rcases hxA with hx | hx
          · rw [hι1 hx]
            linarith
          · rw [hι1 hx]
            linarith
        have h8 : (11 * σ) ^ 2 ≤ 121 * σ := by nlinarith
        have h9 : 121 * σ ≤ 121 * σ * (ι A x + ι A (s • x)) :=
          le_mul_of_one_le_right (by positivity) h7
        linarith
      · rw [not_or] at hxA
        have h5 : f x = 0 := hfz x hxA.1
        have h6 : f (s • x) = 0 := hfz _ hxA.2
        rw [h5, h6, sub_zero, zero_pow two_ne_zero]
        have h2 : 0 ≤ 121 * σ * (ι A x + ι A (s • x)) := by positivity
        linarith
    have b1 : IsBdd fun x => ι A x + ι A (s • x) := (hind hA).add ((hind hA).comp hsm)
    have b2 : IsBdd fun x => ι B (s • x) + ι E (s • x) :=
      ((hind hB).comp hsm).add ((hind hE).comp hsm)
    have b3 : IsBdd fun x => f (s • x) - f x :=
      ((⟨hf, θ, hfb⟩ : IsBdd f).comp hsm).sub ⟨hf, θ, hfb⟩
    have b4 : IsBdd fun x => (f (s • x) - f x) ^ 2 := by
      simp only [sq]
      exact b3.mul b3
    have hιs : ∀ {B : Set X}, MeasurableSet B → ∫ x, ι B (s • x) ∂μ = μ.real B := fun hB => by
      rw [integral_smul_eq_self (ι _)]
      exact hint hB
    have h1 := integral_mono (b4.integrable μ)
      (((b1.const_mul (121 * σ)).add (b2.const_mul (θ ^ 2))).integrable μ) hpt
    rw [integral_add ((b1.const_mul (121 * σ)).integrable μ) ((b2.const_mul (θ ^ 2)).integrable μ),
      integral_const_mul, integral_const_mul, integral_add ((hind hA).integrable μ)
        (((hind hA).comp hsm).integrable μ), integral_add (((hind hB).comp hsm).integrable μ)
        (((hind hE).comp hsm).integrable μ), hιs hA, hιs hB, hιs hE] at h1
    have h2 : ∫ x, ι A x ∂μ = μ.real A := hint hA
    rw [h2] at h1
    have h3 : 121 * σ * (μ.real A + μ.real A) ≤ 121 * σ * (M * ε + M * ε) := by
      have : μ.real A ≤ M * ε := hAμ
      gcongr
    have h4 : θ ^ 2 * (μ.real B + μ.real E) ≤
        θ ^ 2 * (((σ ^ 2) ^ r)⁻¹ * η₁ * ε + ((σ ^ 2) ^ r)⁻¹ * η₁ * ε) := by gcongr
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h3 h4
      _ = _ := by ring
  -- the gap
  have hgap' := hgap f θ hf hfb
  have hsum : ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ ≤
      S.card * ((242 * M * σ + 2 * θ ^ 2 * ((σ ^ 2) ^ r)⁻¹ * η₁) * ε) := by
    refine (Finset.sum_le_sum hdf).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hfint2 : (∫ x, f x ∂μ) ^ 2 ≤ (θ * M) ^ 2 * ε * ε := by
    refine (pow_le_pow_left₀ hfint0 hfint 2).trans (le_of_eq ?_)
    ring
  have h3 := hσ σ hσ0.le le_rfl
  have h4 := h3η₁ η₁ h1η₁.le le_rfl
  have h5 := h3η₂ ε hε0.le (hεη.trans (min_le_right _ _))
  have hf2 : ∫ x, f x ^ 2 ∂μ ≤ τ * θ ^ 2 * ε := by
    have h6 : K * ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ ≤
        (K * S.card * (242 * M) * σ + K * S.card * (2 * θ ^ 2 * ((σ ^ 2) ^ r)⁻¹) * η₁) * ε := by
      refine (mul_le_mul_of_nonneg_left hsum hK).trans (le_of_eq ?_)
      ring
    calc ∫ x, f x ^ 2 ∂μ ≤ _ := hgap'
      _ ≤ (K * S.card * (242 * M) * σ + K * S.card * (2 * θ ^ 2 * ((σ ^ 2) ^ r)⁻¹) * η₁) * ε +
          (θ * M) ^ 2 * ε * ε := add_le_add h6 hfint2
      _ ≤ (τ * θ ^ 2 / 3 + τ * θ ^ 2 / 3) * ε + τ * θ ^ 2 / 3 * ε := by gcongr
      _ = _ := by ring
  -- Markov's inequality
  have hτset : MeasurableSet {x | τ < h x} := measurableSet_lt measurable_const hh
  have h7 : θ ^ 2 * μ.real {x | τ < h x} ≤ ∫ x, f x ^ 2 ∂μ := by
    rw [← hint hτset, ← integral_const_mul]
    have b5 : IsBdd fun x => f x ^ 2 := by
      simp only [sq]
      exact (⟨hf, θ, hfb⟩ : IsBdd f).mul ⟨hf, θ, hfb⟩
    refine integral_mono (((hind hτset).const_mul _).integrable μ) (b5.integrable μ) fun x => ?_
    by_cases hx : x ∈ {x | τ < h x}
    · simp only [Set.indicator_of_mem hx, mul_one]
      have h8 : τ < h x := hx
      have h9 : f x = θ := by
        have : θ ≤ max (h x - θ) 0 := le_max_of_le_left (by rw [hθ] at *; linarith)
        exact min_eq_right this
      rw [h9]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
      exact sq_nonneg _
  have h8 : θ ^ 2 * μ.real {x | τ < h x} ≤ θ ^ 2 * (τ * ε) :=
    (h7.trans hf2).trans (le_of_eq (by ring))
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- **Rounding.** The map `γ` is almost equivariant outside of a small set, and it is not far from
the point `1`. -/
theorem exists_rounding [Countable G] (S : Finset G) {K r C₁ τ : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hC₁ : 0 ≤ C₁) (hτ : 0 < τ) : ∃ η, 0 < η ∧ η ≤ 1 ∧
    ∀ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ], HasGap μ S K →
    ∀ k : X → G → G → ℝ, IsCloseFamily k → ∀ ε, 0 < ε → ε ≤ η →
    ∀ c, IsConvexComb c → ∀ F, SupportsIn S c F → ∀ e : X → ℝ, IsBdd e → (∀ x, 0 ≤ e x) →
      (∀ x, NearPSD F (k x) (e x)) → lrNorm μ r ε e ≤ η →
      (∀ s ∈ S, lrNorm μ r ε (fun x => form (k x) (translate s c - c) (translate s c - c)) ≤ η) →
      lrNorm μ r ε (fun x => form (k x) (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)) ≤ C₁ →
      ∃ γ : X → G, (∀ g, MeasurableSet {x | γ x = g}) ∧
        (∀ s ∈ S, μ.real {x | 4 * τ < 1 - k (s • x) (γ (s • x)) (s * γ x)} ≤ 3 * τ * ε) ∧
        ∀ t, 0 < t → μ.real {x | 2 * τ + t < 1 - k x 1 (γ x)} ≤
          (τ + ((2 * t) ^ r)⁻¹ * C₁ ^ r) * ε := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  obtain ⟨η₁, h1η₁, h2η₁, hmain⟩ := exists_height_bound (X := X) S hK hr hC₁ hτ
  have h2τ : 0 < 2 * τ := by linarith
  have h2τr : 0 < (2 * τ) ^ r := Real.rpow_pos_of_pos h2τ r
  obtain ⟨η₂, h1η₂, h2η₂, h3η₂⟩ := exists_small_factor (A := ((2 * τ) ^ r)⁻¹) (by positivity) hτ
  refine ⟨min η₁ η₂, lt_min h1η₁ h1η₂, (min_le_left _ _).trans h2η₁, ?_⟩
  intro μ _ _ hgap k hk ε hε0 hεη c hc F hF e he he0 hn hen hQs hQ1
  have hh := hmain μ hgap k hk ε hε0 (hεη.trans (min_le_left _ _)) c hc F hF e he he0 hn
    (hen.trans (min_le_left _ _)) (fun s hs => (hQs s hs).trans (min_le_left _ _)) hQ1
  have hform : ∀ a b : G →₀ ℝ, IsBdd fun x => form (k x) a b := isBdd_form hk.isBdd
  obtain ⟨γ, hγ, hγ'⟩ := exists_measurable_choice
    (A := fun g : G => {x | form (k x) c c ≤ form (k x) (Finsupp.single g 1) c})
    (fun g => measurableSet_le (hform c c).measurable (hform _ c).measurable)
    (fun x => by
      obtain ⟨g, _, hg⟩ := hc.exists_le_linear ((form (k x)).flip c)
      exact ⟨g, hg⟩)
  refine ⟨γ, hγ, fun s hs => ?_, fun t ht => ?_⟩
  · let Q : X → ℝ := fun x => form (k x) (translate s c - c) (translate s c - c)
    have hQ : IsBdd Q := hform _ _
    have hA : MeasurableSet {x | τ < 1 - form (k x) c c} :=
      measurableSet_lt measurable_const (measurable_const.sub (hform c c).measurable)
    have hB : MeasurableSet {x | 2 * τ < |Q x|} :=
      measurableSet_lt measurable_const hQ.measurable.abs
    have h1 : {x | 4 * τ < 1 - k (s • x) (γ (s • x)) (s * γ x)} ⊆
        ({x | τ < 1 - form (k x) c c} ∪ {x | s • x ∈ {x | τ < 1 - form (k x) c c}}) ∪
          {x | s • x ∈ {x | 2 * τ < |Q x|}} := by
      intro x hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hcon
      obtain ⟨⟨h2, h3⟩, h4⟩ := hcon
      have h7 : form (k (s • x)) (translate s c) (translate s c) = form (k x) c c :=
        form_translate (hk.equivariant x s) c c
      have h8 : form (k (s • x)) (Finsupp.single (s * γ x) 1) (translate s c) =
          form (k x) (Finsupp.single (γ x) 1) c := by
        rw [← translate_pointMass]
        exact form_translate (hk.equivariant x s) _ c
      have h9 := (hk.isClose (s • x)).one_sub_le_of_centres hc (hc.translated s)
        (g := γ (s • x)) (g' := s * γ x) h3 (by rw [h7]; exact h2) (hγ' (s • x))
        (by rw [h7, h8]; exact hγ' x) h4
      have hx' : 4 * τ < 1 - k (s • x) (γ (s • x)) (s * γ x) := hx
      linarith
    have h2 : μ.real {x | 2 * τ < |Q x|} ≤ τ * ε := by
      refine (measureReal_lt_abs_le hr0 hε0 hQ h2τ).trans ?_
      have h3 : lrNorm μ r ε Q ≤ η₂ := (hQs s hs).trans (min_le_right _ _)
      have h4 : 0 ≤ lrNorm μ r ε Q := lrNorm_nonneg hε0
      have h5 : lrNorm μ r ε Q ^ r ≤ η₂ :=
        calc lrNorm μ r ε Q ^ r ≤ lrNorm μ r ε Q ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' h4 (h3.trans h2η₂) zero_le_one hr
          _ ≤ η₂ := by rw [Real.rpow_one]; exact h3
      exact mul_le_mul_of_nonneg_right (h3η₂ _ (Real.rpow_nonneg h4 r) h5) hε0.le
    calc _ ≤ _ := measureReal_mono h1
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ (τ * ε + τ * ε) + τ * ε := by
          rw [measureReal_smul_mem μ s hA, measureReal_smul_mem μ s hB]
          exact add_le_add (add_le_add hh hh) h2
      _ = _ := by ring
  · let Q : X → ℝ := fun x =>
      form (k x) (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)
    have hQ : IsBdd Q := hform _ _
    have h1 : {x | 2 * τ + t < 1 - k x 1 (γ x)} ⊆
        {x | τ < 1 - form (k x) c c} ∪ {x | 2 * t < |Q x|} := by
      intro x hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hcon
      have h2 := (hk.isClose x).one_sub_le_of_centre_one hc hcon.1 (hγ' x)
      have h3 : |form (k x) (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)| ≤ 2 * t := hcon.2
      have hx' : 2 * τ + t < 1 - k x 1 (γ x) := hx
      linarith
    have h2 : μ.real {x | 2 * t < |Q x|} ≤ ((2 * t) ^ r)⁻¹ * C₁ ^ r * ε := by
      refine (measureReal_lt_abs_le hr0 hε0 hQ (by linarith)).trans ?_
      have h3 : lrNorm μ r ε Q ^ r ≤ C₁ ^ r :=
        Real.rpow_le_rpow (lrNorm_nonneg hε0) hQ1 hr0.le
      have h4 : 0 ≤ ((2 * t) ^ r)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg (by linarith) r)
      gcongr
    calc _ ≤ _ := measureReal_mono h1
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ τ * ε + ((2 * t) ^ r)⁻¹ * C₁ ^ r * ε := add_le_add hh h2
      _ = _ := by ring

end

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
