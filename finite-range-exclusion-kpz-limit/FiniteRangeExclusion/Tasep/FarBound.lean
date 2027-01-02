/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.FirstCell
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Paths from a part of the boundary

The last passage value with arbitrary values on the boundary path is monotone, commutes with
maxima, and restricts to sub-rectangles. Together with the exact exponential moment this bounds
the paths which start on a given part of the boundary.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Tasep

/-- Last passage with the values `β` on and below the boundary path. -/
noncomputable def lppB (b : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (ω : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => β 0 j
  | i + 1, 0 => β (i + 1) 0
  | i + 1, j + 1 =>
    if j + 1 ≤ b i then β (i + 1) (j + 1)
    else max (lppB b β ω i (j + 1)) (lppB b β ω (i + 1) j) + ω i j

/-- The vertices of the boundary path. -/
def OnPath (b : ℕ → ℕ) (i j : ℕ) : Prop := b i ≤ j ∧ (i = 0 ∨ j ≤ b (i - 1))

theorem lppB_zero (b : ℕ → ℕ) (β ω : ℕ → ℕ → ℝ) (j : ℕ) : lppB b β ω 0 j = β 0 j := by
  rw [lppB]

theorem lppB_bottom (b : ℕ → ℕ) (β ω : ℕ → ℕ → ℝ) (i : ℕ) : lppB b β ω i 0 = β i 0 := by
  cases i <;> rw [lppB]

theorem lppB_boundary (b : ℕ → ℕ) (β ω : ℕ → ℕ → ℝ) (i j : ℕ) (h : j ≤ b i) :
    lppB b β ω (i + 1) j = β (i + 1) j := by
  cases j with
  | zero => exact lppB_bottom _ _ _ _
  | succ j => rw [lppB, ite_eq_left h]

theorem lppB_interior (b : ℕ → ℕ) (β ω : ℕ → ℕ → ℝ) (i j : ℕ) (h : b i ≤ j) :
    lppB b β ω (i + 1) (j + 1)
      = max (lppB b β ω i (j + 1)) (lppB b β ω (i + 1) j) + ω i j := by
  rw [lppB, ite_eq_right (by omega)]

theorem lpp_eq_lppB (b : ℕ → ℕ) (A B : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) :
    ∀ i j, lpp b A B ω i j = lppB b (fun i j => A i + B j) ω i j := by
  intro i
  induction i with
  | zero => intro j; rw [lpp_zero, lppB_zero]
  | succ i ih =>
    intro j
    induction j with
    | zero => rw [lppB_bottom, lpp]
    | succ j ihj =>
      by_cases h : b i ≤ j
      · rw [lpp_interior _ _ _ _ _ _ h, lppB_interior _ _ _ _ _ h, ih, ihj]
      · rw [lpp_boundary _ _ _ _ _ _ (by omega), lppB_boundary _ _ _ _ _ (by omega)]

/-- A vertex on or above the boundary path. -/
def Above (b : ℕ → ℕ) (i j : ℕ) : Prop := i = 0 ∧ b 0 ≤ j ∨ i ≠ 0 ∧ b (i - 1) ≤ j

/-- An induction principle for the vertices on or above the path. -/
theorem above_induction {b : ℕ → ℕ} (hb : Antitone b) {P : ℕ → ℕ → Prop}
    (hpath : ∀ i j, OnPath b i j → P i j)
    (hint : ∀ i j, b i ≤ j → P i (j + 1) → P (i + 1) j → P (i + 1) (j + 1)) :
    ∀ i j, b i ≤ j → (i = 0 ∨ b i ≤ j) → P i j := by
  intro i
  induction i with
  | zero => exact fun j h _ => hpath 0 j ⟨h, Or.inl rfl⟩
  | succ i ih =>
    rintro j h -
    induction j, h using Nat.le_induction with
    | base =>
      exact hpath _ _ ⟨le_rfl, Or.inr (by simpa using hb (Nat.le_succ i))⟩
    | succ j hj ihj =>
      by_cases h : b i ≤ j
      · exact hint i j h (ih (j + 1) (by omega) (Or.inr (by omega))) ihj
      · exact hpath _ _ ⟨by omega, Or.inr (by simpa using (by omega : j + 1 ≤ b i))⟩

theorem lppB_le_max {b : ℕ → ℕ} (hb : Antitone b) {β β₁ β₂ ω : ℕ → ℕ → ℝ}
    (h : ∀ i j, OnPath b i j → β i j ≤ max (β₁ i j) (β₂ i j)) {i j : ℕ} (hij : b i ≤ j) :
    lppB b β ω i j ≤ max (lppB b β₁ ω i j) (lppB b β₂ ω i j) := by
  refine above_induction hb
    (P := fun i j => lppB b β ω i j ≤ max (lppB b β₁ ω i j) (lppB b β₂ ω i j))
    (fun i j hp => ?_) (fun i j hc h1 h2 => ?_) i j hij (Or.inr hij)
  · have e : ∀ γ : ℕ → ℕ → ℝ, lppB b γ ω i j = γ i j := by
      intro γ
      cases i with
      | zero => exact lppB_zero _ _ _ _
      | succ i => exact lppB_boundary _ _ _ _ _ (by simpa using hp.2.resolve_left (by omega))
    simpa only [e] using h i j hp
  · simp only [lppB_interior _ _ _ _ _ hc]
    rw [max_add_add_right]
    refine add_le_add (max_le ?_ ?_) le_rfl
    exacts [h1.trans (max_le_max (le_max_left _ _) (le_max_left _ _)),
      h2.trans (max_le_max (le_max_right _ _) (le_max_right _ _))]

theorem lppB_mono {b : ℕ → ℕ} (hb : Antitone b) {β β' ω : ℕ → ℕ → ℝ}
    (h : ∀ i j, OnPath b i j → β i j ≤ β' i j) {i j : ℕ} (hij : b i ≤ j) :
    lppB b β ω i j ≤ lppB b β' ω i j :=
  (lppB_le_max hb (β₁ := β') (β₂ := β')
    (fun i j hp => (h i j hp).trans (le_max_left _ _)) hij).trans_eq (max_self _)

/-! ### Sub-rectangles -/

set_option maxHeartbeats 1600000 in
/-- The paths which start strictly inside a corner stay in it. -/
theorem lppB_le_shift {b : ℕ → ℕ} (hb : Antitone b) {β β' ω : ℕ → ℕ → ℝ} {i₁ j₁ : ℕ}
    {q M S : ℝ} (hω : ∀ i j, 0 ≤ ω i j)
    (hS : ∀ i j, b i ≤ j → lppB b (fun _ _ => 0) ω i j ≤ S) (hM : S + q ≤ M)
    (hβ' : ∀ i j, 0 ≤ β' i j)
    (h1 : ∀ i j, OnPath b i j → (i₁ = 0 ∨ i₁ < i) → (j₁ = 0 ∨ j₁ < j) →
      β i j ≤ β' (i - i₁) (j - j₁) - q)
    (h2 : ∀ i j, OnPath b i j → ¬ ((i₁ = 0 ∨ i₁ < i) ∧ (j₁ = 0 ∨ j₁ < j)) → β i j ≤ -M)
    {i j : ℕ} (hij : b i ≤ j) (hi : i₁ = 0 ∨ i₁ < i) (hj : j₁ = 0 ∨ j₁ < j) :
    lppB b β ω i j
      ≤ lppB (fun k => b (k + i₁) - j₁) β' (fun a c => ω (a + i₁) (c + j₁)) (i - i₁) (j - j₁)
        - q := by
  set b' : ℕ → ℕ := fun k => b (k + i₁) - j₁ with hb'
  set ω' : ℕ → ℕ → ℝ := fun a c => ω (a + i₁) (c + j₁) with hω'
  have hb'a : Antitone b' := fun a c h => Nat.sub_le_sub_right (hb (by omega)) _
  have nonneg : ∀ i j, b' i ≤ j → 0 ≤ lppB b' β' ω' i j := by
    intro i j h
    refine above_induction hb'a (P := fun i j => 0 ≤ lppB b' β' ω' i j) (fun i j hp => ?_)
      (fun i j hc a _ => ?_) i j h (Or.inr h)
    · cases i with
      | zero => rw [lppB_zero]; exact hβ' _ _
      | succ i =>
        rw [lppB_boundary _ _ _ _ _ (by simpa using hp.2.resolve_left (by omega))]
        exact hβ' _ _
    · rw [lppB_interior _ _ _ _ _ hc]
      exact add_nonneg (a.trans (le_max_left _ _)) (hω _ _)
  have shift : ∀ i j, b i ≤ j → b' (i - i₁) ≤ j - j₁ ∨ i < i₁ := by
    intro i j h
    rcases lt_or_ge i i₁ with hi | hi
    · exact Or.inr hi
    · refine Or.inl ?_
      simp only [hb', Nat.sub_add_cancel hi]
      exact Nat.sub_le_sub_right h _
  have key : ∀ i j, b i ≤ j →
      ((i₁ = 0 ∨ i₁ < i) → (j₁ = 0 ∨ j₁ < j) →
        lppB b β ω i j ≤ lppB b' β' ω' (i - i₁) (j - j₁) - q) ∧
      (¬ ((i₁ = 0 ∨ i₁ < i) ∧ (j₁ = 0 ∨ j₁ < j)) →
        lppB b β ω i j ≤ lppB b (fun _ _ => 0) ω i j - M) := by
    intro i j h
    refine above_induction hb (P := fun i j =>
      ((i₁ = 0 ∨ i₁ < i) → (j₁ = 0 ∨ j₁ < j) →
        lppB b β ω i j ≤ lppB b' β' ω' (i - i₁) (j - j₁) - q) ∧
      (¬ ((i₁ = 0 ∨ i₁ < i) ∧ (j₁ = 0 ∨ j₁ < j)) →
        lppB b β ω i j ≤ lppB b (fun _ _ => 0) ω i j - M))
      (fun i j hp => ?_) (fun i j hc a c => ?_) i j h (Or.inr h)
    · have e : ∀ γ : ℕ → ℕ → ℝ, lppB b γ ω i j = γ i j := by
        intro γ
        cases i with
        | zero => exact lppB_zero _ _ _ _
        | succ i => exact lppB_boundary _ _ _ _ _ (by simpa using hp.2.resolve_left (by omega))
      refine ⟨fun hi hj => ?_, fun hn => ?_⟩
      · have e' : lppB b' β' ω' (i - i₁) (j - j₁) = β' (i - i₁) (j - j₁) := by
          rcases Nat.eq_zero_or_pos (i - i₁) with h0 | h0
          · rw [h0, lppB_zero]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 h0
            rw [hk, lppB_boundary]
            have hik : i - 1 = k + i₁ := by omega
            have := hp.2.resolve_left (by omega)
            rw [hik] at this
            exact Nat.sub_le_sub_right this _
        rw [e, e']
        exact h1 i j hp hi hj
      · rw [e, e, zero_sub]
        exact h2 i j hp hn
    · refine ⟨fun hi hj => ?_, fun hn => ?_⟩
      · have hii : i₁ ≤ i := by omega
        have hjj : j₁ ≤ j := by omega
        have ei : i + 1 - i₁ = (i - i₁) + 1 := by omega
        have ej : j + 1 - j₁ = (j - j₁) + 1 := by omega
        have hcc : b' (i - i₁) ≤ j - j₁ :=
          (shift i j hc).resolve_right (not_lt.2 hii)
        have low : ∀ a c : ℕ, b a ≤ c → lppB b (fun _ _ => 0) ω a c - M ≤ -q := fun a c h => by
          linarith [hS a c h]
        -- both predecessors
        have hP : lppB b β ω i (j + 1)
            ≤ lppB b' β' ω' (i - i₁) (j - j₁ + 1) - q := by
          by_cases hin : i₁ = 0 ∨ i₁ < i
          · have := a.1 hin (by omega)
            rwa [ej] at this
          · refine (a.2 (fun h => hin h.1)).trans ((low i (j + 1) (by omega)).trans ?_)
            have e0 : i - i₁ = 0 := by omega
            rw [e0, lppB_zero]
            linarith [hβ' 0 (j - j₁ + 1)]
        have hQ : lppB b β ω (i + 1) j
            ≤ lppB b' β' ω' (i - i₁ + 1) (j - j₁) - q := by
          have hbi : b (i + 1) ≤ j := (hb (Nat.le_succ i)).trans hc
          by_cases hin : j₁ = 0 ∨ j₁ < j
          · have := c.1 (by omega) hin
            rwa [ei] at this
          · refine (c.2 (fun h => hin h.2)).trans ((low (i + 1) j hbi).trans ?_)
            have e0 : j - j₁ = 0 := by omega
            rw [e0, lppB_bottom]
            linarith [hβ' (i - i₁ + 1) 0]
        rw [lppB_interior _ _ _ _ _ hc, ei, ej, lppB_interior _ _ _ _ _ hcc]
        have ew : ω' (i - i₁) (j - j₁) = ω i j := by
          simp only [hω', Nat.sub_add_cancel hii, Nat.sub_add_cancel hjj]
        rw [ew]
        have := max_le_max hP hQ
        rw [max_sub_sub_right] at this
        linarith
      · rw [lppB_interior _ _ _ _ _ hc, lppB_interior _ _ _ _ _ hc]
        have a2 := a.2 (fun h => hn ⟨by omega, h.2⟩)
        have c2 := c.2 (fun h => hn ⟨h.1, by omega⟩)
        have := max_le_max a2 c2
        rw [max_sub_sub_right] at this
        linarith
  exact (key i j hij).1 hi hj

/-! ### Partial sums of exponentials -/

theorem lintegral_exp_neg_expMeasure {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-θ * x)) ∂expMeasure r
      = ENNReal.ofReal (r / (r + θ)) := by
  have h := withDensity_exp_expMeasure (r := r) (t := -θ) hr (by linarith)
  rw [sub_neg_eq_add] at h
  have := isProbabilityMeasure_expMeasure (r := r + θ) (by linarith)
  have := congrArg (fun μ : Measure ℝ => μ Set.univ) h
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using this

set_option maxHeartbeats 1600000 in
/-- **Maximal inequality**: the sum of the first `k` exponentials falls `x` below `k c` for some
`k ≤ n` with probability at most `exp (-θ x) (E exp (θ (c - X)))ⁿ`. -/
theorem maximal_exp_sum {r θ c : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ)
    (hc : 1 ≤ Real.exp (θ * c) * (r / (r + θ))) (n : ℕ) (x : ℝ) :
    (Measure.pi fun _ : Fin n => expMeasure r)
        {s | ∃ k ≤ n, x ≤ ∑ t ∈ range k, (c - extZero s t)}
      ≤ ENNReal.ofReal (Real.exp (-θ * x) * (Real.exp (θ * c) * (r / (r + θ))) ^ n) := by
  have hP := isProbabilityMeasure_expMeasure hr
  set M := Real.exp (θ * c) * (r / (r + θ)) with hM
  induction n generalizing x with
  | zero =>
    rcases le_or_gt x 0 with hx | hx
    · refine prob_le_one.trans ?_
      rw [pow_zero, mul_one, ENNReal.one_le_ofReal]
      exact Real.one_le_exp (by nlinarith)
    · have : {s : Fin 0 → ℝ | ∃ k ≤ 0, x ≤ ∑ t ∈ range k, (c - extZero s t)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun s ⟨k, hk, h⟩ => ?_
        rw [Nat.le_zero.1 hk, range_zero, sum_empty] at h
        exact absurd h (not_le.2 hx)
      rw [this, measure_empty]
      exact zero_le
  | succ n ih =>
    have hM0 : 0 ≤ M := zero_le_one.trans hc
    rcases le_or_gt x 0 with hx | hx
    · refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by nlinarith))
        (one_le_pow₀ hc)
    set E : ∀ n : ℕ, ℝ → Set (Fin n → ℝ) :=
      fun n x => {s | ∃ k ≤ n, x ≤ ∑ t ∈ range k, (c - extZero s t)} with hE
    have hEm : ∀ (n : ℕ), MeasurableSet
        {p : ℝ × (Fin n → ℝ) | p.2 ∈ E n p.1} := by
      intro n
      have : {p : ℝ × (Fin n → ℝ) | p.2 ∈ E n p.1}
          = ⋃ k ∈ Iic n, {p | p.1 ≤ ∑ t ∈ range k, (c - extZero p.2 t)} := by
        ext p
        simp [hE]
      rw [this]
      refine (Iic n).measurableSet_biUnion fun k _ => ?_
      refine measurableSet_le measurable_fst (Finset.measurable_sum _ fun t _ => ?_)
      refine measurable_const.sub ?_
      unfold extZero
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_snd
      · exact measurable_const
    have split := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => expMeasure r) 0).symm
    have hmem : ∀ (y : ℝ) (s : Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (y, s) ∈ E (n + 1) x
          → s ∈ E n (x - (c - y)) := by
      intro y s h
      have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (y, s)
          = Fin.cons y s := by
        funext i
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
      rw [e] at h
      obtain ⟨k, hk, h⟩ := h
      cases k with
      | zero =>
        rw [range_zero, sum_empty] at h
        exact absurd h (not_le.2 hx)
      | succ k =>
        refine ⟨k, Nat.succ_le_succ_iff.1 hk, ?_⟩
        rw [sum_range_succ'] at h
        have e0 : extZero (Fin.cons y s : Fin (n + 1) → ℝ) 0 = y := by
          simp [extZero]
        have es : ∀ t, extZero (Fin.cons y s : Fin (n + 1) → ℝ) (t + 1) = extZero s t := by
          intro t
          unfold extZero
          by_cases ht : t < n
          · rw [dif_pos ht, dif_pos (Nat.succ_lt_succ ht)]
            exact Fin.cons_succ (α := fun _ => ℝ) y s ⟨t, ht⟩
          · rw [dif_neg ht, dif_neg (fun h => ht (Nat.succ_lt_succ_iff.1 h))]
        rw [e0] at h
        simp only [es] at h
        linarith
    have hmeas : MeasurableSet (E (n + 1) x) :=
      (hEm (n + 1)).preimage (f := fun s => (x, s)) (measurable_const.prodMk measurable_id)
    have hpre := split.measure_preimage hmeas.nullMeasurableSet
    have hmeas' : MeasurableSet
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' E (n + 1) x) :=
      hmeas.preimage (MeasurableEquiv.measurable _)
    change (Measure.pi fun _ : Fin (n + 1) => expMeasure r) (E (n + 1) x) ≤ _
    rw [← hpre, Measure.prod_apply hmeas']
    refine (lintegral_mono (g := fun y => ENNReal.ofReal (Real.exp (-θ * x) * M ^ n
      * Real.exp (θ * c)) * ENNReal.ofReal (Real.exp (-θ * y))) fun y => ?_).trans ?_
    · refine (measure_mono fun s hs => hmem y s hs).trans ((ih (x - (c - y))).trans_eq ?_)
      beta_reduce
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e : Real.exp (-θ * (x - (c - y)))
          = Real.exp (-θ * x) * Real.exp (θ * c) * Real.exp (-θ * y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [e]
      ring
    · rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_expMeasure hr hθ,
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg _ ?_)
      rw [pow_succ, hM]
      ring

end FiniteRangeExclusion.Tasep
