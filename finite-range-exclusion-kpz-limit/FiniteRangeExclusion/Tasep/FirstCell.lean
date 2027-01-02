/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.LPP

/-!
# The first cell of exponential last passage percolation

The region is described by the number `e j` of cells already done in each row. The smallest
weight among the corners is exponential with the number of corners as rate, each corner has the
same chance, and the rest is a fresh last passage problem.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Tasep

variable {m n : ℕ}

/-- The boundary level under the column `i`: the number of rows which have done it. -/
def bOf (e : Fin n → ℕ) (i : ℕ) : ℕ := (univ.filter fun j => i < e j).card

theorem antitone_bOf (e : Fin n → ℕ) : Antitone (bOf e) := by
  intro i i' h
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  omega

theorem bOf_le (e : Fin n → ℕ) (i : ℕ) : bOf e i ≤ n := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fin]

theorem bOf_le_iff {e : Fin n → ℕ} (he : Antitone e) (i : ℕ) (j : Fin n) :
    bOf e i ≤ j ↔ e j ≤ i := by
  constructor
  · intro h
    by_contra hc
    have hsub : Iic j ⊆ univ.filter fun k => i < e k := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and]
      have := he (mem_Iic.1 hk)
      omega
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold bOf at h
    omega
  · intro h
    have hsub : (univ.filter fun k => i < e k) ⊆ Iio j := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      rw [mem_Iio]
      by_contra hc
      have := he (not_lt.1 hc)
      omega
    have := card_le_card hsub
    rwa [Fin.card_Iio] at this

/-- The weights of the cells, extended by zero. -/
def wext (ω : LWeights m n) (a c : ℕ) : ℝ :=
  if h : a < m ∧ c < n then ω (⟨a, h.1⟩, ⟨c, h.2⟩) else 0

/-- The last passage value of the region left by `e`. -/
noncomputable def gE (m : ℕ) (e : Fin n → ℕ) (ω : LWeights m n) (i j : ℕ) : ℝ :=
  lpp (bOf e) (fun _ => 0) (fun _ => 0) (wext ω) i j

theorem gE_boundary (e : Fin n → ℕ) (ω : LWeights m n) (i j : ℕ) (h : j ≤ bOf e i) :
    gE m e ω i j = 0 := by
  unfold gE
  rw [lpp_boundary' (antitone_bOf e) _ _ _ _ _ h, add_zero]

theorem gE_left (e : Fin n → ℕ) (ω : LWeights m n) (j : ℕ) : gE m e ω 0 j = 0 := by
  unfold gE
  rw [lpp_zero, add_zero]

theorem gE_bottom (e : Fin n → ℕ) (ω : LWeights m n) (i : ℕ) : gE m e ω i 0 = 0 := by
  cases i with
  | zero => exact gE_left _ _ _
  | succ i => unfold gE; rw [lpp, add_zero]

theorem gE_interior (e : Fin n → ℕ) (ω : LWeights m n) (i j : ℕ) (h : bOf e i ≤ j) :
    gE m e ω (i + 1) (j + 1)
      = max (gE m e ω i (j + 1)) (gE m e ω (i + 1) j) + wext ω i j :=
  lpp_interior _ _ _ _ _ _ h

/-- The rows which can do their next cell. -/
def corners (m : ℕ) (e : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun j => e j < m ∧ ∀ k < j, e j < e k

/-- The rows which do the next cell of the row `j`. -/
def advance (e : Fin n → ℕ) (j : Fin n) : Fin n → ℕ := Function.update e j (e j + 1)

/-- A state of the rows. -/
def Valid (m : ℕ) (e : Fin n → ℕ) : Prop := Antitone e ∧ ∀ j, e j ≤ m

theorem valid_advance {e : Fin n → ℕ} (he : Valid m e) {j : Fin n} (hj : j ∈ corners m e) :
    Valid m (advance e j) := by
  simp only [corners, mem_filter, mem_univ, true_and] at hj
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · unfold advance
    rcases eq_or_ne b j with rfl | hb
    · rcases eq_or_ne a b with rfl | ha
      · exact le_rfl
      · rw [Function.update_self, Function.update_of_ne ha]
        have := hj.2 a (lt_of_le_of_ne hab ha)
        omega
    · rw [Function.update_of_ne hb]
      rcases eq_or_ne a j with rfl | ha
      · rw [Function.update_self]
        have := he.1 hab
        omega
      · rw [Function.update_of_ne ha]
        exact he.1 hab
  · unfold advance
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      exact hj.1
    · rw [Function.update_of_ne hk]
      exact he.2 k

/-- The corner cell of the row `j`. -/
def IsCorner (e : Fin n → ℕ) (c : Fin m × Fin n) : Prop :=
  c.2 ∈ corners m e ∧ (c.1 : ℕ) = e c.2

instance (e : Fin n → ℕ) (c : Fin m × Fin n) : Decidable (IsCorner e c) := by
  unfold IsCorner; infer_instance

/-- The cells of the corners. -/
def cornerCells (m : ℕ) (e : Fin n → ℕ) : Finset (Fin m × Fin n) :=
  univ.filter fun c => IsCorner e c

set_option maxHeartbeats 1600000 in
theorem gE_shift {e : Fin n → ℕ} (he : Valid m e) {ω ω' : LWeights m n} {s : ℝ} (hs : 0 ≤ s)
    (h0 : ∀ c, 0 ≤ ω' c) (h1 : ∀ c, ω c = ω' c + if IsCorner e c then s else 0) :
    ∀ i ≤ m, ∀ j ≤ n, 0 ≤ gE m e ω' i j ∧
      gE m e ω i j = gE m e ω' i j
        + if i ≠ 0 ∧ j ≠ 0 ∧ bOf e (i - 1) < j then s else 0 := by
  have hbdy : ∀ i j, ¬ (i ≠ 0 ∧ j ≠ 0 ∧ bOf e (i - 1) < j) →
      ∀ w : LWeights m n, gE m e w i j = 0 := by
    intro i j h w
    cases i with
    | zero => exact gE_left _ _ _
    | succ i =>
      cases j with
      | zero => exact gE_bottom _ _ _
      | succ j =>
        have hle : j + 1 ≤ bOf e i := by
          by_contra hc
          exact h ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; omega⟩
        unfold gE
        rw [lpp_boundary _ _ _ _ _ _ hle, add_zero]
  intro i
  induction i with
  | zero =>
    intro _ j _
    simp [gE_left]
  | succ i ih =>
    intro hi j
    induction j with
    | zero => intro _; simp [gE_bottom]
    | succ j ihj =>
      intro hj
      have him : i < m := hi
      have hjn : j < n := hj
      by_cases hint : bOf e i ≤ j
      swap
      · have hle : j + 1 ≤ bOf e i := by omega
        have z : ∀ w : LWeights m n, gE m e w (i + 1) (j + 1) = 0 := fun w => by
          unfold gE
          rw [lpp_boundary _ _ _ _ _ _ hle, add_zero]
        have nc : ¬ (i + 1 ≠ 0 ∧ j + 1 ≠ 0 ∧ bOf e (i + 1 - 1) < j + 1) := by
          rintro ⟨_, _, h⟩
          rw [Nat.add_sub_cancel] at h
          omega
        rw [ite_eq_right nc, z, z]
        simp
      have hI : i + 1 ≠ 0 ∧ j + 1 ≠ 0 ∧ bOf e (i + 1 - 1) < j + 1 := by
        rw [Nat.add_sub_cancel]
        omega
      rw [ite_eq_left hI]
      obtain ⟨p0, p1⟩ := ih him.le (j + 1) hj
      obtain ⟨q0, q1⟩ := ihj (by omega)
      set c : Fin m × Fin n := (⟨i, him⟩, ⟨j, hjn⟩) with hc
      have hw : ∀ w : LWeights m n, wext w i j = w c := fun w => by
        unfold wext
        rw [dif_pos (And.intro him hjn)]
      have hej : e ⟨j, hjn⟩ ≤ i := (bOf_le_iff he.1 i ⟨j, hjn⟩).1 hint
      have hP : (i ≠ 0 ∧ j + 1 ≠ 0 ∧ bOf e (i - 1) < j + 1) ↔ e ⟨j, hjn⟩ < i := by
        constructor
        · rintro ⟨hi0, _, h⟩
          have := (bOf_le_iff he.1 (i - 1) ⟨j, hjn⟩).1 (Nat.lt_succ_iff.1 h)
          omega
        · intro h
          refine ⟨by omega, by omega, Nat.lt_succ_iff.2 ?_⟩
          exact (bOf_le_iff he.1 (i - 1) ⟨j, hjn⟩).2 (by omega)
      have hQ : (i + 1 ≠ 0 ∧ j ≠ 0 ∧ bOf e (i + 1 - 1) < j)
          ↔ ∃ h : j ≠ 0, e ⟨j - 1, by omega⟩ ≤ i := by
        rw [Nat.add_sub_cancel]
        constructor
        · rintro ⟨_, hj0, h⟩
          exact ⟨hj0, (bOf_le_iff he.1 i ⟨j - 1, by omega⟩).1 (by simp only; omega)⟩
        · rintro ⟨hj0, h⟩
          have := (bOf_le_iff he.1 i ⟨j - 1, by omega⟩).2 h
          simp only at this
          exact ⟨by omega, hj0, by omega⟩
      have hcorner : IsCorner e c ↔ ¬ (e ⟨j, hjn⟩ < i)
          ∧ ¬ ∃ h : j ≠ 0, e ⟨j - 1, by omega⟩ ≤ i := by
        unfold IsCorner corners
        simp only [hc, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩
          refine ⟨by omega, ?_⟩
          rintro ⟨hj0, h⟩
          have := h2 ⟨j - 1, by omega⟩ (Fin.mk_lt_mk.2 (by omega))
          omega
        · rintro ⟨h1', h2'⟩
          have heq : i = e ⟨j, hjn⟩ := by omega
          refine ⟨⟨by omega, fun k hk => ?_⟩, heq⟩
          have hk' : (k : ℕ) < j := hk
          have hj0 : j ≠ 0 := by omega
          have h3 : i < e ⟨j - 1, by omega⟩ := by
            by_contra h
            exact h2' ⟨hj0, not_lt.1 h⟩
          have : e ⟨j - 1, by omega⟩ ≤ e k := he.1 (Fin.le_def.2 (by simp only; omega))
          omega
      rw [gE_interior _ _ _ _ hint, gE_interior _ _ _ _ hint, hw, hw]
      refine ⟨add_nonneg (le_max_of_le_left p0) (h0 c), ?_⟩
      rw [p1, q1, h1 c]
      simp only [hP, hQ, hcorner]
      by_cases hA : e ⟨j, hjn⟩ < i
      · have hnc : ¬ (¬ e ⟨j, hjn⟩ < i
            ∧ ¬ ∃ h : j ≠ 0, e ⟨j - 1, by omega⟩ ≤ i) := fun h => h.1 hA
        rw [ite_eq_left hA, ite_eq_right hnc, add_zero]
        by_cases hB : ∃ h : j ≠ 0, e ⟨j - 1, by omega⟩ ≤ i
        · rw [ite_eq_left hB, max_add_add_right]; ring
        · rw [ite_eq_right hB, add_zero]
          have z : gE m e ω' (i + 1) j = 0 := hbdy _ _ (fun h => hB (hQ.1 h)) _
          rw [z, max_eq_left p0, max_eq_left (add_nonneg p0 hs)]; ring
      · rw [ite_eq_right hA, add_zero]
        have zP : gE m e ω' i (j + 1) = 0 := hbdy _ _ (fun h => hA (hP.1 h)) _
        by_cases hB : ∃ h : j ≠ 0, e ⟨j - 1, by omega⟩ ≤ i
        · rw [ite_eq_left hB, ite_eq_right (fun h => h.2 hB), add_zero, zP,
            max_eq_right q0, max_eq_right (add_nonneg q0 hs)]; ring
        · have zQ : gE m e ω' (i + 1) j = 0 := hbdy _ _ (fun h => hB (hQ.1 h)) _
          rw [ite_eq_right hB, add_zero, ite_eq_left (And.intro hA hB), zP, zQ]; ring

theorem bOf_advance {e : Fin n → ℕ} (he : Valid m e) {j : Fin n} (hj : j ∈ corners m e)
    (i : ℕ) : bOf (advance e j) i = if i = e j then bOf e i + 1 else bOf e i := by
  simp only [corners, mem_filter, mem_univ, true_and] at hj
  unfold bOf advance
  split_ifs with hi
  · have hnot : j ∉ univ.filter fun k => i < e k := by
      simp [hi]
    rw [← card_insert_of_notMem hnot]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rcases eq_or_ne k j with rfl | hk
    · simp [hi]
    · simp [Function.update_of_ne hk, hk]
  · congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hk]

theorem gE_advance {e : Fin n → ℕ} (he : Valid m e) {j : Fin n} (hj : j ∈ corners m e)
    (hm : e j < m) {ω : LWeights m n} (h0 : ω (⟨e j, hm⟩, j) = 0) :
    ∀ i k, gE m e ω i k = gE m (advance e j) ω i k := by
  have hcj : bOf e (e j) = j := by
    refine le_antisymm ((bOf_le_iff he.1 _ _).2 le_rfl) ?_
    simp only [corners, mem_filter, mem_univ, true_and] at hj
    have hsub : Iio j ⊆ univ.filter fun k => e j < e k := by
      intro k hk
      simpa using hj.2 k (mem_Iio.1 hk)
    have := card_le_card hsub
    rwa [Fin.card_Iio] at this
  have hb := bOf_advance he hj
  intro i
  induction i with
  | zero => intro k; simp [gE_left]
  | succ i ih =>
    intro k
    induction k with
    | zero => simp [gE_bottom]
    | succ k ihk =>
      by_cases hint : bOf e i ≤ k
      · by_cases hint' : bOf (advance e j) i ≤ k
        · rw [gE_interior _ _ _ _ hint, gE_interior _ _ _ _ hint', ih, ihk]
        · rw [hb] at hint'
          split_ifs at hint' with hi
          swap
          · exact absurd hint hint'
          have hk : k = j := by rw [hi, hcj] at hint hint'; omega
          have z1 : gE m e ω i (k + 1) = 0 := by
            cases i with
            | zero => exact gE_left _ _ _
            | succ i' =>
              have hle : k + 1 ≤ bOf e i' := by
                by_contra h
                have := (bOf_le_iff he.1 i' j).1 (by omega)
                omega
              unfold gE
              rw [lpp_boundary _ _ _ _ _ _ hle, add_zero]
          have z2 : gE m e ω (i + 1) k = 0 := by
            unfold gE
            rw [lpp_boundary _ _ _ _ _ _ (by rw [hi, hcj]; omega), add_zero]
          have hw : wext ω i k = 0 := by
            unfold wext
            rw [dif_pos (And.intro (hi ▸ hm) (hk ▸ j.isLt))]
            rw [← h0]
            congr 1
            exact Prod.ext (Fin.ext hi) (Fin.ext hk)
          have z3 : gE m (advance e j) ω (i + 1) (k + 1) = 0 := by
            unfold gE
            rw [lpp_boundary _ _ _ _ _ _ (by rw [hb, ite_eq_left hi, hi, hcj]; omega), add_zero]
          rw [gE_interior _ _ _ _ hint, z1, z2, hw, z3]
          simp
      · have hint' : ¬ bOf (advance e j) i ≤ k := by
          rw [hb]
          split_ifs <;> omega
        have z : ∀ f : Fin n → ℕ, ¬ bOf f i ≤ k → gE m f ω (i + 1) (k + 1) = 0 := by
          intro f hf
          unfold gE
          rw [lpp_boundary _ _ _ _ _ _ (by omega), add_zero]
        rw [z _ hint, z _ hint']

/-! ### The law -/

theorem gE_congr {f : Fin n → ℕ} (hf : Antitone f) {ω ω' : LWeights m n}
    (h : ∀ c : Fin m × Fin n, f c.2 ≤ c.1 → ω c = ω' c) :
    ∀ i ≤ m, ∀ k ≤ n, gE m f ω i k = gE m f ω' i k := by
  intro i
  induction i with
  | zero => intro _ k _; simp [gE_left]
  | succ i ih =>
    intro hi k
    induction k with
    | zero => intro _; simp [gE_bottom]
    | succ k ihk =>
      intro hk
      by_cases hint : bOf f i ≤ k
      · rw [gE_interior _ _ _ _ hint, gE_interior _ _ _ _ hint,
          ih (by omega) (k + 1) hk, ihk (by omega)]
        have him : i < m := hi
        have hkn : k < n := hk
        have hc : f ⟨k, hkn⟩ ≤ i := (bOf_le_iff hf i ⟨k, hkn⟩).1 hint
        unfold wext
        rw [dif_pos (And.intro him hkn), dif_pos (And.intro him hkn),
          h (⟨i, him⟩, ⟨k, hkn⟩) hc]
      · have hle : k + 1 ≤ bOf f i := by omega
        unfold gE
        rw [lpp_boundary _ _ _ _ _ _ hle, lpp_boundary _ _ _ _ _ _ hle]

theorem lintegral_exp_tail {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (Set.Ioi s).indicator g x ∂expMeasure 1
      = ENNReal.ofReal (Real.exp (-s)) * ∫⁻ x, g (x + s) ∂expMeasure 1 := by
  have hgs : Measurable fun x => g (x + s) := hg.comp (measurable_id.add_const s)
  rw [lintegral_expMeasure 1 (hg.indicator measurableSet_Ioi), lintegral_expMeasure 1 hgs,
    ← lintegral_const_mul _ (f := fun x => exponentialPDF 1 x * g (x + s))
      ((measurable_exponentialPDF' 1).mul hgs),
    ← lintegral_add_left_eq_self
      (fun x => exponentialPDF 1 x * (Set.Ioi s).indicator g x) s]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have : s + x ∉ Set.Ioi s := by simp only [Set.mem_Ioi]; linarith
    rw [Set.indicator_of_notMem this, exponentialPDF_of_neg h]
    simp
  · have : s + x ∈ Set.Ioi s := by simp only [Set.mem_Ioi]; linarith
    rw [Set.indicator_of_mem this, exponentialPDF_of_nonneg (by linarith : 0 ≤ s + x),
      exponentialPDF_of_nonneg h.le, add_comm s x, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [one_mul, one_mul, one_mul, ← Real.exp_add]
    congr 1
    ring

/-- The weights with `s` added on the cells of `S`. -/
def shiftW (ω : LWeights m n) (S : Finset (Fin m × Fin n)) (s : ℝ) : LWeights m n :=
  fun a => if a ∈ S then ω a + s else ω a

theorem measurable_shiftW (S : Finset (Fin m × Fin n)) (s : ℝ) :
    Measurable fun ω : LWeights m n => shiftW ω S s := by
  refine Measurable.of_eval fun a => ?_
  unfold shiftW
  split_ifs
  · exact (measurable_pi_apply a).add measurable_const
  · exact measurable_pi_apply a

/-- The weights of the cells of `S` are all larger than `s`. -/
def above (S : Finset (Fin m × Fin n)) (s : ℝ) : Set (LWeights m n) :=
  {ω | ∀ a ∈ S, s < ω a}

theorem measurableSet_above (S : Finset (Fin m × Fin n)) (s : ℝ) :
    MeasurableSet (above S s) := by
  have : above S s = ⋂ a ∈ S, {ω | s < ω a} := by ext; simp [above]
  rw [this]
  exact S.measurableSet_biInter fun a _ =>
    measurableSet_lt measurable_const (measurable_pi_apply a)

theorem isProbabilityMeasure_weightLaw (m n : ℕ) : IsProbabilityMeasure (weightLaw m n) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold weightLaw; infer_instance

theorem lintegral_weight_update (c : Fin m × Fin n) {f : LWeights m n → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂weightLaw m n
      = ∫⁻ ω, ∫⁻ y, f (Function.update ω c y) ∂expMeasure 1 ∂weightLaw m n := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact lintegral_update_pi (fun _ : Fin m × Fin n => expMeasure 1) c hf

theorem measurable_update_weight (c : Fin m × Fin n) :
    Measurable fun q : LWeights m n × ℝ => Function.update q.1 c q.2 :=
  measurable_update'

/-- **Memorylessness** for several weights. -/
theorem lintegral_above {s : ℝ} (hs : 0 ≤ s) (S : Finset (Fin m × Fin n))
    {g : LWeights m n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (above S s).indicator g ω ∂weightLaw m n
      = ENNReal.ofReal (Real.exp (-s)) ^ S.card
        * ∫⁻ ω, g (shiftW ω S s) ∂weightLaw m n := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h2 := isProbabilityMeasure_weightLaw m n
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have e : above (∅ : Finset (Fin m × Fin n)) s = Set.univ := by ext; simp [above]
    have e' : ∀ ω : LWeights m n, shiftW ω ∅ s = ω := fun ω => by
      funext a; simp [shiftW]
    simp [e, e']
  | insert a S ha ih =>
    set q := ENNReal.ofReal (Real.exp (-s)) with hq
    have hU := measurable_update_weight (m := m) (n := n) a
    have hmem : ∀ (ω : LWeights m n) y, Function.update ω a y ∈ above (insert a S) s
        ↔ s < y ∧ ω ∈ above S s := by
      intro ω y
      have hb : ∀ b ∈ S, Function.update ω a y b = ω b := fun b hb =>
        Function.update_of_ne (fun h => ha (by rwa [h] at hb)) _ _
      simp only [above, Set.mem_ofPred_eq, forall_mem_insert, Function.update_self]
      exact and_congr_right fun _ => forall₂_congr fun b hb' => by rw [hb b hb']
    have hin : ∀ ω : LWeights m n,
        ∫⁻ y, (above (insert a S) s).indicator g (Function.update ω a y) ∂expMeasure 1
          = (above S s).indicator
              (fun ω => q * ∫⁻ y, g (Function.update ω a (y + s)) ∂expMeasure 1) ω := by
      intro ω
      have hgy : Measurable fun y => g (Function.update ω a y) :=
        hg.comp (hU.comp (measurable_const.prodMk measurable_id))
      by_cases hω : ω ∈ above S s
      · rw [Set.indicator_of_mem hω, hq, ← lintegral_exp_tail hs hgy]
        refine lintegral_congr fun y => ?_
        by_cases hy : s < y
        · rw [Set.indicator_of_mem ((hmem ω y).2 ⟨hy, hω⟩),
            Set.indicator_of_mem (Set.mem_Ioi.2 hy)]
        · rw [Set.indicator_of_notMem (fun h => hy ((hmem ω y).1 h).1),
            Set.indicator_of_notMem (fun h => hy (Set.mem_Ioi.1 h))]
      · rw [Set.indicator_of_notMem hω]
        have : ∀ y, (above (insert a S) s).indicator g (Function.update ω a y) = 0 :=
          fun y => Set.indicator_of_notMem (fun h => hω ((hmem ω y).1 h).2) _
        simp [this]
    have hK : Measurable fun p : LWeights m n × ℝ => g (Function.update p.1 a (p.2 + s)) :=
      hg.comp (hU.comp (measurable_fst.prodMk (measurable_snd.add_const s)))
    have hK' := hK.lintegral_prod_right' (ν := expMeasure 1)
    rw [lintegral_weight_update a (hg.indicator (measurableSet_above _ _))]
    simp only [hin]
    rw [ih (hK'.const_mul q), card_insert_of_notMem ha, pow_succ, mul_assoc]
    congr 1
    have hsh : Measurable fun p : LWeights m n × ℝ =>
        g (Function.update (shiftW p.1 S s) a (p.2 + s)) :=
      hg.comp (hU.comp (((measurable_shiftW S s).comp measurable_fst).prodMk
        (measurable_snd.add_const s)))
    rw [lintegral_const_mul _ (f := fun ω => ∫⁻ y,
      g (Function.update (shiftW ω S s) a (y + s)) ∂expMeasure 1)
      (hsh.lintegral_prod_right' (ν := expMeasure 1))]
    congr 1
    have hg' : Measurable fun ω => g (shiftW ω (insert a S) s) :=
      hg.comp (measurable_shiftW _ _)
    rw [lintegral_weight_update a hg']
    refine lintegral_congr fun ω => lintegral_congr fun y => congrArg g ?_
    funext b
    unfold shiftW
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Function.update_of_ne hb, hb]

theorem ae_nonneg_weight : ∀ᵐ ω ∂weightLaw m n, ∀ a, 0 ≤ ω a := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ae_all_iff.2 fun a => ?_
  have h := measurePreserving_eval (fun _ : Fin m × Fin n => expMeasure 1) a
  exact h.quasiMeasurePreserving.ae (ae_nonneg_expMeasure 1)

theorem ae_ne_weight {a c : Fin m × Fin n} (hac : a ≠ c) :
    ∀ᵐ ω ∂weightLaw m n, ω a ≠ ω c := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hs : MeasurableSet {ω : LWeights m n | ω a = ω c} :=
    measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply c)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← lintegral_indicator_one hs,
    lintegral_weight_update a (measurable_one.indicator hs)]
  have : ∀ ω : LWeights m n, ∫⁻ y, ({ω : LWeights m n | ω a = ω c}.indicator 1)
      (Function.update ω a y) ∂expMeasure 1 = 0 := by
    intro ω
    have e : ∀ y, ({ω : LWeights m n | ω a = ω c}.indicator (1 : LWeights m n → ℝ≥0∞))
        (Function.update ω a y) = ({ω c} : Set ℝ).indicator 1 y := by
      intro y
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.update_self,
        Function.update_of_ne hac.symm, Set.mem_singleton_iff, Pi.one_apply]
    simp only [e]
    rw [lintegral_indicator_one (measurableSet_singleton _), expMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  simp only [this, lintegral_zero]

theorem measurable_gE (e : Fin n → ℕ) (i k : ℕ) :
    Measurable fun ω : LWeights m n => gE m e ω i k := by
  have hw : ∀ a c, Measurable fun ω : LWeights m n => wext ω a c := by
    intro a c
    unfold wext
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  induction i generalizing k with
  | zero => simp only [gE_left]; exact measurable_const
  | succ i ih =>
    induction k with
    | zero => simp only [gE_bottom]; exact measurable_const
    | succ k ihk =>
      by_cases h : bOf e i ≤ k
      · simp only [gE_interior _ _ _ _ h]
        exact ((ih (k + 1)).max ihk).add (hw i k)
      · have hle : k + 1 ≤ bOf e i := by omega
        unfold gE
        simp only [lpp_boundary _ _ _ _ _ _ hle]
        exact measurable_const

theorem gE_eq_zero_of_done {e : Fin n → ℕ} (h : ∀ j, e j = m) (ω : LWeights m n) :
    gE m e ω m n = 0 := by
  cases m with
  | zero => exact gE_left _ _ _
  | succ m =>
    have hb : n ≤ bOf e m := by
      have : (univ.filter fun j => m < e j) = univ := by
        refine filter_true_of_mem fun j _ => ?_
        rw [h j]; omega
      unfold bOf
      rw [this, card_univ, Fintype.card_fin]
    unfold gE
    rw [lpp_boundary _ _ _ _ _ _ hb, add_zero]

theorem exists_corner {e : Fin n → ℕ} (he : Valid m e) (h : ¬ ∀ j, e j = m) :
    (cornerCells m e).Nonempty := by
  have hne : (univ.filter fun j => e j < m).Nonempty := by
    simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (he.2 j) hj⟩⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ id hne
  have hjm : e j < m := (mem_filter.1 hj).2
  refine ⟨(⟨e j, hjm⟩, j), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
  refine mem_filter.2 ⟨mem_univ _, hjm, fun k hk => ?_⟩
  have hk' : ¬ e k < m := fun hc =>
    absurd (hmin k (mem_filter.2 ⟨mem_univ _, hc⟩)) (not_le.2 hk)
  have := he.2 k
  show e j < e k
  omega

set_option maxHeartbeats 1600000 in
/-- **The first cell**: the law of the last passage value from the laws after one corner. -/
theorem lintegral_gE {e : Fin n → ℕ} (he : Valid m e) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hA : (cornerCells m e).Nonempty) :
    ∫⁻ ω, φ (gE m e ω m n) ∂weightLaw m n
      = ∑ c ∈ cornerCells m e, ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((cornerCells m e).card * s)))
            * ∫⁻ ω, φ (s + gE m (advance e c.2) ω m n) ∂weightLaw m n := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h2 := isProbabilityMeasure_weightLaw m n
  set C := cornerCells m e with hC
  set G : LWeights m n → ℝ≥0∞ := fun ω => φ (gE m e ω m n) with hG
  have hGm : Measurable G := hφ.comp (measurable_gE e m n)
  set B : Fin m × Fin n → Set (LWeights m n) :=
    fun c => {ω | ∀ a ∈ C.erase c, ω c < ω a} with hB
  have hBm : ∀ c, MeasurableSet (B c) := by
    intro c
    have : B c = ⋂ a ∈ C.erase c, {ω | ω c < ω a} := by ext; simp [hB]
    rw [this]
    exact (C.erase c).measurableSet_biInter fun a _ =>
      measurableSet_lt (measurable_pi_apply c) (measurable_pi_apply a)
  have hsplit : ∫⁻ ω, G ω ∂weightLaw m n
      = ∑ c ∈ C, ∫⁻ ω, (B c).indicator G ω ∂weightLaw m n := by
    rw [← lintegral_finsetSum _ fun c _ => hGm.indicator (hBm c)]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ ω ∂weightLaw m n, ∀ a ∈ C, ∀ c ∈ C, a ≠ c → ω a ≠ ω c := by
      refine (ae_ball_iff C.countable_toSet).2 fun a _ => ?_
      refine (ae_ball_iff C.countable_toSet).2 fun c _ => ?_
      by_cases h : a = c
      · exact ae_of_all _ fun ω hh => absurd h hh
      · filter_upwards [ae_ne_weight h] with ω hω _
        exact hω
    filter_upwards [hne] with ω hω
    obtain ⟨c, hc, hmin⟩ := exists_min_image C (fun a => ω a) hA
    have hcB : ω ∈ B c := fun a ha =>
      lt_of_le_of_ne (hmin a (mem_of_mem_erase ha))
        (hω c hc a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm)
    rw [sum_eq_single_of_mem c hc, Set.indicator_of_mem hcB]
    intro d hd hdc
    refine Set.indicator_of_notMem (fun h => ?_) _
    have := h c (mem_erase.2 ⟨hdc.symm, hc⟩)
    exact absurd (hmin d hd) (not_le.2 this)
  rw [hsplit]
  refine sum_congr rfl fun c hc => ?_
  have hcc : IsCorner e c := (mem_filter.1 hc).2
  have hcj := hcc.1
  have hej : e c.2 < m := (mem_filter.1 hcj).2.1
  have hU := measurable_update_weight (m := m) (n := n) c
  have hcard : (C.erase c).card + 1 = C.card := card_erase_add_one hc
  have hmem : ∀ (ω : LWeights m n) y, Function.update ω c y ∈ B c
      ↔ ω ∈ above (C.erase c) y := by
    intro ω y
    simp only [hB, above, Set.mem_ofPred_eq, Function.update_self]
    exact forall₂_congr fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
  rw [lintegral_weight_update c (hGm.indicator (hBm c))]
  have hj : Measurable fun p : LWeights m n × ℝ =>
      (B c).indicator G (Function.update p.1 c p.2) :=
    (hGm.indicator (hBm c)).comp hU
  rw [lintegral_lintegral_swap hj.aemeasurable]
  set F : ℝ → ℝ≥0∞ :=
    fun s => ∫⁻ ω, φ (s + gE m (advance e c.2) ω m n) ∂weightLaw m n with hF
  have hFm : Measurable F := by
    have : Measurable fun p : ℝ × LWeights m n => φ (p.1 + gE m (advance e c.2) p.2 m n) :=
      hφ.comp (measurable_fst.add ((measurable_gE _ m n).comp measurable_snd))
    exact this.lintegral_prod_right'
  have key : ∀ y, 0 ≤ y →
      ∫⁻ ω, (B c).indicator G (Function.update ω c y) ∂weightLaw m n
        = ENNReal.ofReal (Real.exp (-y)) ^ (C.erase c).card * F y := by
    intro y hy
    have hGy : Measurable fun ω => G (Function.update ω c y) :=
      hGm.comp (hU.comp (measurable_id.prodMk measurable_const))
    have e1 : ∀ ω, (B c).indicator G (Function.update ω c y)
        = (above (C.erase c) y).indicator (fun ω => G (Function.update ω c y)) ω := by
      intro ω
      by_cases h : ω ∈ above (C.erase c) y
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem ω y).2 h)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun hc' => h ((hmem ω y).1 hc'))]
    simp only [e1]
    rw [lintegral_above hy _ hGy]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_weight] with ω hω
    set ω' := Function.update ω c 0 with hω'
    have h0 : ∀ a, 0 ≤ ω' a := by
      intro a
      rcases eq_or_ne a c with rfl | h
      · simp [hω']
      · rw [hω', Function.update_of_ne h]; exact hω a
    have hsum : ∀ a, Function.update (shiftW ω (C.erase c) y) c y a
        = ω' a + if IsCorner e a then y else 0 := by
      intro a
      rcases eq_or_ne a c with rfl | h
      · rw [Function.update_self, hω', Function.update_self, ite_eq_left hcc, zero_add]
      · rw [Function.update_of_ne h, hω', Function.update_of_ne h]
        unfold shiftW
        by_cases ha : IsCorner e a
        · have hm : a ∈ C.erase c := mem_erase.2 ⟨h, mem_filter.2 ⟨mem_univ _, ha⟩⟩
          rw [ite_eq_left hm, ite_eq_left ha]
        · have hm : a ∉ C.erase c := fun h' => ha (mem_filter.1 (mem_of_mem_erase h')).2
          rw [ite_eq_right hm, ite_eq_right ha, add_zero]
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by have := c.2.isLt; omega
    have hb : bOf e (m - 1) < n :=
      lt_of_le_of_lt ((bOf_le_iff he.1 (m - 1) c.2).2 (by omega)) c.2.isLt
    have hs := (gE_shift he hy h0 hsum m le_rfl n le_rfl).2
    rw [ite_eq_left (And.intro hm0 (And.intro hn0 hb))] at hs
    have hz : ω' (⟨e c.2, hej⟩, c.2) = 0 := by
      have e2 : ((⟨e c.2, hej⟩ : Fin m), c.2) = c :=
        Prod.ext (Fin.ext hcc.2.symm) rfl
      rw [e2, hω', Function.update_self]
    have hadv := gE_advance he hcj hej hz m n
    have hcon : gE m (advance e c.2) ω' m n = gE m (advance e c.2) ω m n := by
      refine gE_congr (valid_advance he hcj).1 (fun a ha => ?_) m le_rfl n le_rfl
      refine Function.update_of_ne (fun h => ?_) _ _
      subst h
      unfold advance at ha
      rw [Function.update_self] at ha
      have := hcc.2
      omega
    simp only [hG]
    rw [hs, hadv, hcon, add_comm]
  have hpdf : ∫⁻ y, ∫⁻ ω, (B c).indicator G (Function.update ω c y) ∂weightLaw m n
        ∂expMeasure 1
      = ∫⁻ y, ENNReal.ofReal (Real.exp (-y)) ^ (C.erase c).card * F y ∂expMeasure 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_expMeasure 1] with y hy
    exact key y hy
  have hint : Measurable fun y => ENNReal.ofReal (Real.exp (-y)) ^ (C.erase c).card * F y := by
    fun_prop
  rw [hpdf, lintegral_expMeasure 1 hint, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy
  rcases lt_or_gt_of_ne hy with h | h
  · rw [exponentialPDF_of_neg h,
      Set.indicator_of_notMem (fun hh => absurd (Set.mem_Ioi.1 hh) (not_lt.2 h.le))]
    simp
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), exponentialPDF_of_nonneg h.le,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [one_mul, one_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← hcard]
    congr 1
    push_cast
    ring

end FiniteRangeExclusion.Tasep
