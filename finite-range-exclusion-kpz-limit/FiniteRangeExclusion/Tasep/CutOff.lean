/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.FarBound
public import FiniteRangeExclusion.Tasep.TasepLPP

/-!
# Cutting off the far part of the data

The probability that the last passage value is larger than `t` changes little when the rows
below `J` are removed, if the paths from the far blocks of the boundary are unlikely to be
longer than `t`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Tasep

theorem lppB_congr (b : ℕ → ℕ) {β β' ω ω' : ℕ → ℕ → ℝ} {i₀ j₀ : ℕ}
    (hβ : ∀ i j, i ≤ i₀ → j ≤ j₀ → β i j = β' i j)
    (hω : ∀ i j, i < i₀ → j < j₀ → ω i j = ω' i j) :
    ∀ i j, i ≤ i₀ → j ≤ j₀ → lppB b β ω i j = lppB b β' ω' i j := by
  intro i
  induction i with
  | zero =>
    intro j hi hj
    rw [lppB_zero, lppB_zero, hβ 0 j hi hj]
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      intro hi hj
      rw [lppB_bottom, lppB_bottom, hβ _ _ hi hj]
    | succ j ihj =>
      intro hi hj
      by_cases h : b i ≤ j
      · rw [lppB_interior _ _ _ _ _ h, lppB_interior _ _ _ _ _ h,
          ih (j + 1) (by omega) hj, ihj hi (by omega), hω i j (by omega) (by omega)]
      · rw [lppB_boundary _ _ _ _ _ (by omega), lppB_boundary _ _ _ _ _ (by omega),
          hβ _ _ hi hj]

theorem lppB_zero_le_sum (b : ℕ → ℕ) {ω : ℕ → ℕ → ℝ} (hω : ∀ i j, 0 ≤ ω i j) :
    ∀ i j, lppB b (fun _ _ => 0) ω i j ≤ ∑ a ∈ range i, ∑ c ∈ range j, ω a c := by
  have hs : ∀ i j, 0 ≤ ∑ a ∈ range i, ∑ c ∈ range j, ω a c := fun i j =>
    sum_nonneg fun a _ => sum_nonneg fun c _ => hω a c
  intro i
  induction i with
  | zero =>
    intro j
    rw [lppB_zero]
    exact hs _ _
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      rw [lppB_bottom]
      exact hs _ _
    | succ j ihj =>
      by_cases h : b i ≤ j
      · rw [lppB_interior _ _ _ _ _ h]
        have e : ∑ a ∈ range (i + 1), ∑ c ∈ range (j + 1), ω a c
            = (∑ a ∈ range i, ∑ c ∈ range (j + 1), ω a c)
              + ((∑ c ∈ range j, ω i c) + ω i j) := by
          rw [sum_range_succ, sum_range_succ (fun c => ω i c)]
        have e' : ∑ a ∈ range (i + 1), ∑ c ∈ range j, ω a c
            = (∑ a ∈ range i, ∑ c ∈ range j, ω a c) + ∑ c ∈ range j, ω i c :=
          sum_range_succ _ _
        have mono : ∑ a ∈ range i, ∑ c ∈ range j, ω a c
            ≤ ∑ a ∈ range i, ∑ c ∈ range (j + 1), ω a c := by
          refine sum_le_sum fun a _ => ?_
          rw [sum_range_succ]
          exact le_add_of_nonneg_right (hω _ _)
        have h0 : 0 ≤ ∑ c ∈ range j, ω i c := sum_nonneg fun c _ => hω _ _
        have hP : lppB b (fun _ _ => 0) ω i (j + 1) + ω i j
            ≤ ∑ a ∈ range (i + 1), ∑ c ∈ range (j + 1), ω a c := by
          have := ih (j + 1)
          rw [e]
          linarith
        have hQ : lppB b (fun _ _ => 0) ω (i + 1) j + ω i j
            ≤ ∑ a ∈ range (i + 1), ∑ c ∈ range (j + 1), ω a c := by
          rw [e]
          rw [e'] at ihj
          linarith
        rw [← max_add_add_right]
        exact max_le hP hQ
      · rw [lppB_boundary _ _ _ _ _ (by omega)]
        exact hs _ _

theorem lppB_zero_nonneg {b : ℕ → ℕ} {ω : ℕ → ℕ → ℝ} (hω : ∀ i j, 0 ≤ ω i j) :
    ∀ i j, 0 ≤ lppB b (fun _ _ => 0) ω i j := by
  intro i
  induction i with
  | zero => intro j; rw [lppB_zero]
  | succ i ih =>
    intro j
    induction j with
    | zero => rw [lppB_bottom]
    | succ j ihj =>
      by_cases h : b i ≤ j
      · rw [lppB_interior _ _ _ _ _ h]
        exact add_nonneg (ihj.trans (le_max_right _ _)) (hω _ _)
      · rw [lppB_boundary _ _ _ _ _ (by omega)]

/-- Removing the rows below `J` does not increase the last passage value. -/
theorem lppB_cut_le (b : ℕ → ℕ) {ω : ℕ → ℕ → ℝ} (hω : ∀ i j, 0 ≤ ω i j) (J : ℕ) :
    ∀ i j, lppB (fun k => b k - J) (fun _ _ => 0) (fun a c => ω a (c + J)) i j
      ≤ lppB b (fun _ _ => 0) ω i (j + J) := by
  intro i
  induction i with
  | zero => intro j; rw [lppB_zero, lppB_zero]
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      rw [lppB_bottom]
      exact lppB_zero_nonneg hω _ _
    | succ j ihj =>
      by_cases h : b i - J ≤ j
      · have h' : b i ≤ j + J := by omega
        rw [lppB_interior (fun k => b k - J) _ _ _ _ h,
          show j + 1 + J = j + J + 1 by omega, lppB_interior _ _ _ _ _ h']
        have a := ih (j + 1)
        rw [show j + 1 + J = j + J + 1 by omega] at a
        exact add_le_add (max_le_max a ihj) le_rfl
      · rw [lppB_boundary (fun k => b k - J) _ _ _ _ (by omega)]
        exact lppB_zero_nonneg hω _ _

theorem lppB_le_finset {κ : Type*} {b : ℕ → ℕ} (hb : Antitone b) (S : Finset κ)
    {β β₀ : ℕ → ℕ → ℝ} {βs : κ → ℕ → ℕ → ℝ} {ω : ℕ → ℕ → ℝ} {t : ℝ}
    (h : ∀ i j, OnPath b i j → β i j ≤ β₀ i j ∨ ∃ k ∈ S, β i j ≤ βs k i j)
    {i j : ℕ} (hij : b i ≤ j) (ht : t < lppB b β ω i j) :
    t < lppB b β₀ ω i j ∨ ∃ k ∈ S, t < lppB b (βs k) ω i j := by
  classical
  induction S using Finset.induction_on generalizing β with
  | empty =>
    refine Or.inl (ht.trans_le (lppB_mono hb (fun i j hp => ?_) hij))
    rcases h i j hp with h | ⟨k, hk, _⟩
    · exact h
    · exact absurd hk (notMem_empty k)
  | insert a S ha ih =>
    set γ : ℕ → ℕ → ℝ := fun i j => if β i j ≤ βs a i j then β₀ i j else β i j with hγ
    have h1 : ∀ i j, OnPath b i j → β i j ≤ max (βs a i j) (γ i j) := by
      intro i j hp
      by_cases hc : β i j ≤ βs a i j
      · exact le_max_of_le_left hc
      · refine le_max_of_le_right (le_of_eq ?_)
        simp only [hγ, ite_eq_right hc]
    rcases lt_max_iff.1 (ht.trans_le (lppB_le_max hb h1 hij)) with h2 | h2
    · exact Or.inr ⟨a, mem_insert_self _ _, h2⟩
    have h3 : ∀ i j, OnPath b i j → γ i j ≤ β₀ i j ∨ ∃ k ∈ S, γ i j ≤ βs k i j := by
      intro i j hp
      by_cases hc : β i j ≤ βs a i j
      · simp only [hγ, ite_eq_left hc]
        exact Or.inl le_rfl
      · simp only [hγ, ite_eq_right hc]
        rcases h i j hp with h' | ⟨k, hk, h'⟩
        · exact Or.inl h'
        rcases mem_insert.1 hk with hka | hk
        · exact absurd (hka ▸ h') hc
        · exact Or.inr ⟨k, hk, h'⟩
    rcases ih h3 h2 with h | ⟨k, hk, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, mem_insert_of_mem hk, h⟩

theorem lppB_add_const (b : ℕ → ℕ) (β ω : ℕ → ℕ → ℝ) (c : ℝ) :
    ∀ i j, lppB b (fun i j => β i j + c) ω i j = lppB b β ω i j + c := by
  intro i
  induction i with
  | zero => intro j; rw [lppB_zero, lppB_zero]
  | succ i ih =>
    intro j
    induction j with
    | zero => rw [lppB_bottom, lppB_bottom]
    | succ j ihj =>
      by_cases h : b i ≤ j
      · rw [lppB_interior _ _ _ _ _ h, lppB_interior _ _ _ _ _ h, ih, ihj, max_add_add_right]
        ring
      · rw [lppB_boundary _ _ _ _ _ (by omega), lppB_boundary _ _ _ _ _ (by omega)]

theorem sum_wext_le {m n : ℕ} {ω : LWeights m n} (hω : ∀ a, 0 ≤ ω a) (b : ℕ → ℕ) (i j : ℕ) :
    lppB b (fun _ _ => 0) (wext ω) i j
      ≤ ∑ a ∈ range m, ∑ c ∈ range n, wext ω a c := by
  have hw' : ∀ i j, 0 ≤ wext ω i j := by
    intro i j
    unfold wext
    split_ifs
    · exact hω _
    · exact le_rfl
  have z1 : ∀ a, m ≤ a → ∀ c, wext ω a c = 0 := fun a ha c => by
    unfold wext
    rw [dif_neg (fun h => absurd h.1 (not_lt.2 ha))]
  have z2 : ∀ a c, n ≤ c → wext ω a c = 0 := fun a c hc => by
    unfold wext
    rw [dif_neg (fun h => absurd h.2 (not_lt.2 hc))]
  have le : ∀ (f : ℕ → ℝ) (k N : ℕ), (∀ a, 0 ≤ f a) → (∀ a, N ≤ a → f a = 0) →
      ∑ a ∈ range k, f a ≤ ∑ a ∈ range N, f a := by
    intro f k N h0 hz'
    calc ∑ a ∈ range k, f a ≤ ∑ a ∈ range (max k N), f a :=
          sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun a _ _ => h0 a
      _ = ∑ a ∈ range N, f a :=
          (sum_subset (range_mono (le_max_right _ _)) fun a _ ha =>
            hz' a (not_lt.1 fun h => ha (mem_range.2 h))).symm
  refine (lppB_zero_le_sum b hw' i j).trans ?_
  refine (sum_le_sum fun a _ => le _ j n (hw' a) (z2 a)).trans ?_
  exact le _ i m (fun a => sum_nonneg fun c _ => hw' a c)
    fun a ha => sum_eq_zero fun c _ => z1 a ha c

theorem ae_nonneg_pi {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin k => expMeasure r, ∀ i, 0 ≤ x i := by
  have h1 : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine ae_all_iff.2 fun a => ?_
  have h := measurePreserving_eval (fun _ : Fin k => expMeasure r) a
  exact h.quasiMeasurePreserving.ae (ae_nonneg_expMeasure r)

/-- Restricting the weights to a sub-rectangle preserves their law. -/
theorem measurePreserving_restrict_weights {m n m' n' : ℕ} (e : Fin m' × Fin n' → Fin m × Fin n)
    (he : Function.Injective e) :
    MeasurePreserving (fun (ω : LWeights m n) c => ω (e c)) (weightLaw m n)
      (weightLaw m' n') := by
  classical
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable fun (ω : LWeights m n) c => ω (e c) :=
    Measurable.of_eval fun c => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  conv_rhs => unfold weightLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  set s' : Fin m × Fin n → Set ℝ := fun d =>
    if h : ∃ c, e c = d then s h.choose else Set.univ with hs'
  have hs'e : ∀ c, s' (e c) = s c := by
    intro c
    have h : ∃ c', e c' = e c := ⟨c, rfl⟩
    simp only [hs', dif_pos h]
    rw [he h.choose_spec]
  have hpre : (fun (ω : LWeights m n) c => ω (e c)) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h d
      by_cases hd : ∃ c, e c = d
      · obtain ⟨c, rfl⟩ := hd
        rw [hs'e]
        exact h c
      · rw [hs']
        dsimp only
        rw [dif_neg hd]
        trivial
    · intro h c
      rw [← hs'e]
      exact h (e c)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre]
  unfold weightLaw
  rw [Measure.pi_pi]
  rw [← prod_subset (subset_univ (univ.image e)) (fun d _ hd => ?_)]
  · rw [prod_image he.injOn]
    exact prod_congr rfl fun c _ => by rw [hs'e]
  · have : ¬ ∃ c, e c = d := fun ⟨c, hc⟩ => hd (mem_image.2 ⟨c, mem_univ _, hc⟩)
    rw [hs']
    dsimp only
    rw [dif_neg this]
    exact measure_univ

theorem measurable_lppValue {m n : ℕ} (b : ℕ → ℕ) (i j : ℕ) :
    Measurable fun p : LWeights m n × LState m n => lppValue b p.2 p.1 i j := by
  have hA : ∀ k, Measurable fun p : LWeights m n × LState m n =>
      ∑ t ∈ range k, extZero p.2.1 t := by
    intro k
    refine Finset.measurable_sum _ fun t _ => ?_
    unfold extZero
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact measurable_const
  have hB : ∀ k, Measurable fun p : LWeights m n × LState m n =>
      ∑ t ∈ range k, extZero p.2.2 t := by
    intro k
    refine Finset.measurable_sum _ fun t _ => ?_
    unfold extZero
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    · exact measurable_const
  have hw : ∀ a c, Measurable fun p : LWeights m n × LState m n =>
      (if h : a < m ∧ c < n then p.1 (⟨a, h.1⟩, ⟨c, h.2⟩) else 0 : ℝ) := by
    intro a c
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_const
  unfold lppValue
  induction i generalizing j with
  | zero => simp only [lpp_zero]; exact (hA 0).add (hB j)
  | succ i ih =>
    induction j with
    | zero =>
      have e : ∀ (A B : ℕ → ℝ) (w : ℕ → ℕ → ℝ), lpp b A B w (i + 1) 0 = A (i + 1) + B 0 :=
        fun A B w => by rw [lpp]
      simp only [e]
      exact (hA _).add (hB _)
    | succ j ihj =>
      by_cases h : b i ≤ j
      · simp only [lpp_interior _ _ _ _ _ _ h]
        exact ((ih (j + 1)).max ihj).add (hw i j)
      · have hle : j + 1 ≤ b i := by omega
        simp only [lpp_boundary _ _ _ _ _ _ hle]
        exact (hA _).add (hB _)

set_option maxHeartbeats 6000000 in
/-- **One block of far paths**. The block consists of the vertices of the path strictly inside
the corner `(i₁, j₁)` with row at most `jh`. -/
theorem measure_block_le {m n : ℕ} {b : ℕ → ℕ} (hb : Antitone b) {i₁ j₁ jh : ℕ}
    (hi₁ : i₁ ≤ m) (hj₁ : j₁ ≤ n) {w z q x t : ℝ} (hz : 0 < z) (hzw : z < w) (hw : w < 1)
    {c₁ c₂ : ℝ}
    (hsize : ∀ i j, OnPath b i j → i ≤ m → j ≤ n → (j₁ = 0 ∨ j₁ < j) → j ≤ jh →
      (i₁ = 0 ∨ i₁ < i) ∧ q + 2 * x ≤ (i - i₁ : ℕ) * c₁ + (j - j₁ : ℕ) * c₂)
    (β : LWeights m n → ℕ → ℕ → ℝ) (M : LWeights m n → ℝ)
    (hM : ∀ ω : LWeights m n, (∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) + q ≤ M ω)
    (htq : 0 ≤ t + q)
    (hβ : ∀ ω i j, β ω i j
      = if i ≤ m ∧ j ≤ n ∧ (j₁ = 0 ∨ j₁ < j) ∧ j ≤ jh then 0 else -M ω)
    (hbn : ∀ i, b i ≤ n) :
    weightLaw m n {ω | t < lppB b (β ω) (wext ω) m n}
      ≤ ENNReal.ofReal (Real.exp (-((w - z) * (t + q)))
          * ((w / z) ^ (m - i₁) * ((1 - z) / (1 - w)) ^ (n - j₁)))
        + (Measure.pi fun _ : Fin (m - i₁) => expMeasure w)
            {s | ∃ k ≤ m - i₁, x ≤ ∑ t ∈ range k, (c₁ - extZero s t)}
        + (Measure.pi fun _ : Fin (n - j₁) => expMeasure (1 - z))
            {s | ∃ k ≤ n - j₁, x ≤ ∑ t ∈ range k, (c₂ - extZero s t)} := by
  have hw0 : 0 < w := hz.trans hzw
  have hz1 : 0 < 1 - z := by linarith
  have e1 : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw0
  have e2 : IsProbabilityMeasure (expMeasure (1 - z)) := isProbabilityMeasure_expMeasure hz1
  have e3 := isProbabilityMeasure_weightLaw m n
  set m' := m - i₁ with hm'
  set n' := n - j₁ with hn'
  set b' : ℕ → ℕ := fun k => b (k + i₁) - j₁ with hb'
  have hb'a : Antitone b' := fun a c h => Nat.sub_le_sub_right (hb (by omega)) _
  set ι : Fin m' × Fin n' → Fin m × Fin n := fun c =>
    (⟨c.1 + i₁, by have := c.1.isLt; omega⟩, ⟨c.2 + j₁, by have := c.2.isLt; omega⟩) with hι
  have hιi : Function.Injective ι := by
    intro a c h
    simp only [hι, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  set r : LWeights m n → LWeights m' n' := fun ω c => ω (ι c) with hr
  have hrp := measurePreserving_restrict_weights ι hιi
  set ν := stateLaw m' n' w (1 - z) with hν
  have hνP : IsProbabilityMeasure ν := by rw [hν]; unfold stateLaw; infer_instance
  set E : Set (LWeights m' n' × LState m' n') :=
    {p | t + q < lppValue b' p.2 p.1 m' n'} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_lppValue b' m' n')
  set f : LWeights m' n' → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' E) with hf
  have hfm : Measurable f := measurable_measure_prodMk_left hEm
  set D1 : Set (Fin m' → ℝ) := {s | ∃ k ≤ m', x ≤ ∑ t ∈ range k, (c₁ - extZero s t)}
  set D2 : Set (Fin n' → ℝ)
    := {s | ∃ k ≤ n', x ≤ ∑ t ∈ range k, (c₂ - extZero s t)}
  set c : ℝ≥0∞ := (Measure.pi fun _ : Fin m' => expMeasure w) D1
    + (Measure.pi fun _ : Fin n' => expMeasure (1 - z)) D2 with hc
  have hbad : ν ((D1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ D2)) ≤ c := by
    refine (measure_union_le _ _).trans (le_of_eq ?_)
    rw [hν, hc]
    unfold stateLaw
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  set Z : Set (LState m' n') := {s | ¬ ((∀ k, 0 ≤ s.1 k) ∧ ∀ k, 0 ≤ s.2 k)} with hZd
  have hZ : ν Z = 0 := by
    have : ∀ᵐ s ∂ν, (∀ k, 0 ≤ s.1 k) ∧ ∀ k, 0 ≤ s.2 k := by
      rw [hν]
      unfold stateLaw
      exact (Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_pi hw0 m')).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_pi hz1 n'))
    exact ae_iff.1 this
  have hbad' : ν (((D1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ D2)) ∪ Z) ≤ c := by
    refine (measure_union_le _ _).trans ?_
    rw [hZ, add_zero]
    exact hbad
  have hpt : ∀ᵐ ω ∂weightLaw m n, ω ∈ {ω | t < lppB b (β ω) (wext ω) m n}
      → 1 ≤ f (r ω) + c := by
    filter_upwards [ae_nonneg_weight] with ω hω ht
    have hw' : ∀ i j, 0 ≤ wext ω i j := by
      intro i j
      unfold wext
      split_ifs
      · exact hω _
      · exact le_rfl
    have hsub : Set.univ ⊆ Prod.mk (r ω) ⁻¹' E
        ∪ (((D1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ D2) : Set (LState m' n')) ∪ Z) := by
      intro s _
      by_cases hs : s ∈ ((D1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ D2 : Set (LState m' n'))) ∪ Z
      swap
      · refine Or.inl ?_
        have h1 : s.1 ∉ D1 := fun h => hs (Or.inl (Or.inl ⟨h, Set.mem_univ _⟩))
        have h2 : s.2 ∉ D2 := fun h => hs (Or.inl (Or.inr ⟨Set.mem_univ _, h⟩))
        have hsZ : s ∉ Z := fun h => hs (Or.inr h)
        change t + q < lppValue b' s (r ω) m' n'
        set A : ℕ → ℝ := fun k => ∑ t ∈ range k, extZero s.1 t with hA
        set B : ℕ → ℝ := fun k => ∑ t ∈ range k, extZero s.2 t with hB
        -- the stationary boundary values, made nonnegative
        set β' : ℕ → ℕ → ℝ := fun i j => max (A i + B j) 0 with hβ'
        have hAB : ∀ i j, OnPath b i j → (i₁ = 0 ∨ i₁ < i) → (j₁ = 0 ∨ j₁ < j) →
            i ≤ m → j ≤ n → j ≤ jh → q ≤ A (i - i₁) + B (j - j₁) := by
          intro i j hp _ hj him hjn hjh
          obtain ⟨_, a3⟩ := hsize i j hp him hjn hj hjh
          have a1 : i - i₁ ≤ m' := Nat.sub_le_sub_right him _
          have a2 : j - j₁ ≤ n' := Nat.sub_le_sub_right hjn _
          have c1 : ∑ t ∈ range (i - i₁), (c₁ - extZero s.1 t) < x := by
            by_contra h
            exact h1 ⟨_, a1, not_lt.1 h⟩
          have c2 : ∑ t ∈ range (j - j₁), (c₂ - extZero s.2 t) < x := by
            by_contra h
            exact h2 ⟨_, a2, not_lt.1 h⟩
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at c1 c2
          simp only [hA, hB]
          linarith
        have hshift := lppB_le_shift hb (β := β ω) (β' := β') (ω := wext ω) (i₁ := i₁)
          (j₁ := j₁) (q := q) (M := M ω) (i := m) (j := n)
          (S := ∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) hw'
          (fun i j _ => sum_wext_le hω b i j)
          (hM ω) (fun i j => le_max_right _ _)
          (fun i j hp hi hj => by
            rw [hβ]
            split_ifs with h
            · have := hAB i j hp hi hj h.1 h.2.1 h.2.2.2
              have := le_max_left (A (i - i₁) + B (j - j₁)) 0
              simp only [hβ']
              linarith
            · have h0 : 0 ≤ ∑ a ∈ range m, ∑ c ∈ range n, wext ω a c :=
                sum_nonneg fun a _ => sum_nonneg fun c _ => hw' a c
              have := hM ω
              have := le_max_right (A (i - i₁) + B (j - j₁)) 0
              simp only [hβ']
              linarith)
          (fun i j hp hn => by
            rw [hβ]
            split_ifs with h
            · exact absurd ⟨(hsize i j hp h.1 h.2.1 h.2.2.1 h.2.2.2).1, h.2.2.1⟩ hn
            · exact le_rfl)
        have hend : (i₁ = 0 ∨ i₁ < m) ∧ (j₁ = 0 ∨ j₁ < n) := by
          by_contra hcon
          have hmono : lppB b (β ω) (wext ω) m n
              ≤ lppB b (fun _ _ => (0 : ℝ) + -M ω) (wext ω) m n := by
            refine lppB_mono hb (fun i j hp => ?_) (hbn m)
            rw [hβ]
            split_ifs with h
            · have := (hsize i j hp h.1 h.2.1 h.2.2.1 h.2.2.2).1
              exact absurd ⟨by omega, by omega⟩ hcon
            · rw [zero_add]
          rw [lppB_add_const] at hmono
          have h5 := sum_wext_le hω b m n
          have h6 := hM ω
          have : t < lppB b (β ω) (wext ω) m n := ht
          linarith
        have h3 := hshift (hbn m) hend.1 hend.2
        have h4 : lppB b' β' (fun a c => wext ω (a + i₁) (c + j₁)) m' n'
            = lppValue b' s (r ω) m' n' := by
          have hpos : ∀ i j, 0 ≤ A i + B j := by
            have h0 : (∀ k, 0 ≤ s.1 k) ∧ ∀ k, 0 ≤ s.2 k := not_not.1 hsZ
            have e0 : ∀ {k : ℕ} (f : Fin k → ℝ), (∀ a, 0 ≤ f a) → ∀ a, 0 ≤ extZero f a := by
              intro k f hf a
              unfold extZero
              split_ifs
              · exact hf _
              · exact le_rfl
            exact fun i j => add_nonneg (sum_nonneg fun a _ => e0 _ h0.1 a)
              (sum_nonneg fun a _ => e0 _ h0.2 a)
          unfold lppValue
          rw [lpp_eq_lppB]
          refine lppB_congr b' (i₀ := m') (j₀ := n') (fun i j _ _ => ?_) (fun a c ha hc => ?_)
            m' n' le_rfl le_rfl
          · simp only [hβ']
            exact max_eq_left (hpos i j)
          · unfold wext
            rw [dif_pos (⟨by omega, by omega⟩ : a + i₁ < m ∧ c + j₁ < n),
              dif_pos (⟨ha, hc⟩ : a < m' ∧ c < n')]
        rw [h4] at h3
        have : t < lppB b (β ω) (wext ω) m n := ht
        linarith
      · exact Or.inr hs
    calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
      _ ≤ ν (Prod.mk (r ω) ⁻¹' E) + ν (((D1 ×ˢ Set.univ) ∪ (Set.univ ×ˢ D2)) ∪ Z) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ f (r ω) + c := add_le_add le_rfl hbad'
  have hg : Measurable fun ω => f (r ω) + c := (hfm.comp hrp.measurable).add_const c
  have main : weightLaw m n {ω | t < lppB b (β ω) (wext ω) m n}
      ≤ ∫⁻ ω, (f (r ω) + c) ∂weightLaw m n := by
    refine (measure_mono_ae (t := {ω | 1 ≤ f (r ω) + c}) hpt).trans ?_
    have := mul_meas_ge_le_lintegral₀ (μ := weightLaw m n) hg.aemeasurable 1
    rwa [one_mul] at this
  refine main.trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    hrp.lintegral_comp hfm, hc, ← add_assoc]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have hfE : ∫⁻ ω, f ω ∂weightLaw m' n' = (weightLaw m' n').prod ν E :=
    (Measure.prod_apply hEm).symm
  have e4 := isProbabilityMeasure_weightLaw m' n'
  have hb'n : ∀ i, b' i ≤ n' := fun i => Nat.sub_le_sub_right (hbn _) _
  have hmom := lintegral_exp_lppValue (m := m') (n := n') hz hzw hw hb'a hb'n
  set g : LWeights m' n' × LState m' n' → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (Real.exp ((w - z) * lppValue b' p.2 p.1 m' n')) with hg'
  have hgm : Measurable g :=
    ((measurable_lppValue b' m' n').const_mul (w - z)).exp.ennreal_ofReal
  have hcheb : ENNReal.ofReal (Real.exp ((w - z) * (t + q))) * (weightLaw m' n').prod ν E
      ≤ ∫⁻ p, g p ∂(weightLaw m' n').prod ν := by
    refine le_trans (mul_le_mul_right (measure_mono fun p hp => ?_) _)
      (mul_meas_ge_le_lintegral₀ hgm.aemeasurable _)
    have hp' : t + q < lppValue b' p.2 p.1 m' n' := hp
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hp'.le (by linarith)))
  rw [lintegral_prod _ hgm.aemeasurable] at hcheb
  rw [hfE]
  have hc0 : ENNReal.ofReal (Real.exp ((w - z) * (t + q))) ≠ 0 := by
    simpa using Real.exp_pos _
  have := hcheb.trans_eq hmom
  rw [← ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top]
  refine this.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

/-! ### The union over blocks -/

/-- Rows which are done from the start do not matter. -/
theorem lppB_drop (b : ℕ → ℕ) (ω : ℕ → ℕ → ℝ) (J m : ℕ) (hJ : ∀ i < m, J ≤ b i) :
    ∀ i ≤ m, ∀ j, lppB b (fun _ _ => 0) ω i (j + J)
      = lppB (fun k => b k - J) (fun _ _ => 0) (fun a c => ω a (c + J)) i j := by
  intro i
  induction i with
  | zero => intro _ j; rw [lppB_zero, lppB_zero]
  | succ i ih =>
    intro hi j
    have hJi := hJ i (by omega)
    induction j with
    | zero =>
      rw [lppB_bottom, zero_add, lppB_boundary _ _ _ _ _ hJi]
    | succ j ihj =>
      by_cases h : b i - J ≤ j
      · have h' : b i ≤ j + J := by omega
        rw [lppB_interior (fun k => b k - J) _ _ _ _ h,
          show j + 1 + J = j + J + 1 by omega, lppB_interior _ _ _ _ _ h', ← ihj]
        have a := ih (by omega) (j + 1)
        rw [show j + 1 + J = j + J + 1 by omega] at a
        rw [a]
      · rw [lppB_boundary (fun k => b k - J) _ _ _ _ (by omega),
          lppB_boundary _ _ _ _ _ (by omega)]

theorem gE_eq_lppB {m n : ℕ} (e : Fin n → ℕ) (ω : LWeights m n) (i j : ℕ) :
    gE m e ω i j = lppB (bOf e) (fun _ _ => 0) (wext ω) i j := by
  unfold gE
  rw [lpp_eq_lppB]
  simp only [add_zero]

theorem bOf_drop {n J : ℕ} {e : Fin n → ℕ} (he : Antitone e) (hJ : J ≤ n) (i : ℕ) :
    bOf (fun j : Fin (n - J) => e ⟨j + J, by omega⟩) i = bOf e i - J := by
  set e' : Fin (n - J) → ℕ := fun j => e ⟨j + J, by omega⟩ with he'
  have ha : Antitone e' := fun a c h => he (Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 h) J))
  refine eq_of_forall_ge_iff fun k => ?_
  by_cases hk : k < n - J
  · have h1 : bOf e' i ≤ (⟨k, hk⟩ : Fin (n - J)) ↔ e' ⟨k, hk⟩ ≤ i := bOf_le_iff ha i _
    have h2 : bOf e i ≤ (⟨k + J, by omega⟩ : Fin n) ↔ e ⟨k + J, by omega⟩ ≤ i :=
      bOf_le_iff he i _
    simp only at h1 h2
    rw [h1, Nat.sub_le_iff_le_add, h2]
  · have h1 := bOf_le e' i
    have h2 := bOf_le e i
    constructor <;> intro _ <;> omega

theorem lppTail_eq_lppB {m n : ℕ} (e : Fin n → ℕ) (t : ℝ) :
    lppTail m e t
      = (weightLaw m n).real {ω | t < lppB (bOf e) (fun _ _ => 0) (wext ω) m n} := by
  unfold lppTail
  simp only [gE_eq_lppB]

/-- The law of the cut model inside the full one. -/
theorem lppTail_drop {m n J : ℕ} {e : Fin n → ℕ} (he : Antitone e) (hJ : J ≤ n) (t : ℝ) :
    lppTail m (fun j : Fin (n - J) => e ⟨j + J, by omega⟩) t
      = (weightLaw m n).real {ω | t < lppB (fun k => bOf e k - J) (fun _ _ => 0)
          (fun a c => wext ω a (c + J)) m (n - J)} := by
  set ι : Fin m × Fin (n - J) → Fin m × Fin n := fun c => (c.1, ⟨c.2 + J, by omega⟩) with hι
  have hιi : Function.Injective ι := by
    intro a c h
    simp only [hι, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext (by omega))
  have hrp := measurePreserving_restrict_weights ι hιi
  rw [lppTail_eq_lppB]
  have hm : MeasurableSet {ω : LWeights m (n - J) | t < lppB
      (bOf fun j : Fin (n - J) => e ⟨j + J, by omega⟩) (fun _ _ => 0) (wext ω) m (n - J)} := by
    refine measurableSet_lt measurable_const ?_
    simp only [← gE_eq_lppB]
    exact measurable_gE _ _ _
  rw [← hrp.measureReal_preimage hm.nullMeasurableSet]
  refine congrArg _ (Set.ext fun ω => ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hbe : bOf (fun j : Fin (n - J) => e ⟨j + J, by omega⟩) = fun k => bOf e k - J :=
    funext fun i => bOf_drop he hJ i
  rw [hbe]
  have : lppB (fun k => bOf e k - J) (fun _ _ => 0) (wext fun c => ω (ι c)) m (n - J)
      = lppB (fun k => bOf e k - J) (fun _ _ => 0) (fun a c => wext ω a (c + J)) m (n - J) := by
    refine lppB_congr _ (i₀ := m) (j₀ := n - J) (fun _ _ _ _ => rfl) (fun a c ha hc => ?_)
      m (n - J) le_rfl le_rfl
    unfold wext
    rw [dif_pos (⟨ha, hc⟩ : a < m ∧ c < n - J),
      dif_pos (⟨ha, by omega⟩ : a < m ∧ c + J < n)]
  rw [this]

/-- The probability for the full model is at most the one for the cut model plus the sum of
those of the far blocks. -/
theorem lppTail_le_cut {κ : Type*} {m n J : ℕ} {e : Fin n → ℕ} (he : Antitone e)
    (hJ : J ≤ n) (t : ℝ) (S : Finset κ) (j₁ jh : κ → ℕ)
    (cover : ∀ i j, OnPath (bOf e) i j → i ≤ m → j ≤ n → j ≤ J →
      ∃ k ∈ S, (j₁ k = 0 ∨ j₁ k < j) ∧ j ≤ jh k)
    (M : LWeights m n → ℝ) (hM : ∀ ω : LWeights m n,
      (∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) ≤ M ω)
    (β : κ → LWeights m n → ℕ → ℕ → ℝ)
    (hβ : ∀ k ω i j, β k ω i j
      = if i ≤ m ∧ j ≤ n ∧ (j₁ k = 0 ∨ j₁ k < j) ∧ j ≤ jh k then 0 else -M ω)
    (hn : J = 0 ∨ J < n) :
    lppTail m e t
      ≤ lppTail m (fun j : Fin (n - J) => e ⟨j + J, by omega⟩) t
        + ∑ k ∈ S, (weightLaw m n).real
            {ω | t < lppB (bOf e) (β k ω) (wext ω) m n} := by
  have hP := isProbabilityMeasure_weightLaw m n
  have hb := antitone_bOf e
  rw [lppTail_drop he hJ, lppTail_eq_lppB]
  refine le_trans ?_ (add_le_add le_rfl (measureReal_biUnion_finset_le S _))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_union_le _ _)
  filter_upwards [ae_nonneg_weight] with ω hω
  intro ht
  have ht' : t < lppB (bOf e) (fun _ _ => 0) (wext ω) m n := ht
  have hw' : ∀ i j, 0 ≤ wext ω i j := by
    intro i j
    unfold wext
    split_ifs
    · exact hω _
    · exact le_rfl
  set β₀ : ℕ → ℕ → ℝ :=
    fun i j => if i ≤ m ∧ j ≤ n ∧ (J = 0 ∨ J < j) then 0 else -M ω with hβ₀
  set βf : ℕ → ℕ → ℝ := fun i j => if i ≤ m ∧ j ≤ n then 0 else -M ω with hβf
  have e1 : lppB (bOf e) (fun _ _ => 0) (wext ω) m n = lppB (bOf e) βf (wext ω) m n :=
    lppB_congr _ (i₀ := m) (j₀ := n) (fun i j hi hj => by simp only [hβf, if_pos (And.intro hi hj)])
      (fun _ _ _ _ => rfl) m n le_rfl le_rfl
  have hM0 : 0 ≤ M ω :=
    (sum_nonneg fun a _ => sum_nonneg fun c _ => hw' a c).trans (hM ω)
  have split : ∀ i j, OnPath (bOf e) i j →
      βf i j ≤ β₀ i j ∨ ∃ k ∈ S, βf i j ≤ β k ω i j := by
    intro i j hp
    by_cases h : i ≤ m ∧ j ≤ n
    swap
    · refine Or.inl ?_
      simp only [hβf, if_neg h, hβ₀]
      rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
    by_cases hJj : J = 0 ∨ J < j
    · refine Or.inl ?_
      simp only [hβf, if_pos h, hβ₀, if_pos (And.intro h.1 (And.intro h.2 hJj)), le_refl]
    · obtain ⟨k, hk, hk'⟩ := cover i j hp h.1 h.2 (by omega)
      refine Or.inr ⟨k, hk, ?_⟩
      rw [hβ, if_pos ⟨h.1, h.2, hk'⟩]
      simp only [hβf, if_pos h, le_refl]
  rcases lppB_le_finset hb S split (bOf_le e m) (e1 ▸ ht') with h | ⟨k, hk, h⟩
  swap
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, h⟩)
  refine Or.inl ?_
  have hshift := lppB_le_shift hb (β := β₀) (β' := fun _ _ => 0) (ω := wext ω) (i₁ := 0)
    (j₁ := J) (q := 0) (M := M ω) (S := ∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) hw'
    (fun i j _ => sum_wext_le hω _ i j) (by rw [add_zero]; exact hM ω) (fun _ _ => le_rfl)
    (fun i j _ _ hj => by
      simp only [hβ₀, sub_zero]
      split_ifs
      · exact le_rfl
      · linarith)
    (fun i j _ hn' => by
      simp only [hβ₀]
      rw [if_neg (fun h' => hn' ⟨Or.inl rfl, h'.2.2⟩)])
    (i := m) (j := n) (bOf_le e m) (Or.inl rfl) hn
  simp only [Nat.add_zero, Nat.sub_zero, sub_zero] at hshift
  exact h.trans_le hshift

end FiniteRangeExclusion.Tasep
