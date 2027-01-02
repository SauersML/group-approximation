/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Burke

/-!
# Exponential last passage percolation above a down-right path

The exact exponential moment of the last passage value with exponential boundary increments
(Rains; Emrah, Janjigian and Seppäläinen).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Tasep

/-- Resampling one coordinate preserves a product probability measure. -/
theorem measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2 :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      rcases eq_or_ne k i with rfl | hk
      · simp
      · rw [Function.update_of_ne hk]
        have := h k
        rwa [Function.update_of_ne hk] at this
    · rintro ⟨h1, h2⟩ k
      rcases eq_or_ne k i with rfl | hk
      · simpa using h2
      · rw [Function.update_of_ne hk]
        have := h1 k
        rwa [Function.update_of_ne hk] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi, ← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun k => μ k (s k)) (mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem lintegral_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi μ
      = ∫⁻ x, ∫⁻ y, f (Function.update x i y) ∂μ i ∂Measure.pi μ := by
  have h := measurePreserving_update_pi μ i
  rw [← h.lintegral_comp hf]
  exact lintegral_prod (fun p : (ι → ℝ) × ℝ => f (Function.update p.1 i p.2))
    (hf.comp h.measurable).aemeasurable

variable {m n : ℕ}

/-- The horizontal increments `I` and the vertical increments `J`. -/
abbrev LState (m n : ℕ) : Type := (Fin m → ℝ) × (Fin n → ℝ)

/-- The weights of the cells. -/
abbrev LWeights (m n : ℕ) : Type := Fin m × Fin n → ℝ

/-- The law of independent boundary increments. -/
noncomputable def stateLaw (m n : ℕ) (α β : ℝ) : Measure (LState m n) :=
  (Measure.pi fun _ : Fin m => expMeasure α).prod (Measure.pi fun _ : Fin n => expMeasure β)

/-- The law of the cell weights. -/
noncomputable def weightLaw (m n : ℕ) : Measure (LWeights m n) :=
  Measure.pi fun _ => expMeasure 1

def cellStep (c : Fin m × Fin n) (s : LState m n) (w : ℝ) : LState m n :=
  (Function.update s.1 c.1 (w + max (s.1 c.1 - s.2 c.2) 0),
    Function.update s.2 c.2 (w + max (s.2 c.2 - s.1 c.1) 0))

theorem measurable_cellStep (c : Fin m × Fin n) :
    Measurable fun q : LState m n × ℝ => cellStep c q.1 q.2 := by
  unfold cellStep
  refine Measurable.prodMk ?_ ?_
  · refine measurable_update'.comp (f := fun q : LState m n × ℝ =>
      (q.1.1, q.2 + max (q.1.1 c.1 - q.1.2 c.2) 0)) ?_
    fun_prop
  · refine measurable_update'.comp (f := fun q : LState m n × ℝ =>
      (q.1.2, q.2 + max (q.1.2 c.2 - q.1.1 c.1) 0)) ?_
    fun_prop

/-- Process the cells of the list in order. -/
def runCells (L : List (Fin m × Fin n)) (s : LState m n) (ω : LWeights m n) : LState m n :=
  L.foldl (fun s c => cellStep c s (ω c)) s

theorem runCells_concat (L : List (Fin m × Fin n)) (c : Fin m × Fin n) (s : LState m n)
    (ω : LWeights m n) : runCells (L ++ [c]) s ω = cellStep c (runCells L s ω) (ω c) := by
  simp [runCells, List.foldl_append]

theorem measurable_runCells (L : List (Fin m × Fin n)) :
    Measurable fun q : LState m n × LWeights m n => runCells L q.1 q.2 := by
  induction L using List.reverseRecOn with
  | nil => exact measurable_fst
  | append_singleton L c ih =>
    simp only [runCells_concat]
    exact (measurable_cellStep c).comp
      (ih.prodMk ((measurable_pi_apply c).comp measurable_snd))

theorem runCells_update {L : List (Fin m × Fin n)} {c : Fin m × Fin n} (hc : c ∉ L)
    (s : LState m n) (ω : LWeights m n) (y : ℝ) :
    runCells L s (Function.update ω c y) = runCells L s ω := by
  refine List.foldl_ext _ _ _ fun a d hd => ?_
  have : d ≠ c := fun h => hc (h ▸ hd)
  rw [Function.update_of_ne this]

section Law

variable {α β : ℝ}

theorem lintegral_cellStep (hα : 0 < α) (hβ : 0 < β) (h : α + β = 1) (c : Fin m × Fin n)
    {F : LState m n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, ∫⁻ s, F (cellStep c s w) ∂stateLaw m n α β ∂expMeasure 1
      = ∫⁻ s, F s ∂stateLaw m n α β := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h2 : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have h3 : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  set μ1 : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => expMeasure α with hμ1
  set μ2 : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => expMeasure β with hμ2
  set g : LState m n → ℝ × ℝ → ℝ≥0∞ := fun s p =>
    F (Function.update s.1 c.1 p.1, Function.update s.2 c.2 p.2) with hg
  have hu1 : Measurable fun q : LState m n × (ℝ × ℝ) => Function.update q.1.1 c.1 q.2.1 :=
    measurable_update'.comp (f := fun q : LState m n × (ℝ × ℝ) => (q.1.1, q.2.1))
      (by fun_prop)
  have hu2 : Measurable fun q : LState m n × (ℝ × ℝ) => Function.update q.1.2 c.2 q.2.2 :=
    measurable_update'.comp (f := fun q : LState m n × (ℝ × ℝ) => (q.1.2, q.2.2))
      (by fun_prop)
  have hgm : Measurable (Function.uncurry g) := hF.comp (hu1.prodMk hu2)
  -- resample the two increments of the cell
  have res : ∀ G : LState m n → ℝ≥0∞, Measurable G →
      ∫⁻ s, G s ∂stateLaw m n α β
        = ∫⁻ s, ∫⁻ p, G (Function.update s.1 c.1 p.1, Function.update s.2 c.2 p.2)
            ∂(expMeasure α).prod (expMeasure β) ∂stateLaw m n α β := by
    intro G hG
    have hv1 : Measurable fun q : LState m n × (ℝ × ℝ) => Function.update q.1.1 c.1 q.2.1 :=
      hu1
    have hK : Measurable (Function.uncurry fun (s : LState m n) (p : ℝ × ℝ) =>
        G (Function.update s.1 c.1 p.1, Function.update s.2 c.2 p.2)) :=
      hG.comp (hv1.prodMk hu2)
    have hK' := hK.lintegral_prod_right' (ν := (expMeasure α).prod (expMeasure β))
    unfold stateLaw
    rw [← hμ1, ← hμ2, lintegral_prod _ hG.aemeasurable,
      lintegral_prod (fun s : LState m n => ∫⁻ p, G (Function.update s.1 c.1 p.1,
        Function.update s.2 c.2 p.2) ∂(expMeasure α).prod (expMeasure β)) hK'.aemeasurable]
    have a : ∫⁻ x, ∫⁻ y, G (x, y) ∂μ2 ∂μ1
        = ∫⁻ x, ∫⁻ p, ∫⁻ y, G (Function.update x c.1 p, y) ∂μ2 ∂expMeasure α ∂μ1 :=
      lintegral_update_pi (fun _ : Fin m => expMeasure α) c.1 hG.lintegral_prod_right'
    rw [a]
    refine lintegral_congr fun x => ?_
    have hx : Measurable fun q : ℝ × (Fin n → ℝ) => G (Function.update x c.1 q.1, q.2) :=
      hG.comp ((measurable_update'.comp (f := fun q : ℝ × (Fin n → ℝ) => (x, q.1))
        (by fun_prop)).prodMk measurable_snd)
    have b : ∀ p, ∫⁻ y, G (Function.update x c.1 p, y) ∂μ2
        = ∫⁻ y, ∫⁻ q, G (Function.update x c.1 p, Function.update y c.2 q)
            ∂expMeasure β ∂μ2 := by
      intro p
      exact lintegral_update_pi (fun _ : Fin n => expMeasure β) c.2
        (hG.comp (measurable_const.prodMk measurable_id))
    simp only [b]
    have hx2 : Measurable fun q : (ℝ × (Fin n → ℝ)) × ℝ =>
        G (Function.update x c.1 q.1.1, Function.update q.1.2 c.2 q.2) :=
      hG.comp (((measurable_update'.comp (f := fun q : (ℝ × (Fin n → ℝ)) × ℝ => (x, q.1.1))
        (by fun_prop))).prodMk (measurable_update'.comp
        (f := fun q : (ℝ × (Fin n → ℝ)) × ℝ => (q.1.2, q.2)) (by fun_prop)))
    rw [lintegral_lintegral_swap
      (hx2.lintegral_prod_right' (ν := expMeasure β)).aemeasurable]
    refine lintegral_congr fun y => ?_
    have hy : Measurable fun p : ℝ × ℝ =>
        G (Function.update x c.1 p.1, Function.update y c.2 p.2) :=
      hK.comp (f := fun p : ℝ × ℝ => (((x, y) : LState m n), p)) (by fun_prop)
    rw [lintegral_prod _ hy.aemeasurable]
  have e : ∀ w, ∫⁻ s, F (cellStep c s w) ∂stateLaw m n α β
      = ∫⁻ s, ∫⁻ p, g s (cellMap p w) ∂(expMeasure α).prod (expMeasure β)
          ∂stateLaw m n α β := by
    intro w
    have hm : Measurable fun s : LState m n => F (cellStep c s w) :=
      hF.comp ((measurable_cellStep c).comp (measurable_id.prodMk measurable_const))
    rw [res _ hm]
    refine lintegral_congr fun s => lintegral_congr fun p => ?_
    simp only [hg, cellStep, cellMap, Function.update_self, Function.update_idem]
  simp only [e]
  have hsf : SFinite (stateLaw m n α β) := by unfold stateLaw; infer_instance
  have hsf' : SFinite ((expMeasure α).prod (expMeasure β)) := inferInstance
  have hj : Measurable fun q : (ℝ × LState m n) × (ℝ × ℝ) => g q.1.2 (cellMap q.2 q.1.1) :=
    hgm.comp (f := fun q : (ℝ × LState m n) × (ℝ × ℝ) => (q.1.2, cellMap q.2 q.1.1))
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_cellMap.comp (f := fun q : (ℝ × LState m n) × (ℝ × ℝ) => (q.2, q.1.1))
          (by fun_prop)))
  rw [lintegral_lintegral_swap
    (hj.lintegral_prod_right' (ν := (expMeasure α).prod (expMeasure β))).aemeasurable,
    res F hF]
  refine lintegral_congr fun s => ?_
  exact lintegral_burke hα.le hβ.le h (g := g s) (hgm.comp measurable_prodMk_left)

theorem lintegral_runCells (hα : 0 < α) (hβ : 0 < β) (h : α + β = 1)
    {L : List (Fin m × Fin n)} (hL : L.Nodup) {F : LState m n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ s, F (runCells L s ω) ∂stateLaw m n α β ∂weightLaw m n
      = ∫⁻ s, F s ∂stateLaw m n α β := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h2 : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have h3 : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have hw : IsProbabilityMeasure (weightLaw m n) := by unfold weightLaw; infer_instance
  have hsf : SFinite (stateLaw m n α β) := by unfold stateLaw; infer_instance
  induction L using List.reverseRecOn generalizing F with
  | nil =>
    have : IsProbabilityMeasure (weightLaw m n) := by unfold weightLaw; infer_instance
    simp [runCells]
  | append_singleton L c ih =>
    have hc : c ∉ L := fun hm =>
      (List.nodup_append.1 hL).2.2 c hm c (List.mem_singleton.2 rfl) rfl
    have hL' : L.Nodup := (List.nodup_append.1 hL).1
    have hj : Measurable fun q : (LWeights m n × ℝ) × LState m n =>
        F (cellStep c (runCells L q.2 q.1.1) q.1.2) :=
      hF.comp ((measurable_cellStep c).comp
        (((measurable_runCells L).comp (f := fun q : (LWeights m n × ℝ) × LState m n =>
          (q.2, q.1.1)) (by fun_prop)).prodMk (measurable_snd.comp measurable_fst)))
    have hI := hj.lintegral_prod_right' (ν := stateLaw m n α β)
    have hm : Measurable fun ω : LWeights m n =>
        ∫⁻ s, F (runCells (L ++ [c]) s ω) ∂stateLaw m n α β :=
      (hF.comp ((measurable_runCells (L ++ [c])).comp
        (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'
        (ν := stateLaw m n α β)
    have a : ∫⁻ ω, ∫⁻ s, F (runCells (L ++ [c]) s ω) ∂stateLaw m n α β ∂weightLaw m n
        = ∫⁻ ω, ∫⁻ y, ∫⁻ s, F (cellStep c (runCells L s ω) y) ∂stateLaw m n α β
            ∂expMeasure 1 ∂weightLaw m n := by
      unfold weightLaw
      rw [lintegral_update_pi (fun _ : Fin m × Fin n => expMeasure 1) c hm]
      refine lintegral_congr fun ω => lintegral_congr fun y => lintegral_congr fun s => ?_
      rw [runCells_concat, runCells_update hc, Function.update_self]
    rw [a, lintegral_lintegral_swap hI.aemeasurable]
    have b : ∀ y, ∫⁻ ω, ∫⁻ s, F (cellStep c (runCells L s ω) y) ∂stateLaw m n α β
        ∂weightLaw m n = ∫⁻ s, F (cellStep c s y) ∂stateLaw m n α β := fun y =>
      ih hL' (F := fun s => F (cellStep c s y))
        (hF.comp ((measurable_cellStep c).comp (measurable_id.prodMk measurable_const)))
    simp only [b]
    exact lintegral_cellStep hα hβ h c hF

end Law

/-! ### The region above a down-right path -/

/-- The cells of the row `j` are the columns `i` with `b i ≤ j`. -/
def regionCells (m n : ℕ) (b : ℕ → ℕ) : List (Fin m × Fin n) :=
  (List.finRange n).flatMap fun j : Fin n =>
    ((List.finRange m).filter fun i : Fin m => b (i : ℕ) ≤ (j : ℕ)).map
      fun i => (i, j)

theorem nodup_regionCells (b : ℕ → ℕ) : (regionCells m n b).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩
  · exact ((List.nodup_finRange m).filter _).map fun a a' h => (Prod.ext_iff.1 h).1
  · refine (List.nodup_finRange n).imp fun {j j'} hj => ?_
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i', _, h⟩ := List.mem_map.1 hx'
    exact hj (Prod.ext_iff.1 h).2.symm

/-- The last passage value at the vertex `(i, j)`: on and below the boundary path it is
`A i + B j`. -/
noncomputable def lpp (b : ℕ → ℕ) (A B : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => A 0 + B j
  | i + 1, 0 => A (i + 1) + B 0
  | i + 1, j + 1 =>
    if j + 1 ≤ b i then A (i + 1) + B (j + 1)
    else max (lpp b A B ω i (j + 1)) (lpp b A B ω (i + 1) j) + ω i j

theorem lpp_zero (b : ℕ → ℕ) (A B : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) (j : ℕ) :
    lpp b A B ω 0 j = A 0 + B j := by
  rw [lpp]

theorem lpp_boundary (b : ℕ → ℕ) (A B : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) (i j : ℕ)
    (h : j ≤ b i) : lpp b A B ω (i + 1) j = A (i + 1) + B j := by
  cases j with
  | zero => rw [lpp]
  | succ j => rw [lpp, ite_eq_left h]

theorem lpp_boundary' {b : ℕ → ℕ} (hb : Antitone b) (A B : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) (i j : ℕ)
    (h : j ≤ b i) : lpp b A B ω i j = A i + B j := by
  cases i with
  | zero => exact lpp_zero _ _ _ _ _
  | succ i => exact lpp_boundary _ _ _ _ _ _ (h.trans (hb (Nat.le_succ i)))

theorem lpp_interior (b : ℕ → ℕ) (A B : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) (i j : ℕ) (h : b i ≤ j) :
    lpp b A B ω (i + 1) (j + 1)
      = max (lpp b A B ω i (j + 1)) (lpp b A B ω (i + 1) j) + ω i j := by
  rw [lpp, ite_eq_right (by omega)]

/-- A function on `Fin k` extended by zero. -/
def extZero {k : ℕ} (f : Fin k → ℝ) (i : ℕ) : ℝ := if h : i < k then f ⟨i, h⟩ else 0

theorem extZero_val {k : ℕ} (f : Fin k → ℝ) (i : Fin k) : extZero f i = f i := by
  simp [extZero, i.isLt]

/-- The last passage value of the state `s` and the weights `ω`. -/
noncomputable def lppValue (b : ℕ → ℕ) (s : LState m n) (ω : LWeights m n) (i j : ℕ) : ℝ :=
  lpp b (fun k => ∑ t ∈ range k, extZero s.1 t) (fun k => ∑ t ∈ range k, extZero s.2 t)
    (fun a c => if h : a < m ∧ c < n then ω (⟨a, h.1⟩, ⟨c, h.2⟩) else 0) i j

theorem runCells_regionCells (b : ℕ → ℕ) (s : LState m n) (ω : LWeights m n) :
    runCells (regionCells m n b) s ω
      = (List.finRange n).foldl (fun s (j : Fin n) => (List.finRange m).foldl
          (fun s (i : Fin m) => if b (i : ℕ) ≤ (j : ℕ) then cellStep (i, j) s (ω (i, j)) else s) s) s := by
  unfold runCells regionCells
  rw [List.foldl_flatMap]
  congr 1
  funext t j
  rw [List.foldl_map, List.foldl_filter]
  simp only [decide_eq_true_eq]

theorem take_finRange_succ {k c : ℕ} (hc : c < k) :
    (List.finRange k).take (c + 1) = (List.finRange k).take c ++ [⟨c, hc⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hc), List.getElem_finRange]
  rfl

set_option maxHeartbeats 1600000 in
theorem lppValue_eq_sum {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n) (s0 : LState m n)
    (ω : LWeights m n) :
    lppValue b s0 ω m n
      = (∑ k, (runCells (regionCells m n b) s0 ω).1 k) + ∑ t, s0.2 t := by
  set A : ℕ → ℝ := fun k => ∑ t ∈ range k, extZero s0.1 t with hA
  set B : ℕ → ℝ := fun k => ∑ t ∈ range k, extZero s0.2 t with hB
  set W : ℕ → ℕ → ℝ := fun a c => if h : a < m ∧ c < n then ω (⟨a, h.1⟩, ⟨c, h.2⟩) else 0
    with hW
  set V := lpp b A B W with hV
  have hAs : ∀ k : Fin m, A (k + 1) - A k = s0.1 k := by
    intro k
    simp only [hA, sum_range_succ, extZero_val]
    ring
  have hBs : ∀ k : Fin n, B (k + 1) - B k = s0.2 k := by
    intro k
    simp only [hB, sum_range_succ, extZero_val]
    ring
  set f : Fin n → LState m n → Fin m → LState m n := fun j s i =>
    if b i ≤ (j : ℕ) then cellStep (i, j) s (ω (i, j)) else s with hf
  have hrow : ∀ (j : Fin n) (s : LState m n),
      (∀ k : Fin m, s.1 k = V (k + 1) (max (b k) j) - V k (max (b k) j)) →
      (∀ t : Fin n, (j : ℕ) ≤ t → s.2 t = s0.2 t) →
      (∀ k : Fin m, ((List.finRange m).foldl (f j) s).1 k
          = V (k + 1) (max (b k) (j + 1)) - V k (max (b k) (j + 1))) ∧
      (∀ t : Fin n, (j : ℕ) + 1 ≤ t → ((List.finRange m).foldl (f j) s).2 t = s0.2 t) := by
    intro j s h1 h2
    have Q : ∀ c ≤ m,
        let r := ((List.finRange m).take c).foldl (f j) s
        (∀ k : Fin m, r.1 k
          = V (k + 1) (if (k : ℕ) < c then max (b k) (j + 1) else max (b k) j)
            - V k (if (k : ℕ) < c then max (b k) (j + 1) else max (b k) j)) ∧
        r.2 j = V c (j + 1) - V c j ∧
        (∀ t : Fin n, (j : ℕ) < t → r.2 t = s0.2 t) := by
      intro c
      induction c with
      | zero =>
        intro _
        refine ⟨fun k => by simpa using h1 k, ?_, fun t ht => h2 t ht.le⟩
        simp only [List.take_zero, List.foldl_nil, hV, lpp_zero]
        rw [h2 j le_rfl, ← hBs j]
        ring
      | succ c ih =>
        intro hc
        have hcm : c < m := hc
        obtain ⟨i1, i2, i3⟩ := ih hcm.le
        simp only
        rw [take_finRange_succ hcm, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        set r := ((List.finRange m).take c).foldl (f j) s with hr
        set c' : Fin m := ⟨c, hcm⟩ with hc'
        have hI := i1 c'
        have hlt : ¬ (c' : ℕ) < c := lt_irrefl c
        rw [ite_eq_right hlt] at hI
        have hlev : ∀ k : Fin m, k ≠ c' →
            (if (k : ℕ) < c + 1 then max (b k) (j + 1) else max (b k) j)
              = (if (k : ℕ) < c then max (b k) (j + 1) else max (b k) j) := by
          intro k hk
          have : (k : ℕ) ≠ c := fun h => hk (Fin.ext h)
          have e : ((k : ℕ) < c + 1) = ((k : ℕ) < c) := propext (by omega)
          simp only [e]
        have hself : (c' : ℕ) < c + 1 := Nat.lt_succ_self c
        by_cases hbc : b c ≤ (j : ℕ)
        · have hfr : f j r c' = cellStep (c', j) r (ω (c', j)) := ite_eq_left hbc
          have hw : W c j = ω (c', j) := by
            simp only [hW, dif_pos (And.intro hcm j.isLt)]
            rfl
          have hint : V (c + 1) (j + 1) = max (V c (j + 1)) (V (c + 1) j) + ω (c', j) := by
            rw [hV, lpp_interior _ _ _ _ _ _ hbc, hw]
          have hI' : r.1 c' = V (c + 1) j - V c j := by
            have e : max (b (c' : ℕ)) (j : ℕ) = j := max_eq_right hbc
            rw [e] at hI
            exact hI
          have hx : ω (c', j) + max (r.1 c' - r.2 j) 0 = V (c + 1) (j + 1) - V c (j + 1) := by
            rw [hI', i2, hint]
            rcases le_total (V c (j + 1)) (V (c + 1) j) with h | h
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          have hy : ω (c', j) + max (r.2 j - r.1 c') 0 = V (c + 1) (j + 1) - V (c + 1) j := by
            rw [hI', i2, hint]
            rcases le_total (V c (j + 1)) (V (c + 1) j) with h | h
            · rw [max_eq_right h, max_eq_right (by linarith)]; ring
            · rw [max_eq_left h, max_eq_left (by linarith)]; ring
          rw [hfr]
          refine ⟨fun k => ?_, ?_, fun t ht => ?_⟩
          · by_cases hk : k = c'
            · subst hk
              simp only [cellStep, Function.update_self, ite_eq_left hself]
              have e : max (b (c' : ℕ)) ((j : ℕ) + 1) = j + 1 :=
                max_eq_right (Nat.le_succ_of_le hbc)
              rw [e, hx]
            · simp only [cellStep, Function.update_of_ne hk, hlev k hk]
              exact i1 k
          · simp only [cellStep, Function.update_self]
            exact hy
          · have : t ≠ j := fun h => by rw [h] at ht; exact lt_irrefl _ ht
            simp only [cellStep, Function.update_of_ne this]
            exact i3 t ht
        · have hfr : f j r c' = r := ite_eq_right hbc
          rw [hfr]
          have hj1 : (j : ℕ) + 1 ≤ b c := by omega
          refine ⟨fun k => ?_, ?_, i3⟩
          · by_cases hk : k = c'
            · subst hk
              rw [ite_eq_left hself]
              have e : max (b (c' : ℕ)) ((j : ℕ) + 1) = max (b (c' : ℕ)) j := by
                change max (b c) ((j : ℕ) + 1) = max (b c) j
                rw [max_eq_left hj1, max_eq_left (by omega)]
              rw [e]
              exact hI
            · rw [hlev k hk]
              exact i1 k
          · rw [i2, hV, lpp_boundary' hb _ _ _ _ _ hj1,
              lpp_boundary' hb _ _ _ _ _ (by omega : (j : ℕ) ≤ b c),
              lpp_boundary _ _ _ _ _ _ hj1, lpp_boundary _ _ _ _ _ _ (by omega)]
            ring
    have Qm := Q m le_rfl
    rw [List.take_of_length_le (by simp)] at Qm
    obtain ⟨q1, _, q3⟩ := Qm
    exact ⟨fun k => by simpa [k.isLt] using q1 k, fun t ht => q3 t (by omega)⟩
  have hall : ∀ j ≤ n,
      let r := ((List.finRange n).take j).foldl
        (fun s j => (List.finRange m).foldl (f j) s) s0
      (∀ k : Fin m, r.1 k = V (k + 1) (max (b k) j) - V k (max (b k) j)) ∧
      (∀ t : Fin n, j ≤ (t : ℕ) → r.2 t = s0.2 t) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun k => ?_, fun t _ => rfl⟩
      simp only [List.take_zero, List.foldl_nil, Nat.max_zero, hV]
      rw [lpp_boundary _ _ _ _ _ _ le_rfl, lpp_boundary' hb _ _ _ _ _ le_rfl, ← hAs k]
      ring
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      obtain ⟨i1, i2⟩ := ih hjn.le
      simp only
      rw [take_finRange_succ hjn, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact hrow ⟨j, hjn⟩ _ i1 i2
  obtain ⟨hfin, _⟩ := hall n le_rfl
  rw [List.take_of_length_le (by simp)] at hfin
  rw [runCells_regionCells]
  have e : ∀ k : Fin m, ((List.finRange n).foldl
      (fun s j => (List.finRange m).foldl (f j) s) s0).1 k = V (k + 1) n - V k n := by
    intro k
    rw [hfin k, max_eq_right (hbn k)]
  change V m n = (∑ k, ((List.finRange n).foldl
    (fun s j => (List.finRange m).foldl (f j) s) s0).1 k) + ∑ t, s0.2 t
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun k => V (k + 1) n - V k n), sum_range_sub (fun k => V k n)]
  have h0 : V 0 n = ∑ t, s0.2 t := by
    rw [hV, lpp_zero]
    have hB' : B n = ∑ t : Fin n, s0.2 t := by
      simp only [hB]
      rw [← Fin.sum_univ_eq_sum_range (extZero s0.2)]
      exact sum_congr rfl fun t _ => extZero_val s0.2 t
    rw [hB']
    simp [hA]
  rw [h0]
  ring

/-! ### The exponential moment -/

theorem sum_sub_sum_cellStep (c : Fin m × Fin n) (s : LState m n) (w : ℝ) :
    (∑ k, (cellStep c s w).1 k) - ∑ t, (cellStep c s w).2 t = (∑ k, s.1 k) - ∑ t, s.2 t := by
  have key : ∀ {k : ℕ} (f : Fin k → ℝ) (i : Fin k) (a : ℝ),
      ∑ x, Function.update f i a x = (∑ x, f x) + (a - f i) := by
    intro k f i a
    rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase,
      ← add_sum_erase univ f (mem_univ i)]
    ring
  simp only [cellStep, key]
  rcases le_total (s.1 c.1) (s.2 c.2) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

theorem sum_sub_sum_runCells (L : List (Fin m × Fin n)) (s : LState m n) (ω : LWeights m n) :
    (∑ k, (runCells L s ω).1 k) - ∑ t, (runCells L s ω).2 t = (∑ k, s.1 k) - ∑ t, s.2 t := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L c ih => rw [runCells_concat, sum_sub_sum_cellStep, ih]

theorem withDensity_exp_expMeasure {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    (expMeasure r).withDensity (fun x => ENNReal.ofReal (Real.exp (t * x)))
      = ENNReal.ofReal (r / (r - t)) • expMeasure (r - t) := by
  have hrt : 0 < r - t := by linarith
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * x)) := by fun_prop
  rw [expMeasure_eq_withDensity, expMeasure_eq_withDensity,
    ← withDensity_mul _ (measurable_exponentialPDF' r) hd,
    ← withDensity_smul _ (measurable_exponentialPDF' _)]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_ge x 0 with hx | hx
  · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg hx]
    simp
  rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : Real.exp (-(r * x)) * Real.exp (t * x) = Real.exp (-((r - t) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, e, ← mul_assoc, div_mul_cancel₀ _ hrt.ne']

theorem withDensity_exp_pi {k : ℕ} {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    (Measure.pi fun _ : Fin k => expMeasure r).withDensity
        (fun x => ENNReal.ofReal (Real.exp (t * ∑ i, x i)))
      = ENNReal.ofReal (r / (r - t)) ^ k • Measure.pi fun _ : Fin k => expMeasure (r - t) := by
  have hrt : 0 < r - t := by linarith
  have h1 : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h2 : IsProbabilityMeasure (expMeasure (r - t)) := isProbabilityMeasure_expMeasure hrt
  set c := ENNReal.ofReal (r / (r - t)) with hc
  set e : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (t * x)) with he
  have hem : Measurable e := by fun_prop
  have hsf : SigmaFinite (c • expMeasure (r - t)) := by
    have : IsFiniteMeasure (c • expMeasure (r - t)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  have hprod : ∀ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, x i)) = ∏ i, e (x i) := by
    intro x
    rw [mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  have a : Measure.pi (fun _ : Fin k => c • expMeasure (r - t))
      = (Measure.pi fun _ : Fin k => expMeasure r).withDensity
        (fun x => ENNReal.ofReal (Real.exp (t * ∑ i, x i))) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ∀ x : Fin k → ℝ, (Set.univ.pi s).indicator
        (fun x => ENNReal.ofReal (Real.exp (t * ∑ i, x i))) x
          = ∏ i, (s i).indicator e (x i) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx, hprod]
        exact prod_congr rfl fun i _ =>
          (Set.indicator_of_mem (hx i (Set.mem_univ i)) e).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi e)).symm
    simp only [hind]
    have hI : iIndepFun (fun (i : Fin k) (x : Fin k → ℝ) => (s i).indicator e (x i))
        (Measure.pi fun _ : Fin k => expMeasure r) :=
      iIndepFun_pi fun i => (hem.indicator (hs i)).aemeasurable
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hI
      fun i => (hem.indicator (hs i)).comp (measurable_pi_apply i)]
    refine prod_congr rfl fun i _ => ?_
    have hmp := measurePreserving_eval (fun _ : Fin k => expMeasure r) i
    have := hmp.lintegral_comp (hem.indicator (hs i))
    rw [show (∫⁻ x : Fin k → ℝ, (s i).indicator e (x i)
        ∂Measure.pi fun _ : Fin k => expMeasure r)
        = ∫⁻ y, (s i).indicator e y ∂expMeasure r from this,
      lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
      withDensity_exp_expMeasure hr ht]
  have b : Measure.pi (fun _ : Fin k => c • expMeasure (r - t))
      = c ^ k • Measure.pi fun _ : Fin k => expMeasure (r - t) := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin]
  rw [← a, b]

/-- The exponential moment of the last passage value above a down-right path, with boundary
increments of rates `w` and `1 - z`. -/
theorem lintegral_exp_lppValue {w z : ℝ} (hz : 0 < z) (hzw : z < w) (hw : w < 1)
    {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n) :
    ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Real.exp ((w - z) * lppValue b s ω m n))
        ∂stateLaw m n w (1 - z) ∂weightLaw m n
      = ENNReal.ofReal ((w / z) ^ m * ((1 - z) / (1 - w)) ^ n) := by
  have hw0 : 0 < w := hz.trans hzw
  have hz1 : 0 < 1 - z := by linarith
  have hw1 : 0 < 1 - w := by linarith
  have e1 : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw0
  have e2 : IsProbabilityMeasure (expMeasure z) := isProbabilityMeasure_expMeasure hz
  have e3 : IsProbabilityMeasure (expMeasure (1 - z)) := isProbabilityMeasure_expMeasure hz1
  have e4 : IsProbabilityMeasure (expMeasure (1 - w)) := isProbabilityMeasure_expMeasure hw1
  have e5 : IsProbabilityMeasure (weightLaw m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold weightLaw; infer_instance
  set L := regionCells m n b with hL
  set G : LState m n → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (Real.exp ((w - z) * ∑ t, s.2 t)) with hG
  have hGm : Measurable G := by fun_prop
  have hjm : Measurable fun q : LWeights m n × LState m n => G (runCells L q.2 q.1) :=
    hGm.comp ((measurable_runCells L).comp (measurable_snd.prodMk measurable_fst))
  set K : ℝ≥0∞ := ENNReal.ofReal (w / z) ^ m with hK
  have tilt : ∀ ω, ∫⁻ s, ENNReal.ofReal (Real.exp ((w - z) * lppValue b s ω m n))
      ∂stateLaw m n w (1 - z) = K * ∫⁻ s, G (runCells L s ω) ∂stateLaw m n z (1 - z) := by
    intro ω
    have hr : Measurable fun s : LState m n => G (runCells L s ω) :=
      hjm.comp (f := fun s : LState m n => (ω, s)) (measurable_const.prodMk measurable_id)
    have hp : ∀ s : LState m n,
        ENNReal.ofReal (Real.exp ((w - z) * lppValue b s ω m n))
          = ENNReal.ofReal (Real.exp ((w - z) * ∑ k, s.1 k)) * G (runCells L s ω) := by
      intro s
      rw [hG, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add,
        lppValue_eq_sum hb hbn]
      have := sum_sub_sum_runCells L s ω
      congr 3
      linarith
    simp only [hp]
    have hd : Measurable fun x : Fin m → ℝ =>
        ENNReal.ofReal (Real.exp ((w - z) * ∑ k, x k)) := by fun_prop
    have hwz : w - (w - z) = z := by ring
    have hT := withDensity_exp_pi (k := m) (t := w - z) hw0 (by linarith)
    rw [hwz] at hT
    have hm : Measurable fun s : LState m n =>
        ENNReal.ofReal (Real.exp ((w - z) * ∑ k, s.1 k)) * G (runCells L s ω) :=
      (hd.comp measurable_fst).mul hr
    unfold stateLaw
    rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hr.aemeasurable]
    have hI : Measurable fun x : Fin m → ℝ => ∫⁻ y, G (runCells L (x, y) ω)
        ∂Measure.pi fun _ : Fin n => expMeasure (1 - z) := hr.lintegral_prod_right'
    have a : ∀ x : Fin m → ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp ((w - z) * ∑ k, x k))
        * G (runCells L (x, y) ω) ∂Measure.pi (fun _ : Fin n => expMeasure (1 - z))
        = ENNReal.ofReal (Real.exp ((w - z) * ∑ k, x k))
          * ∫⁻ y, G (runCells L (x, y) ω)
              ∂Measure.pi fun _ : Fin n => expMeasure (1 - z) := fun x =>
      lintegral_const_mul _ (hr.comp measurable_prodMk_left)
    simp only [a]
    have := lintegral_withDensity_eq_lintegral_mul
      (Measure.pi fun _ : Fin m => expMeasure w) hd hI
    simp only [Pi.mul_apply] at this
    rw [← this, hT, lintegral_smul_measure, smul_eq_mul]
  simp only [tilt]
  have hzz : IsProbabilityMeasure (stateLaw m n z (1 - z)) := by unfold stateLaw; infer_instance
  rw [lintegral_const_mul _ (hjm.lintegral_prod_right' (ν := stateLaw m n z (1 - z))),
    lintegral_runCells hz hz1 (by ring) (nodup_regionCells b) hGm]
  have hsnd : ∫⁻ s, G s ∂stateLaw m n z (1 - z)
      = ENNReal.ofReal ((1 - z) / (1 - w)) ^ n := by
    have hd : Measurable fun y : Fin n → ℝ =>
        ENNReal.ofReal (Real.exp ((w - z) * ∑ t, y t)) := by fun_prop
    unfold stateLaw
    rw [lintegral_prod _ hGm.aemeasurable]
    have hT := withDensity_exp_pi (k := n) (t := w - z) hz1 (by linarith)
    have e : 1 - z - (w - z) = 1 - w := by ring
    rw [e] at hT
    have hu : ∫⁻ y, ENNReal.ofReal (Real.exp ((w - z) * ∑ t, y t))
        ∂Measure.pi (fun _ : Fin n => expMeasure (1 - z))
          = ENNReal.ofReal ((1 - z) / (1 - w)) ^ n := by
      have := congrArg (fun μ : Measure (Fin n → ℝ) => μ Set.univ) hT
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using this
    simp only [hG, hu, lintegral_const, measure_univ, mul_one]
  rw [hsnd, hK, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity)]

end FiniteRangeExclusion.Tasep
