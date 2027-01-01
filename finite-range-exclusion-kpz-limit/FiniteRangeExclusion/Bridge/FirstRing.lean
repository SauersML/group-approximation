/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The first ring of finitely many clocks

For each of `n + 1` clocks a sequence of waiting times of the exponential law with rate one, each
with a uniform mark. The first ring is at an exponential time with rate `n + 1`, it is the ring of
a uniform clock, its mark is uniform, and what remains after it has the same law as at the start
(`lintegral_firstRing`). This is the lack of memory of the exponential law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FiniteRangeExclusion.Bridge

/-- A waiting time and a mark. -/
noncomputable def oneLaw : Measure (ℝ × unitInterval) := (expMeasure 1).prod volume

/-- The waiting times and marks of one clock. -/
noncomputable def clockSeq : Measure (ℕ → ℝ × unitInterval) :=
  Measure.infinitePi fun _ => oneLaw

/-- The waiting times and marks of `n + 1` clocks. -/
abbrev Waits (n : ℕ) : Type := Fin (n + 1) → ℕ → ℝ × unitInterval

/-- Their law. -/
noncomputable def waitLaw (n : ℕ) : Measure (Waits n) := Measure.pi fun _ => clockSeq

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure oneLaw := by unfold oneLaw; infer_instance

instance : IsProbabilityMeasure clockSeq := by unfold clockSeq; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (waitLaw n) := by unfold waitLaw; infer_instance

/-! ## One exponential waiting time -/

theorem lintegral_expMeasure {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(expMeasure 1) = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * g x := by
  have e : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [e, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal) hg,
    ← setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · simp [exponentialPDF_eq, hx, indicator_of_mem (mem_Ici.2 hx)]
  · simp [exponentialPDF_eq, hx, indicator_of_notMem (notMem_Ici.2 (not_le.1 hx))]

/-- **No memory.** -/
theorem lintegral_memoryless {g : ℝ → ℝ≥0∞} (hg : Measurable g) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x, (Ioi a).indicator (fun x => g (x - a)) x ∂(expMeasure 1) =
      ENNReal.ofReal (Real.exp (-a)) * ∫⁻ x, g x ∂(expMeasure 1) := by
  have hm : Measurable fun x => (Ioi a).indicator (fun x => g (x - a)) x :=
    (hg.comp (measurable_id.sub_const a)).indicator measurableSet_Ioi
  rw [lintegral_expMeasure hm, lintegral_expMeasure hg, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_const_mul _ (f := fun x : ℝ => (Ioi (0 : ℝ)).indicator
      (fun x => ENNReal.ofReal (Real.exp (-x)) * g x) x)
      (((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x))).mul hg).indicator
        measurableSet_Ioi),
    ← lintegral_add_right_eq_self _ a]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 < y
  · have h1 : y + a ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
    have h2 : y + a ∈ Ioi a := mem_Ioi.2 (by linarith)
    rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (mem_Ioi.2 hy),
      add_sub_cancel_right, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  · have h2 : y + a ∉ Ioi a := fun h => hy (by rw [mem_Ioi] at h; linarith)
    rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy), mul_zero]
    simp [indicator, h2]

/-- A waiting time above `a`, less `a`. -/
def lower (a : ℝ) (p : ℝ × unitInterval) : ℝ × unitInterval := (p.1 - a, p.2)

theorem measurable_lower (a : ℝ) : Measurable (lower a) :=
  (measurable_fst.sub_const a).prodMk measurable_snd

theorem map_lower {a : ℝ} (ha : 0 ≤ a) :
    (oneLaw.restrict {p | a < p.1}).map (lower a) = ENNReal.ofReal (Real.exp (-a)) • oneLaw := by
  have h1 : ((expMeasure 1).restrict (Ioi a)).map (fun x => x - a) =
      ENNReal.ofReal (Real.exp (-a)) • expMeasure 1 := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg (by fun_prop), lintegral_smul_measure,
      ← lintegral_indicator measurableSet_Ioi, lintegral_memoryless hg ha, smul_eq_mul]
  have h2 : oneLaw.restrict {p | a < p.1} =
      ((expMeasure 1).restrict (Ioi a)).prod (volume : Measure unitInterval) := by
    unfold oneLaw
    rw [Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext p
    simp
  have h3 : lower a = Prod.map (fun x => x - a) id := rfl
  rw [h2, h3, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, h1, Measure.map_id,
    Measure.prod_smul_left]
  rfl

/-- Several clocks at once: all first waiting times above `a`, each less `a`. -/
theorem lintegral_lower (n : ℕ) {a : ℝ} (ha : 0 ≤ a) {G : (Fin n → ℝ × unitInterval) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ w, {w : Fin n → ℝ × unitInterval | ∀ j, a < (w j).1}.indicator
        (fun w => G fun j => lower a (w j)) w ∂(Measure.pi fun _ => oneLaw) =
      ENNReal.ofReal (Real.exp (-a)) ^ n * ∫⁻ w, G w ∂(Measure.pi fun _ => oneLaw) := by
  have hS : MeasurableSet {p : ℝ × unitInterval | a < p.1} :=
    measurable_fst measurableSet_Ioi
  have hA : {w : Fin n → ℝ × unitInterval | ∀ j, a < (w j).1} =
      Set.univ.pi fun _ => {p | a < p.1} := by
    ext w; simp [Set.mem_pi]
  have hm : Measurable fun w : Fin n → ℝ × unitInterval => fun j => lower a (w j) :=
    Measurable.of_eval fun j => (measurable_lower a).comp (measurable_pi_apply j)
  have key : ((Measure.pi fun _ : Fin n => oneLaw).restrict
        (Set.univ.pi fun _ => {p | a < p.1})).map (fun w j => lower a (w j)) =
      ENNReal.ofReal (Real.exp (-a)) ^ n • Measure.pi fun _ : Fin n => oneLaw := by
    rw [Measure.restrict_pi_pi]
    have : ∀ j : Fin n, SigmaFinite
        ((oneLaw.restrict {p | a < p.1}).map (lower a)) := by
      intro _; rw [map_lower ha]
      have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-a)) • oneLaw) :=
        oneLaw.smul_finite ENNReal.ofReal_ne_top
      infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : Fin n => oneLaw.restrict {p | a < p.1})
      (f := fun _ => lower a) (fun _ => (measurable_lower a).aemeasurable)]
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [map_lower ha, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [lintegral_indicator (hA ▸ MeasurableSet.univ_pi fun _ => hS), hA, ← lintegral_map hG hm, key,
    lintegral_smul_measure, smul_eq_mul]

/-! ## Heads and tails -/

/-- Put a term in front of a sequence. -/
def cons (p : ℝ × unitInterval) (x : ℕ → ℝ × unitInterval) : ℕ → ℝ × unitInterval
  | 0 => p
  | m + 1 => x m

theorem measurable_cons :
    Measurable fun q : (ℝ × unitInterval) × (ℕ → ℝ × unitInterval) => cons q.1 q.2 := by
  refine Measurable.of_eval fun m => ?_
  cases m with
  | zero => exact measurable_fst
  | succ m => exact (measurable_pi_apply m).comp measurable_snd

theorem cons_head_tail (x : ℕ → ℝ × unitInterval) : cons (x 0) (fun m => x (m + 1)) = x := by
  funext m; cases m <;> rfl

theorem map_cons : (oneLaw.prod clockSeq).map (fun q => cons q.1 q.2) = clockSeq := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_cons (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  set s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  set A : Set (ℝ × unitInterval) := if 0 ∈ s then t 0 else Set.univ with hA
  have e : (fun q : (ℝ × unitInterval) × (ℕ → ℝ × unitInterval) => cons q.1 q.2) ⁻¹'
      (Set.pi s t) = A ×ˢ Set.pi s' (fun m => t (m + 1)) := by
    ext ⟨p, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, hs', hA,
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun m hm => h (m + 1) hm⟩
      split
      · exact h 0 ‹_›
      · trivial
    · rintro ⟨h0, h1⟩ m hm
      cases m with
      | zero => rw [if_pos hm] at h0; exact h0
      | succ m => exact h1 m hm
  have hbox : clockSeq (Set.pi s' fun m => t (m + 1)) = ∏ m ∈ s', oneLaw (t (m + 1)) :=
    Measure.infinitePi_pi _ fun m hm => ht (m + 1) (by simpa [hs'] using hm)
  rw [e, Measure.prod_prod, hbox]
  have hprod : ∏ m ∈ s', oneLaw (t (m + 1)) = ∏ m ∈ s.erase 0, oneLaw (t m) := by
    refine Finset.prod_bij (fun m _ => m + 1) (fun m hm => ?_) (fun _ _ _ _ h => by omega)
      (fun m hm => ?_) (fun _ _ => rfl)
    · simp only [hs', Finset.mem_preimage] at hm
      exact Finset.mem_erase.2 ⟨by omega, hm⟩
    · obtain ⟨h0, h1⟩ := Finset.mem_erase.1 hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact ⟨k, by simpa [hs'] using h1, rfl⟩
  rw [hprod, hA]
  split
  · exact Finset.mul_prod_erase s (fun m => oneLaw (t m)) ‹_›
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem ‹_›]

theorem lintegral_clockSeq {G : (ℕ → ℝ × unitInterval) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂clockSeq = ∫⁻ p, ∫⁻ x, G (cons p x) ∂clockSeq ∂oneLaw := by
  conv_lhs => rw [← map_cons]
  rw [lintegral_map hG measurable_cons,
    lintegral_prod (f := fun q => G (cons q.1 q.2)) (hG.comp measurable_cons).aemeasurable]

theorem measurable_consPi (n : ℕ) :
    Measurable fun q : (Fin n → ℝ × unitInterval) × (Fin n → ℕ → ℝ × unitInterval) =>
      fun j => cons (q.1 j) (q.2 j) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun m => ?_
  cases m with
  | zero => exact (measurable_pi_apply j).comp measurable_fst
  | succ m =>
    exact (measurable_pi_apply m).comp ((measurable_pi_apply j).comp measurable_snd)

/-- All clocks at once: heads and tails are independent. -/
theorem map_cons_pi (n : ℕ) :
    ((Measure.pi fun _ : Fin n => oneLaw).prod (Measure.pi fun _ : Fin n => clockSeq)).map
        (fun q j => cons (q.1 j) (q.2 j)) = Measure.pi fun _ : Fin n => clockSeq := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (ℝ × unitInterval)
    (ℕ → ℝ × unitInterval) (Fin n) (fun _ => oneLaw) (fun _ => clockSeq)).symm
  set g : (Fin n → (ℝ × unitInterval) × (ℕ → ℝ × unitInterval)) → Fin n → ℕ → ℝ × unitInterval :=
    fun z j => cons (z j).1 (z j).2 with hg
  have hgm : Measurable g := Measurable.of_eval fun j =>
    measurable_cons.comp (measurable_pi_apply j)
  have e : (fun q : (Fin n → ℝ × unitInterval) × (Fin n → ℕ → ℝ × unitInterval) =>
      fun j => cons (q.1 j) (q.2 j)) = g ∘ (MeasurableEquiv.arrowProdEquivProdArrow
        (ℝ × unitInterval) (ℕ → ℝ × unitInterval) (Fin n)).symm := rfl
  rw [e, ← Measure.map_map hgm (MeasurableEquiv.measurable _), h1.map_eq, hg]
  have : ∀ j : Fin n, SigmaFinite ((oneLaw.prod clockSeq).map
      fun q => cons q.1 q.2) := by
    intro _; rw [map_cons]; infer_instance
  rw [Measure.pi_map_pi (μ := fun _ : Fin n => oneLaw.prod clockSeq)
    (f := fun _ q => cons q.1 q.2) (fun _ => measurable_cons.aemeasurable), map_cons]

/-! ## The first ring -/

variable {n : ℕ}

/-- What remains after the first ring, which is the ring of clock `e`: that clock moves on to its
next waiting time, and all other waiting times are shorter by the time of the ring. -/
def after (e : Fin (n + 1)) (ω : Waits n) : Waits n :=
  e.insertNth (α := fun _ => ℕ → ℝ × unitInterval) (fun m => ω e (m + 1))
    fun j => cons (lower (ω e 0).1 (ω (e.succAbove j) 0)) fun m => ω (e.succAbove j) (m + 1)

theorem measurable_after (e : Fin (n + 1)) : Measurable (after (n := n) e) := by
  refine Measurable.of_eval fun k => ?_
  have h0 : ∀ k : Fin (n + 1), Measurable fun ω : Waits n => fun m => ω k (m + 1) := fun k =>
    Measurable.of_eval fun m => (measurable_pi_apply (m + 1)).comp (measurable_pi_apply k)
  rcases eq_or_ne k e with h | h
  · subst h
    simp only [after, Fin.insertNth_apply_same]
    exact h0 k
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    simp only [after, Fin.insertNth_apply_succAbove]
    refine measurable_cons.comp (f := fun ω : Waits n =>
      (lower (ω e 0).1 (ω (e.succAbove j) 0), fun m => ω (e.succAbove j) (m + 1))) ?_
    refine Measurable.prodMk ?_ (h0 _)
    have h1 : ∀ k : Fin (n + 1), Measurable fun ω : Waits n => ω k 0 := fun k =>
      (measurable_pi_apply 0).comp (measurable_pi_apply k)
    exact ((h1 _).fst.sub (h1 e).fst).prodMk (h1 _).snd

/-- The clock `e` rings before all others. -/
def FirstIs (e : Fin (n + 1)) (ω : Waits n) : Prop :=
  ∀ j : Fin n, (ω e 0).1 < (ω (e.succAbove j) 0).1

theorem measurableSet_firstIs (e : Fin (n + 1)) : MeasurableSet {ω : Waits n | FirstIs e ω} := by
  have h1 : ∀ k : Fin (n + 1), Measurable fun ω : Waits n => (ω k 0).1 := fun k =>
    ((measurable_pi_apply 0).comp (measurable_pi_apply k)).fst
  simp only [FirstIs, setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt (h1 e) (h1 _)

/-- **The first ring.** -/
theorem lintegral_firstRing (e : Fin (n + 1))
    {G : ℝ × unitInterval × Waits n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, {ω | FirstIs e ω}.indicator (fun ω => G ((ω e 0).1, (ω e 0).2, after e ω)) ω
        ∂(waitLaw n) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n + 1) * x))) *
        ∫⁻ u, ∫⁻ ω, G (x, u, ω) ∂(waitLaw n) := by
  -- split off the clock `e`
  have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => clockSeq) e).symm
  set F : Waits n → ℝ≥0∞ := {ω | FirstIs e ω}.indicator
    (fun ω => G ((ω e 0).1, (ω e 0).2, after e ω)) with hF
  have hFm : Measurable F := by
    refine Measurable.indicator (hG.comp ?_) (measurableSet_firstIs e)
    have h1 : Measurable fun ω : Waits n => ω e 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply e)
    exact h1.fst.prodMk (h1.snd.prodMk (measurable_after e))
  set Φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ → ℝ × unitInterval) e).symm
    with hΦ
  have e1 : ∫⁻ ω, F ω ∂(waitLaw n) =
      ∫⁻ z, F (Φ z) ∂(clockSeq.prod (Measure.pi fun _ : Fin n => clockSeq)) := by
    unfold waitLaw
    rw [← hsplit.map_eq, lintegral_map hFm Φ.measurable]
  rw [e1, lintegral_prod (f := fun z => F (Φ z)) (hFm.comp Φ.measurable).aemeasurable,
    lintegral_clockSeq (G := fun y => ∫⁻ r, F (Φ (y, r)) ∂(Measure.pi fun _ : Fin n => clockSeq))
      ((hFm.comp Φ.measurable).lintegral_prod_right')]
  -- the other clocks
  have inner : ∀ p : ℝ × unitInterval, 0 ≤ p.1 → ∀ y : ℕ → ℝ × unitInterval,
      ∫⁻ r, F (Φ (cons p y, r)) ∂(Measure.pi fun _ : Fin n => clockSeq) =
        ENNReal.ofReal (Real.exp (-p.1)) ^ n *
          ∫⁻ r, G (p.1, p.2, Φ (y, r)) ∂(Measure.pi fun _ : Fin n => clockSeq) := by
    intro p hp y
    have hFe : ∀ (h : Fin n → ℝ × unitInterval) (t : Fin n → ℕ → ℝ × unitInterval),
        F (Φ (cons p y, fun j => cons (h j) (t j))) =
          {h : Fin n → ℝ × unitInterval | ∀ j, p.1 < (h j).1}.indicator
            (fun h => G (p.1, p.2, Φ (y, fun j => cons (lower p.1 (h j)) (t j)))) h := by
      intro h t
      have a0 : Φ (cons p y, fun j => cons (h j) (t j)) e = cons p y := by
        simp [hΦ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      have a1 : ∀ j, Φ (cons p y, fun j => cons (h j) (t j)) (e.succAbove j) = cons (h j) (t j) := by
        intro j
        simp [hΦ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      have a2 : after e (Φ (cons p y, fun j => cons (h j) (t j))) =
          Φ (y, fun j => cons (lower p.1 (h j)) (t j)) := by
        unfold after
        simp only [a0, a1]
        rfl
      have a3 : FirstIs e (Φ (cons p y, fun j => cons (h j) (t j))) ↔ ∀ j, p.1 < (h j).1 := by
        unfold FirstIs
        simp only [a0, a1]
        rfl
      simp only [hF, indicator, mem_setOf_eq, a3, a0, a2]
      rfl
    have hΦm : Measurable fun r : Fin n → ℕ → ℝ × unitInterval => Φ (y, r) :=
      Φ.measurable.comp measurable_prodMk_left
    have hΦc : Measurable fun r : Fin n → ℕ → ℝ × unitInterval => Φ (cons p y, r) :=
      Φ.measurable.comp measurable_prodMk_left
    have hc : Measurable fun q : (Fin n → ℝ × unitInterval) × (Fin n → ℕ → ℝ × unitInterval) =>
        fun j => cons (q.1 j) (q.2 j) := measurable_consPi n
    have split : ∀ H : (Fin n → ℕ → ℝ × unitInterval) → ℝ≥0∞, Measurable H →
        ∫⁻ r, H r ∂(Measure.pi fun _ : Fin n => clockSeq) =
          ∫⁻ t, ∫⁻ h, H (fun j => cons (h j) (t j)) ∂(Measure.pi fun _ : Fin n => oneLaw)
            ∂(Measure.pi fun _ : Fin n => clockSeq) := by
      intro H hH
      conv_lhs => rw [← map_cons_pi n]
      rw [lintegral_map hH hc]
      exact lintegral_prod_symm (f := fun q : (Fin n → ℝ × unitInterval) ×
        (Fin n → ℕ → ℝ × unitInterval) => H fun j => cons (q.1 j) (q.2 j))
        (hH.comp hc).aemeasurable
    have hGm : Measurable fun r : Fin n → ℕ → ℝ × unitInterval => G (p.1, p.2, Φ (y, r)) :=
      hG.comp (measurable_const.prodMk (measurable_const.prodMk hΦm))
    rw [split (fun r => F (Φ (cons p y, r))) (hFm.comp hΦc),
      split (fun r => G (p.1, p.2, Φ (y, r))) hGm,
      ← lintegral_const_mul _ (f := fun t : Fin n → ℕ → ℝ × unitInterval =>
        ∫⁻ h, G (p.1, p.2, Φ (y, fun j => cons (h j) (t j)))
          ∂(Measure.pi fun _ : Fin n => oneLaw))]
    · refine lintegral_congr fun t => ?_
      simp only [hFe]
      exact lintegral_lower n hp
        (G := fun h => G (p.1, p.2, Φ (y, fun j => cons (h j) (t j))))
        (hGm.comp (hc.comp (measurable_id.prodMk measurable_const)))
    · exact Measurable.lintegral_prod_left'
        (f := fun q : (Fin n → ℝ × unitInterval) × (Fin n → ℕ → ℝ × unitInterval) =>
          G (p.1, p.2, Φ (y, fun j => cons (q.1 j) (q.2 j)))) (hGm.comp hc)
  -- put the clock `e` back
  have back : ∀ (x : ℝ) (u : unitInterval),
      ∫⁻ y, ∫⁻ r, G (x, u, Φ (y, r)) ∂(Measure.pi fun _ : Fin n => clockSeq) ∂clockSeq =
        ∫⁻ ω, G (x, u, ω) ∂(waitLaw n) := by
    intro x u
    have hm : Measurable fun ω : Waits n => G (x, u, ω) :=
      hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    unfold waitLaw
    rw [← hsplit.map_eq, lintegral_map hm Φ.measurable]
    exact (lintegral_prod (f := fun z => G (x, u, Φ z))
      (hm.comp Φ.measurable).aemeasurable).symm
  have hI : Measurable fun q : (ℝ × unitInterval) × (ℕ → ℝ × unitInterval) =>
      ∫⁻ r, F (Φ (cons q.1 q.2, r)) ∂(Measure.pi fun _ : Fin n => clockSeq) :=
    ((hFm.comp Φ.measurable).lintegral_prod_right').comp measurable_cons
  have hJm : Measurable fun q : (ℝ × unitInterval) × (ℕ → ℝ × unitInterval) =>
      ∫⁻ r, G (q.1.1, q.1.2, Φ (q.2, r)) ∂(Measure.pi fun _ : Fin n => clockSeq) :=
    Measurable.lintegral_prod_right'
      (f := fun z : ((ℝ × unitInterval) × (ℕ → ℝ × unitInterval)) ×
          (Fin n → ℕ → ℝ × unitInterval) => G (z.1.1.1, z.1.1.2, Φ (z.1.2, z.2)))
      (hG.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk
        (Φ.measurable.comp (measurable_fst.snd.prodMk measurable_snd)))))
  have hK : Measurable fun q : ℝ × unitInterval => ∫⁻ ω, G (q.1, q.2, ω) ∂(waitLaw n) :=
    Measurable.lintegral_prod_right'
      (f := fun z : (ℝ × unitInterval) × Waits n => G (z.1.1, z.1.2, z.2))
      (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  set H : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-x)) ^ n *
    ∫⁻ u, ∫⁻ ω, G (x, u, ω) ∂(waitLaw n) with hH
  have hHm : Measurable H :=
    ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x))).pow_const n).mul
      (Measurable.lintegral_prod_right'
        (f := fun q : ℝ × unitInterval => ∫⁻ ω, G (q.1, q.2, ω) ∂(waitLaw n)) hK)
  have pos : ∀ᵐ p ∂oneLaw, 0 ≤ p.1 := by
    have h0 : ∀ᵐ x ∂(expMeasure 1), (0 : ℝ) ≤ x := by
      rw [ae_iff]
      have hs : MeasurableSet {x : ℝ | ¬ 0 ≤ x} := (measurableSet_le measurable_const
        measurable_id).compl
      rw [← lintegral_indicator_one hs, lintegral_expMeasure (measurable_one.indicator hs),
        setLIntegral_congr_fun measurableSet_Ioi (g := 0), lintegral_zero_fun]
      intro x hx
      have : x ∉ {x : ℝ | ¬ 0 ≤ x} := fun h => h (le_of_lt hx)
      simp only [indicator_of_notMem this, mul_zero, Pi.zero_apply]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have main : ∫⁻ p, ∫⁻ y, ∫⁻ r, F (Φ (cons p y, r)) ∂(Measure.pi fun _ : Fin n => clockSeq)
        ∂clockSeq ∂oneLaw = ∫⁻ p, ENNReal.ofReal (Real.exp (-p.1)) ^ n *
          ∫⁻ ω, G (p.1, p.2, ω) ∂(waitLaw n) ∂oneLaw := by
    refine lintegral_congr_ae (pos.mono fun p hp => ?_)
    simp only [inner p hp]
    rw [lintegral_const_mul _ (f := fun y => ∫⁻ r, G (p.1, p.2, Φ (y, r))
      ∂(Measure.pi fun _ : Fin n => clockSeq)) (hJm.comp measurable_prodMk_left), back]
  have hbig : Measurable fun p : ℝ × unitInterval => ENNReal.ofReal (Real.exp (-p.1)) ^ n *
      ∫⁻ ω, G (p.1, p.2, ω) ∂(waitLaw n) :=
    (((by fun_prop : Measurable fun p : ℝ × unitInterval => Real.exp (-p.1))
      ).ennreal_ofReal.pow_const n).mul hK
  rw [main]
  unfold oneLaw
  rw [lintegral_prod (f := fun p : ℝ × unitInterval => ENNReal.ofReal (Real.exp (-p.1)) ^ n *
    ∫⁻ ω, G (p.1, p.2, ω) ∂(waitLaw n)) hbig.aemeasurable]
  have hu : ∀ x : ℝ, ∫⁻ u : unitInterval, ENNReal.ofReal (Real.exp (-x)) ^ n *
      ∫⁻ ω, G (x, u, ω) ∂(waitLaw n) = H x := fun x =>
    lintegral_const_mul _ (f := fun u : unitInterval => ∫⁻ ω, G (x, u, ω) ∂(waitLaw n))
      (hK.comp measurable_prodMk_left)
  simp only [hu]
  rw [lintegral_expMeasure hHm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have e : Real.exp (-((n + 1) * x)) = Real.exp (-x) * Real.exp (-x) ^ n := by
    rw [← pow_succ', ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hH, e]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le, mul_assoc]

end FiniteRangeExclusion.Bridge
