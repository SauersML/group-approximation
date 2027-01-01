/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.FirstRing

/-!
# The rings up to a time

`Hist d l ω` says that up to time `d` the clocks in `l` ring, in this order, and no other ring
happens. `lintegral_hist` gives the law: the probability is `e^{-(n+1)d} d^{|l|} / |l|!`, the marks
are independent and uniform, and what remains after time `d` has the same law as at the start and
is independent of the past. This is the Poisson process and its Markov property.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

namespace FiniteRangeExclusion.Bridge

variable {n : ℕ}

/-- Up to time `d` the clocks `l` ring, in this order. -/
def Hist : ℝ → List (Fin (n + 1)) → Waits n → Prop
  | d, [], ω => ∀ k, d < (ω k 0).1
  | d, k :: l, ω => FirstIs k ω ∧ (ω k 0).1 ≤ d ∧ Hist (d - (ω k 0).1) l (after k ω)

/-- The marks of these rings. -/
def marks : List (Fin (n + 1)) → Waits n → List unitInterval
  | [], _ => []
  | k :: l, ω => (ω k 0).2 :: marks l (after k ω)

/-- What remains after time `d`, if the rings up to then are `l`. -/
def rest : ℝ → List (Fin (n + 1)) → Waits n → Waits n
  | d, [], ω => fun k => cons (lower d (ω k 0)) fun m => ω k (m + 1)
  | d, k :: l, ω => rest (d - (ω k 0).1) l (after k ω)

/-- The integral over `m` independent uniform marks. -/
noncomputable def markInt : ℕ → (List unitInterval → ℝ≥0∞) → ℝ≥0∞
  | 0, g => g []
  | m + 1, g => ∫⁻ u, markInt m fun v => g (u :: v)

/-! ## Measurability -/

theorem measurable_wait (k : Fin (n + 1)) : Measurable fun ω : Waits n => (ω k 0).1 :=
  ((measurable_pi_apply 0).comp (measurable_pi_apply k)).fst

theorem measurable_mark (k : Fin (n + 1)) : Measurable fun ω : Waits n => (ω k 0).2 :=
  ((measurable_pi_apply 0).comp (measurable_pi_apply k)).snd

theorem measurableSet_hist (l : List (Fin (n + 1))) :
    MeasurableSet {p : ℝ × Waits n | Hist p.1 l p.2} := by
  induction l with
  | nil =>
    simp only [Hist, setOf_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_lt measurable_fst ((measurable_wait k).comp measurable_snd)
  | cons k l ih =>
    have hm : Measurable fun p : ℝ × Waits n => (p.1 - (p.2 k 0).1, after k p.2) :=
      (measurable_fst.sub ((measurable_wait k).comp measurable_snd)).prodMk
        ((measurable_after k).comp measurable_snd)
    exact ((measurable_snd (measurableSet_firstIs k)).inter
      (measurableSet_le ((measurable_wait k).comp measurable_snd) measurable_fst)).inter (hm ih) |>
        fun h => by
          convert h using 1
          ext p
          simp [Hist, and_assoc]

theorem measurableSet_histAt (d : ℝ) (l : List (Fin (n + 1))) :
    MeasurableSet {ω : Waits n | Hist d l ω} :=
  measurable_prodMk_left (x := d) (measurableSet_hist l)

theorem measurable_rest (l : List (Fin (n + 1))) :
    Measurable fun p : ℝ × Waits n => rest p.1 l p.2 := by
  induction l with
  | nil =>
    refine Measurable.of_eval fun k => ?_
    refine measurable_cons.comp (f := fun p : ℝ × Waits n =>
      (lower p.1 (p.2 k 0), fun m => p.2 k (m + 1))) ?_
    have h0 : Measurable fun p : ℝ × Waits n => p.2 k 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply k).comp measurable_snd)
    refine ((h0.fst.sub measurable_fst).prodMk h0.snd).prodMk ?_
    exact Measurable.of_eval fun m =>
      ((measurable_pi_apply (m + 1)).comp (measurable_pi_apply k)).comp measurable_snd
  | cons k l ih =>
    exact ih.comp ((measurable_fst.sub ((measurable_wait k).comp measurable_snd)).prodMk
      ((measurable_after k).comp measurable_snd))

/-- A function of the marks that the induction can carry. -/
def MarkMeasurable (m : ℕ) (g : List unitInterval → ℝ≥0∞) : Prop :=
  Measurable fun v : Fin m → unitInterval => g (List.ofFn v)

theorem MarkMeasurable.tail {m : ℕ} {g : List unitInterval → ℝ≥0∞} (hg : MarkMeasurable (m + 1) g)
    (u : unitInterval) : MarkMeasurable m fun v => g (u :: v) := by
  have : Measurable fun v : Fin m → unitInterval => (Fin.cons u v : Fin (m + 1) → unitInterval) := by
    refine Measurable.of_eval fun i => ?_
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => simpa using measurable_pi_apply i
  have h := hg.comp this
  simpa [MarkMeasurable, Function.comp_def, List.ofFn_succ] using h

theorem measurable_marks (l : List (Fin (n + 1))) {g : List unitInterval → ℝ≥0∞}
    (hg : MarkMeasurable l.length g) : Measurable fun ω : Waits n => g (marks l ω) := by
  have : ∀ l : List (Fin (n + 1)), ∃ f : Waits n → Fin l.length → unitInterval,
      Measurable f ∧ ∀ ω, marks l ω = List.ofFn (f ω) := by
    intro l
    induction l with
    | nil => exact ⟨fun _ i => i.elim0, Measurable.of_eval fun i => i.elim0, fun _ => rfl⟩
    | cons k l ih =>
      obtain ⟨f, hf, e⟩ := ih
      refine ⟨fun ω => Fin.cons (ω k 0).2 (f (after k ω)), ?_, fun ω => ?_⟩
      · refine Measurable.of_eval fun i => ?_
        cases i using Fin.cases with
        | zero => exact measurable_mark k
        | succ i => exact (measurable_pi_apply i).comp (hf.comp (measurable_after k))
      · rw [List.ofFn_succ]
        simp only [marks, Fin.cons_zero, Fin.cons_succ, e]
  obtain ⟨f, hf, e⟩ := this l
  simp only [e]
  exact hg.comp hf

/-- Jointly with other variables. -/
theorem markInt_const_mul (c : ℝ≥0∞) (hc : c ≠ ∞) (m : ℕ) (g : List unitInterval → ℝ≥0∞) :
    markInt m (fun v => c * g v) = c * markInt m g := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    simp only [markInt, ih]
    exact lintegral_const_mul' c _ hc

/-! ## No ring -/

theorem lintegral_none {d : ℝ} (hd : 0 ≤ d) {G : Waits n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, {ω | ∀ k, d < (ω k 0).1}.indicator (fun ω => G (rest d [] ω)) ω ∂(waitLaw n) =
      ENNReal.ofReal (Real.exp (-d)) ^ (n + 1) * ∫⁻ ω, G ω ∂(waitLaw n) := by
  have hc : Measurable fun q : (Fin (n + 1) → ℝ × unitInterval) ×
      (Fin (n + 1) → ℕ → ℝ × unitInterval) => fun j => cons (q.1 j) (q.2 j) :=
    measurable_consPi (n + 1)
  have split : ∀ H : Waits n → ℝ≥0∞, Measurable H → ∫⁻ ω, H ω ∂(waitLaw n) =
      ∫⁻ t, ∫⁻ h, H (fun j => cons (h j) (t j)) ∂(Measure.pi fun _ : Fin (n + 1) => oneLaw)
        ∂(Measure.pi fun _ : Fin (n + 1) => clockSeq) := by
    intro H hH
    unfold waitLaw
    conv_lhs => rw [← map_cons_pi (n + 1)]
    rw [lintegral_map hH hc]
    exact lintegral_prod_symm (f := fun q : (Fin (n + 1) → ℝ × unitInterval) ×
      (Fin (n + 1) → ℕ → ℝ × unitInterval) => H fun j => cons (q.1 j) (q.2 j))
      (hH.comp hc).aemeasurable
  have hr : Measurable fun ω : Waits n => G (rest d [] ω) :=
    hG.comp ((measurable_rest []).comp (measurable_prodMk_left (x := d)))
  have hS : MeasurableSet {ω : Waits n | ∀ k, d < (ω k 0).1} := measurableSet_histAt d []
  rw [split _ (hr.indicator hS), split G hG,
    ← lintegral_const_mul _ (f := fun t : Fin (n + 1) → ℕ → ℝ × unitInterval =>
      ∫⁻ h, G (fun j => cons (h j) (t j)) ∂(Measure.pi fun _ : Fin (n + 1) => oneLaw))
      (Measurable.lintegral_prod_left' (f := fun q : (Fin (n + 1) → ℝ × unitInterval) ×
        (Fin (n + 1) → ℕ → ℝ × unitInterval) => G fun j => cons (q.1 j) (q.2 j)) (hG.comp hc))]
  refine lintegral_congr fun t => ?_
  have e : ∀ h : Fin (n + 1) → ℝ × unitInterval,
      {ω : Waits n | ∀ k, d < (ω k 0).1}.indicator (fun ω => G (rest d [] ω))
          (fun j => cons (h j) (t j)) =
        {h : Fin (n + 1) → ℝ × unitInterval | ∀ k, d < (h k).1}.indicator
          (fun h => G fun j => cons (lower d (h j)) (t j)) h := by
    intro h
    rfl
  simp only [e]
  exact lintegral_lower (n + 1) hd (G := fun h => G fun j => cons (h j) (t j))
    (hG.comp (hc.comp (measurable_id.prodMk measurable_const)))

/-! ## The law of the rings -/

/-- The weight of `m` given rings in a time `d`. -/
noncomputable def weightOf (n : ℕ) (d : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-((n + 1) * d)) * d ^ m / m !

theorem lintegral_weight (d : ℝ) (hd : 0 ≤ d) (m : ℕ) :
    ∫⁻ x in Ioi (0 : ℝ), (Iic d).indicator (fun x => ENNReal.ofReal
        (Real.exp (-((n + 1) * x)) * weightOf n (d - x) m)) x =
      ENNReal.ofReal (weightOf n d (m + 1)) := by
  have e : ∀ x : ℝ, Real.exp (-((n + 1) * x)) * weightOf n (d - x) m =
      Real.exp (-((n + 1) * d)) / m ! * (d - x) ^ m := by
    intro x
    have : Real.exp (-((n + 1) * x)) * Real.exp (-((n + 1) * (d - x))) =
        Real.exp (-((n + 1) * d)) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold weightOf
    rw [← this]
    ring
  simp only [e]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  have hcont : Continuous fun x : ℝ => Real.exp (-((n + 1) * d)) / m ! * (d - x) ^ m := by
    fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc)]
  · congr 1
    rw [← intervalIntegral.integral_of_le hd, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ m), sub_self, sub_zero, integral_pow]
    unfold weightOf
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have : 0 ≤ d - x := sub_nonneg.2 hx.2
    positivity

/-- **The rings up to time `d`**, and what comes after. -/
theorem lintegral_hist (l : List (Fin (n + 1))) {d : ℝ} (hd : 0 ≤ d)
    {g : List unitInterval → ℝ≥0∞} (hg : MarkMeasurable l.length g)
    {G : Waits n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, {ω | Hist d l ω}.indicator (fun ω => g (marks l ω) * G (rest d l ω)) ω ∂(waitLaw n) =
      ENNReal.ofReal (weightOf n d l.length) * markInt l.length g *
        ∫⁻ ω, G ω ∂(waitLaw n) := by
  induction l generalizing d g with
  | nil =>
    have e : ENNReal.ofReal (weightOf n d 0) = ENNReal.ofReal (Real.exp (-d)) ^ (n + 1) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      unfold weightOf
      simp
    have hi : ∀ ω : Waits n, {ω | Hist d [] ω}.indicator
        (fun ω => g (marks [] ω) * G (rest d [] ω)) ω =
        g [] * {ω : Waits n | ∀ k, d < (ω k 0).1}.indicator (fun ω => G (rest d [] ω)) ω := by
      intro ω
      by_cases h : ω ∈ {ω : Waits n | Hist d [] ω}
      · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ {ω : Waits n | ∀ k, d < (ω k 0).1} from h)]
        rfl
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show ω ∉ {ω : Waits n | ∀ k, d < (ω k 0).1} from h), mul_zero]
    have hm : Measurable fun ω : Waits n =>
        {ω : Waits n | ∀ k, d < (ω k 0).1}.indicator (fun ω => G (rest d [] ω)) ω :=
      (hG.comp ((measurable_rest []).comp
        (measurable_prodMk_left (x := d)))).indicator (measurableSet_histAt d [])
    simp only [hi, List.length_nil, markInt, e]
    rw [lintegral_const_mul _ hm, lintegral_none hd hG]
    ring
  | cons k l ih =>
    set m := l.length with hm
    -- the integrand as a function of the first ring and of what remains
    set G' : ℝ × unitInterval × Waits n → ℝ≥0∞ := fun q =>
      {q : ℝ × unitInterval × Waits n | q.1 ≤ d ∧ Hist (d - q.1) l q.2.2}.indicator
        (fun q => g (q.2.1 :: marks l q.2.2) * G (rest (d - q.1) l q.2.2)) q with hG'
    obtain ⟨f, hf, ef⟩ : ∃ f : Waits n → Fin m → unitInterval,
        Measurable f ∧ ∀ ω, marks l ω = List.ofFn (f ω) := by
      clear ih hg hG' G' hm
      have : ∀ l : List (Fin (n + 1)), ∃ f : Waits n → Fin l.length → unitInterval,
          Measurable f ∧ ∀ ω, marks l ω = List.ofFn (f ω) := by
        intro l
        induction l with
        | nil => exact ⟨fun _ i => i.elim0, Measurable.of_eval fun i => i.elim0, fun _ => rfl⟩
        | cons k l ih =>
          obtain ⟨f, hf, e⟩ := ih
          refine ⟨fun ω => Fin.cons (ω k 0).2 (f (after k ω)), ?_, fun ω => ?_⟩
          · refine Measurable.of_eval fun i => ?_
            cases i using Fin.cases with
            | zero => exact measurable_mark k
            | succ i => exact (measurable_pi_apply i).comp (hf.comp (measurable_after k))
          · rw [List.ofFn_succ]
            simp only [marks, Fin.cons_zero, Fin.cons_succ, e]
      exact this l
    have hcons : Measurable fun p : unitInterval × (Fin m → unitInterval) =>
        g (p.1 :: List.ofFn p.2) := by
      have : Measurable fun p : unitInterval × (Fin m → unitInterval) =>
          (Fin.cons p.1 p.2 : Fin (m + 1) → unitInterval) := by
        refine Measurable.of_eval fun i => ?_
        cases i using Fin.cases with
        | zero => exact measurable_fst
        | succ i => exact (measurable_pi_apply i).comp measurable_snd
      have h := Measurable.comp (show MarkMeasurable (m + 1) g from hg) this
      simpa [Function.comp_def, List.ofFn_succ] using h
    have hG'm : Measurable G' := by
      have h1 : Measurable fun q : ℝ × unitInterval × Waits n => (d - q.1, q.2.2) :=
        (measurable_const.sub measurable_fst).prodMk measurable_snd.snd
      refine Measurable.indicator ?_ ((measurableSet_le measurable_fst measurable_const).inter
        (h1 (measurableSet_hist l)))
      refine Measurable.mul ?_ (hG.comp ((measurable_rest l).comp h1))
      simp only [ef]
      exact hcons.comp (measurable_snd.fst.prodMk (hf.comp measurable_snd.snd))
    have split : ∀ ω : Waits n, {ω | Hist d (k :: l) ω}.indicator
        (fun ω => g (marks (k :: l) ω) * G (rest d (k :: l) ω)) ω =
        {ω | FirstIs k ω}.indicator (fun ω => G' ((ω k 0).1, (ω k 0).2, after k ω)) ω := by
      intro ω
      by_cases h : ω ∈ {ω : Waits n | Hist d (k :: l) ω}
      · rw [indicator_of_mem h]
        obtain ⟨hf, hle, hr⟩ := h
        rw [indicator_of_mem (show ω ∈ {ω : Waits n | FirstIs k ω} from hf)]
        simp only [hG']
        rw [indicator_of_mem (show ((ω k 0).1, (ω k 0).2, after k ω) ∈
          {q : ℝ × unitInterval × Waits n | q.1 ≤ d ∧ Hist (d - q.1) l q.2.2} from ⟨hle, hr⟩)]
        rfl
      · rw [indicator_of_notMem h]
        by_cases hf : FirstIs k ω
        · rw [indicator_of_mem (show ω ∈ {ω : Waits n | FirstIs k ω} from hf)]
          simp only [hG']
          rw [indicator_of_notMem]
          exact fun c => h ⟨hf, c.1, c.2⟩
        · rw [indicator_of_notMem (show ω ∉ {ω : Waits n | FirstIs k ω} from hf)]
    simp only [split]
    rw [lintegral_firstRing k hG'm]
    have inner : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n + 1) * x))) *
          ∫⁻ u, ∫⁻ ω, G' (x, u, ω) ∂(waitLaw n) =
        (Iic d).indicator (fun x => ENNReal.ofReal
          (Real.exp (-((n + 1) * x)) * weightOf n (d - x) m)) x *
        (markInt (m + 1) g * ∫⁻ ω, G ω ∂(waitLaw n)) := by
      intro x _
      by_cases hx : x ≤ d
      · have hd' : 0 ≤ d - x := sub_nonneg.2 hx
        have hI : ∀ u : unitInterval, ∫⁻ ω, G' (x, u, ω) ∂(waitLaw n) =
            ENNReal.ofReal (weightOf n (d - x) m) * markInt m (fun v => g (u :: v)) *
              ∫⁻ ω, G ω ∂(waitLaw n) := by
          intro u
          rw [← ih hd' (MarkMeasurable.tail (m := m) hg u)]
          refine lintegral_congr fun ω => ?_
          simp only [hG']
          by_cases hh : Hist (d - x) l ω
          · rw [indicator_of_mem (show (x, u, ω) ∈
              {q : ℝ × unitInterval × Waits n | q.1 ≤ d ∧ Hist (d - q.1) l q.2.2} from ⟨hx, hh⟩),
              indicator_of_mem (show ω ∈ {ω : Waits n | Hist (d - x) l ω} from hh)]
          · rw [indicator_of_notMem (show (x, u, ω) ∉
              {q : ℝ × unitInterval × Waits n | q.1 ≤ d ∧ Hist (d - q.1) l q.2.2} from
                fun c => hh c.2),
              indicator_of_notMem (show ω ∉ {ω : Waits n | Hist (d - x) l ω} from hh)]
        have hmi : Measurable fun u : unitInterval => markInt m fun v => g (u :: v) := by
          have : ∀ (j : ℕ) (H : unitInterval → List unitInterval → ℝ≥0∞),
              Measurable (fun p : unitInterval × (Fin j → unitInterval) =>
                H p.1 (List.ofFn p.2)) → Measurable fun u => markInt j (H u) := by
            intro j
            induction j with
            | zero =>
              intro H hH
              have := hH.comp (f := fun u : unitInterval => (u, (fun i => i.elim0 : Fin 0 → _)))
                (measurable_id.prodMk measurable_const)
              simpa [markInt, Function.comp_def] using this
            | succ j ihj =>
              intro H hH
              have key : Measurable fun p : unitInterval × unitInterval =>
                  markInt j (fun v => H p.1 (p.2 :: v)) := by
                have gen : ∀ (i : ℕ) {Z : Type} [MeasurableSpace Z]
                    (H : Z → List unitInterval → ℝ≥0∞),
                    Measurable (fun p : Z × (Fin i → unitInterval) => H p.1 (List.ofFn p.2)) →
                    Measurable fun z => markInt i (H z) := by
                  intro i
                  induction i with
                  | zero =>
                    intro Z _ H hH
                    have := hH.comp (f := fun z : Z => (z, (fun i => i.elim0 : Fin 0 → _)))
                      (measurable_id.prodMk measurable_const)
                    simpa [markInt, Function.comp_def] using this
                  | succ i ihi =>
                    intro Z _ H hH
                    simp only [markInt]
                    refine Measurable.lintegral_prod_right'
                      (f := fun p : Z × unitInterval => markInt i fun v => H p.1 (p.2 :: v)) ?_
                    refine ihi (Z := Z × unitInterval) (fun p v => H p.1 (p.2 :: v)) ?_
                    have hc : Measurable fun q : (Z × unitInterval) × (Fin i → unitInterval) =>
                        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (i + 1) → unitInterval)) := by
                      refine measurable_fst.fst.prodMk (Measurable.of_eval fun a => ?_)
                      cases a using Fin.cases with
                      | zero => exact measurable_fst.snd
                      | succ a => exact (measurable_pi_apply a).comp measurable_snd
                    have := hH.comp hc
                    simpa [Function.comp_def, List.ofFn_succ] using this
                refine gen j (Z := unitInterval × unitInterval) (fun p v => H p.1 (p.2 :: v)) ?_
                have hc : Measurable fun q : (unitInterval × unitInterval) ×
                    (Fin j → unitInterval) =>
                    (q.1.1, (Fin.cons q.1.2 q.2 : Fin (j + 1) → unitInterval)) := by
                  refine measurable_fst.fst.prodMk (Measurable.of_eval fun a => ?_)
                  cases a using Fin.cases with
                  | zero => exact measurable_fst.snd
                  | succ a => exact (measurable_pi_apply a).comp measurable_snd
                have := hH.comp hc
                simpa [Function.comp_def, List.ofFn_succ] using this
              simp only [markInt]
              exact Measurable.lintegral_prod_right' key
          exact this m (fun u v => g (u :: v)) hcons
        simp only [hI, indicator_of_mem (mem_Iic.2 hx), markInt]
        rw [lintegral_mul_const _ (hmi.const_mul _), lintegral_const_mul _ hmi,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
      · have h0 : ∀ (u : unitInterval) (ω : Waits n), G' (x, u, ω) = 0 := fun u ω =>
          indicator_of_notMem (fun h : (x, u, ω) ∈ {q : ℝ × unitInterval × Waits n |
            q.1 ≤ d ∧ Hist (d - q.1) l q.2.2} => hx h.1) _
        simp [h0, indicator_of_notMem (show x ∉ Iic d from hx)]
    rw [setLIntegral_congr_fun measurableSet_Ioi inner]
    have hwm : Measurable fun x : ℝ => (Iic d).indicator (fun x => ENNReal.ofReal
        (Real.exp (-((n + 1) * x)) * weightOf n (d - x) m)) x := by
      refine Measurable.indicator (Continuous.measurable ?_).ennreal_ofReal measurableSet_Iic
      unfold weightOf
      fun_prop
    rw [lintegral_mul_const _ hwm, lintegral_weight d hd m, List.length_cons, ← hm]
    ring

end FiniteRangeExclusion.Bridge
