/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Balance
public import FiniteRangeExclusion.Growth.Line.Continuation
public import FiniteRangeExclusion.Growth.Rings.Order
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The rings of finitely many Poisson clocks as a list

`Growth/Rings` knows finitely many clocks only by the lists of their rings, in the order of time,
where the list `l` has the probability `weight t l`.  `Growth/Line` has independent Poisson clocks
that show at which times they ring.  This file says that the two agree.

Clocks `j` in a countable set ring at the rates `r j`, and `A` is a finite set of them.  `IsRecord`
describes the list of the rings of the clocks in `A` up to a time.  Such a function exists
(`exists_record`), almost surely there is only one (`IsRecord.unique`), and

* `IsRecord.law`: up to the time `t` the list is `l` with the probability `weight t l`;
* `IsRecord.mean`: if each ring moves a state, in an arbitrary set of states, then the mean of a
  tame function of the state at the time `t` is `semi t`.

*Idea.*  There are countably many lists, so they can be written as fronts of different heights, and
the martingale property of `Growth/Line/Balance` applies to them.  With it the mean of a bounded
function `F` of the list has the same equation in the time as `semi t F`, and this equation has only
one bounded solution (`IsRecord.abs_sub_le`).
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat

namespace FiniteRangeExclusion.Growth.Line

/-! ### Countably many states as fronts -/

/-- The front that goes up and down between the heights `2 * n` and `2 * n + 1`. -/
def zigzag (n : ℕ) : Front :=
  ⟨fun x ↦ 2 * n + x % 2, ⟨n, (by omega : 2 * (n : ℤ) + 0 % 2 = n + n)⟩, fun x ↦
    (by omega : 2 * (n : ℤ) + (x + 1) % 2 = 2 * n + x % 2 + 1 ∨
      2 * (n : ℤ) + (x + 1) % 2 = 2 * n + x % 2 - 1)⟩

/-- Half the height at the site `0`. -/
def level (h : Front) : ℕ :=
  (h 0 / 2).toNat

theorem level_zigzag (n : ℕ) : level (zigzag n) = n := by
  have h : zigzag n 0 = 2 * (n : ℤ) + 0 % 2 := rfl
  unfold level
  rw [h]
  omega

theorem measurable_comp_level {Z : Type*} [MeasurableSpace Z] [Nonempty Z] (f : ℕ → Z) :
    Measurable fun h : Front ↦ f (level h) :=
  measurable_of_sites (S := {0}) fun _ _ e ↦
    congrArg (fun x : ℤ ↦ f (x / 2).toNat) (e 0 (Finset.mem_singleton_self 0))

/-- A function of countably many states is measurable if each state is measurable. -/
theorem measurable_comp_fibers {S Z : Type*} [Countable S] [MeasurableSpace Z] {L : Z → S}
    (h : ∀ s, MeasurableSet {z | L z = s}) (F : S → ℝ) : Measurable fun z ↦ F (L z) := by
  intro B _
  have e : (fun z ↦ F (L z)) ⁻¹' B = ⋃ s ∈ F ⁻¹' B, {z | L z = s} := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion₂.2 ⟨L z, hz, rfl⟩
    · intro hz
      obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 hz
      have h1 : L z = s := hz
      have h2 : F (L z) ∈ B := by
        rw [h1]
        exact hs
      exact h2
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun s _ ↦ h s

/-! ### Clocks with given rates -/

variable {J : Type*}

/-- When the clocks may ring: the clock `(j, i)` rings at the rate `r j` in the time from `i` to
`i + 1`. -/
noncomputable def rates (r : J → ℝ) (e : J × ℕ) : Measure ℝ :=
  ENNReal.ofReal (r e.1) • volume.restrict (Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ))

instance isFiniteMeasure_rates (r : J → ℝ) (e : J × ℕ) : IsFiniteMeasure (rates r e) := by
  constructor
  rw [rates, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Almost surely all rings of the clock `(j, i)` lie between `i` and `i + 1`. -/
theorem ae_rates_mem [DecidableEq J] [Countable J] (r : J → ℝ) :
    ∀ᵐ ω ∂field (rates r), ∀ (e : J × ℕ) (i : Fin (ω e).1),
      (ω e).2 i ∈ Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ) := by
  refine ae_all_iff.2 fun e ↦ ?_
  have h : ∀ᵐ v ∂rates r e, v ∈ Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  exact ae_forall_ring _ e (Q := fun v _ ↦ v ∈ Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ))
    (measurable_fst measurableSet_Ioc) (h.mono fun _ hv ↦ ae_of_all _ fun _ ↦ hv)

/-- Almost surely no two clocks ring at once. -/
theorem ae_simple_rates [DecidableEq J] [Countable J] (r : J → ℝ) :
    ∀ᵐ ω ∂field (rates r), Simple ω :=
  ae_simple fun e v ↦ by rw [rates, Measure.smul_apply, measure_singleton, smul_zero]

/-! ### The list of the rings -/

open Classical in
/-- A ring of the clock `j` is noted at the end of the list if `j` is in `A`. -/
noncomputable def note (A : Finset J) (j : J) (l : List A) : List A :=
  if h : j ∈ A then l ++ [⟨j, h⟩] else l

theorem note_mem {A : Finset J} (a : A) (l : List A) : note A a l = l ++ [a] :=
  dif_pos a.2

/-- `L c ω` is the list of the rings of the clocks in `A` before the moment `c`, in the order of
time, if only the first `K` units of time are heard. -/
structure IsRecord (A : Finset J) (K : ℕ) (L : ℝ × Bool → (J × ℕ → Reading) → List A) :
    Prop where
  measurable : ∀ l, MeasurableSet {z : (ℝ × Bool) × (J × ℕ → Reading) | L z.1 z.2 = l}
  none : ∀ c ω, Simple ω →
    (∀ e ∈ A ×ˢ Finset.range K, ∀ v, Rung ω e v → ¬ Before c v) → L c ω = []
  last : ∀ c ω, Simple ω → ∀ e v, IsLast (A ×ˢ Finset.range K) c ω e v →
    L c ω = note A e.1 (L (v, false) ω)

/-- The rule that notes every ring. -/
def recorder (r : J → ℝ) (A : Finset J) : Rings (List A) A where
  rate a := r a
  move a l := l ++ [a]

theorem run_recorder (r : J → ℝ) (A : Finset J) (l : List A) :
    ∀ x, (recorder r A).run x l = x ++ l := by
  induction l with
  | nil => exact fun x ↦ (List.append_nil x).symm
  | cons a l ih =>
    intro x
    have h : x ++ [a] ++ l = x ++ a :: l := by simp
    exact (ih (x ++ [a])).trans h

variable {A : Finset J} {K : ℕ} {L L' : ℝ × Bool → (J × ℕ → Reading) → List A} {r : J → ℝ}

/-- There is only one record. -/
theorem IsRecord.unique (hL : IsRecord A K L) (hL' : IsRecord A K L') {ω : J × ℕ → Reading}
    (hω : Simple ω) (c : ℝ × Bool) : L c ω = L' c ω := by
  refine ring_induction (A ×ˢ Finset.range K) ω (motive := fun c ↦ L c ω = L' c ω)
    (fun c ih ↦ ?_) c
  rcases none_or_last (A ×ˢ Finset.range K) c ω with h | ⟨e, v, h⟩
  · exact (hL.none c ω hω h).trans (hL'.none c ω hω h).symm
  · rw [hL.last c ω hω e v h, hL'.last c ω hω e v h, ih e h.mem v h.rung h.before]

/-! ### Existence -/

section Existence

variable (r) in
/-- The rule that notes every ring, with the lists written as fronts. -/
noncomputable def codedRecorder (A : Finset J) (code : List A → ℕ) : Rings Front J where
  rate := r
  move j h := zigzag (code (note A j (Function.invFun code (level h))))

theorem invFun_level {code : List A → ℕ} (hcode : Function.Injective code) (l : List A) :
    Function.invFun code (level (zigzag (code l))) = l := by
  rw [level_zigzag]
  exact Function.leftInverse_invFun hcode l

variable [DecidableEq J] [Countable J]

/-- A record exists, and it has the martingale property. -/
theorem exists_record_balance (hr : ∀ j, 0 ≤ r j) (A : Finset J) (K : ℕ) :
    ∃ L : ℝ × Bool → (J × ℕ → Reading) → List A, IsRecord A K L ∧
      ∀ (F : List A → ℝ) (M : ℝ), (∀ l, |F l| ≤ M) → ∀ t : ℝ, 0 ≤ t → t ≤ K →
        ∫ ω, (F (L (t, true) ω) - F (L (0, true) ω) -
          ∫ v in (0 : ℝ)..t, (recorder r A).gen F (L (v, true) ω)) ∂field (rates r) = 0 := by
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (List A)
  have hne : Nonempty Front := ⟨zigzag 0⟩
  have hmv : ∀ j, Measurable ((codedRecorder r A code).move j) := fun j ↦
    measurable_comp_level fun n ↦ zigzag (code (note A j (Function.invFun code n)))
  obtain ⟨Y, hY⟩ := exists_state (E := J × ℕ) (mv := fun e ↦ (codedRecorder r A code).move e.1)
    (fun e ↦ hmv e.1) (zigzag (code [])) (A ×ˢ Finset.range K)
  refine ⟨fun c ω ↦ Function.invFun code (level (Y c ω)), ⟨fun l ↦ ?_, fun c ω hω h ↦ ?_,
    fun c ω hω e v h ↦ ?_⟩, fun F M hF t ht hK ↦ ?_⟩
  · have h1 : MeasurableSet {h : Front | Function.invFun code (level h) = l} :=
      measurableSet_setOf.2 (measurable_comp_level fun n ↦ Function.invFun code n = l)
    exact hY.measurable h1
  · exact (congrArg (fun h ↦ Function.invFun code (level h)) (hY.none c ω hω h)).trans
      (invFun_level hcode [])
  · exact (congrArg (fun h ↦ Function.invFun code (level h)) (hY.last c ω hω e v h)).trans
      (invFun_level hcode _)
  · have h1 := hY.martingale (R := codedRecorder r A code) (fun j ↦ hr j) hmv
      (G := fun h ↦ F (Function.invFun code (level h)))
      (measurable_comp_level fun n ↦ F (Function.invFun code n)) (B := M) (fun h ↦ hF _)
      (W := fun _ ↦ 1) measurable_const (C := 1) (fun _ ↦ abs_one.le) le_rfl ht hK
      (fun _ _ _ _ _ ↦ rfl)
    have h2 : ∀ h : Front, ∑ j ∈ A, part (codedRecorder r A code) j
        (fun h ↦ F (Function.invFun code (level h))) h =
          (recorder r A).gen F (Function.invFun code (level h)) := by
      intro h
      refine (Finset.sum_coe_sort A fun j ↦ part (codedRecorder r A code) j
        (fun h ↦ F (Function.invFun code (level h))) h).symm.trans ?_
      rw [Rings.gen_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h3 : Function.invFun code (level ((codedRecorder r A code).move a h)) =
          Function.invFun code (level h) ++ [a] :=
        (invFun_level hcode _).trans (note_mem a _)
      exact congrArg (fun l ↦ r a * (F l - F (Function.invFun code (level h)))) h3
    have h4 : times (codedRecorder r A code) = rates r := rfl
    rw [h4] at h1
    simp only [h2, mul_one] at h1
    exact h1

theorem exists_record (hr : ∀ j, 0 ≤ r j) (A : Finset J) (K : ℕ) :
    ∃ L : ℝ × Bool → (J × ℕ → Reading) → List A, IsRecord A K L := by
  obtain ⟨L, hL, _⟩ := exists_record_balance hr A K
  exact ⟨L, hL⟩

end Existence

/-! ### The equation for the means -/

theorem abs_gen_le_total {Ω I : Type*} [Fintype I] {R : Rings Ω I} (hR : R.Nonneg) {F : Ω → ℝ}
    {M : ℝ} (hF : ∀ x, |F x| ≤ M) (x : Ω) : |R.gen F x| ≤ (R.total + R.total) * M := by
  have h : ∀ i ∈ Finset.univ, |R.rate i * (F (R.move i x) - F x)| ≤ R.rate i * (M + M) :=
    fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (hR i)]
      exact mul_le_mul_of_nonneg_left
        ((Rings.abs_sub_le_add _ _).trans (add_le_add (hF _) (hF _))) (hR i)
  rw [Rings.gen_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, Rings.total]
  ring

theorem nonneg_recorder (hr : ∀ j, 0 ≤ r j) : (recorder r A).Nonneg := fun a ↦ hr a

namespace IsRecord

theorem measurable_at (hL : IsRecord A K L) (F : List A → ℝ) :
    Measurable fun z : ℝ × (J × ℕ → Reading) ↦ F (L (z.1, true) z.2) :=
  (measurable_comp_fibers hL.measurable F).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

theorem integrable_at (hL : IsRecord A K L) {F : List A → ℝ} {M : ℝ} (hF : ∀ l, |F l| ≤ M)
    (t : ℝ) : Integrable (fun ω ↦ F (L (t, true) ω)) (field (rates r)) := by
  have h0 : Measurable fun ω : J × ℕ → Reading ↦ (t, ω) := measurable_const.prodMk measurable_id
  have h : Measurable fun ω ↦ F (L (t, true) ω) := (hL.measurable_at F).comp h0
  refine Integrable.of_bound h.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hF _

theorem integrable_prod (hL : IsRecord A K L) {F : List A → ℝ} {M : ℝ} (hF : ∀ l, |F l| ≤ M)
    (t : ℝ) : Integrable (Function.uncurry fun (ω : J × ℕ → Reading) (v : ℝ) ↦ F (L (v, true) ω))
      ((field (rates r)).prod (volume.restrict (Ioc 0 t))) := by
  have h : Measurable (Function.uncurry fun (ω : J × ℕ → Reading) (v : ℝ) ↦ F (L (v, true) ω)) :=
    (hL.measurable_at F).comp measurable_swap
  refine Integrable.of_bound h.aestronglyMeasurable M (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hF _

/-- `semi` has the same equation. -/
theorem semi_eq {F : List A → ℝ} {M : ℝ} (hF : ∀ l, |F l| ≤ M) (t : ℝ) :
    IntervalIntegrable (fun v ↦ (recorder r A).semi v ((recorder r A).gen F) []) volume 0 t ∧
      (recorder r A).semi t F [] =
        F [] + ∫ v in (0 : ℝ)..t, (recorder r A).semi v ((recorder r A).gen F) [] := by
  have hT : (recorder r A).Tame F := Rings.tame_of_bounded hF
  have hc : Continuous fun v ↦ (recorder r A).semi v ((recorder r A).gen F) [] :=
    continuous_iff_continuousAt.2 fun v ↦ (Rings.hasDerivAt_semi hT.gen v []).continuousAt
  have h1 : ∫ v in (0 : ℝ)..t, (recorder r A).semi v ((recorder r A).gen F) [] =
      (recorder r A).semi t F [] - (recorder r A).semi 0 F [] :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ ↦ Rings.hasDerivAt_semi hT v []) (hc.intervalIntegrable 0 t)
  have h2 : (recorder r A).semi 0 F [] = F [] := congrFun (Rings.semi_zero hT) []
  exact ⟨hc.intervalIntegrable 0 t, by linarith⟩

theorem measurableSet_eq (hL : IsRecord A K L) (t : ℝ) (l : List A) :
    MeasurableSet {ω | L (t, true) ω = l} := by
  have h : Measurable fun ω : J × ℕ → Reading ↦ ((t, true), ω) :=
    measurable_const.prodMk measurable_id
  exact h (hL.measurable l)

variable [DecidableEq J] [Countable J]

theorem ae_zero (hL : IsRecord A K L) : ∀ᵐ ω ∂field (rates r), L (0, true) ω = [] := by
  filter_upwards [ae_simple_rates r, ae_rates_mem r] with ω h1 h2
  refine hL.none (0, true) ω h1 fun e _ v hv hb ↦ ?_
  obtain ⟨i, hi⟩ := hv
  have h3 : (0 : ℝ) < (ω e).2 i := lt_of_le_of_lt (Nat.cast_nonneg e.2) (h2 e i).1
  rw [hi] at h3
  exact absurd (before_true.1 hb) (not_le.2 h3)

/-- The equation in the time for the mean of a function of the list. -/
theorem mean_eq (hL : IsRecord A K L) (hr : ∀ j, 0 ≤ r j) {F : List A → ℝ} {M : ℝ}
    (hF : ∀ l, |F l| ≤ M) {t : ℝ} (ht : 0 ≤ t) (hK : t ≤ K) :
    ∫ ω, F (L (t, true) ω) ∂field (rates r) =
      F [] + ∫ v in (0 : ℝ)..t, ∫ ω, (recorder r A).gen F (L (v, true) ω) ∂field (rates r) := by
  obtain ⟨L', hL', hb⟩ := exists_record_balance hr A K
  have h0 : ∫ ω, (F (L (t, true) ω) - F (L (0, true) ω) -
      ∫ v in (0 : ℝ)..t, (recorder r A).gen F (L (v, true) ω)) ∂field (rates r) = 0 := by
    refine (integral_congr_ae ?_).trans (hb F M hF t ht hK)
    filter_upwards [ae_simple_rates r] with ω hω
    simp only [hL.unique hL' hω]
  have hG := abs_gen_le_total (nonneg_recorder (A := A) hr) hF
  have i1 : Integrable (fun ω ↦ F (L (t, true) ω) - F (L (0, true) ω)) (field (rates r)) :=
    (hL.integrable_at hF t).sub (hL.integrable_at hF 0)
  have i2 : Integrable (fun ω ↦ ∫ v in (0 : ℝ)..t, (recorder r A).gen F (L (v, true) ω))
      (field (rates r)) := by
    simp only [intervalIntegral.integral_of_le ht]
    exact (hL.integrable_prod hG t).integral_prod_left
  have h1 : ∫ ω, (F (L (t, true) ω) - F (L (0, true) ω) -
      ∫ v in (0 : ℝ)..t, (recorder r A).gen F (L (v, true) ω)) ∂field (rates r) =
      ∫ ω, (F (L (t, true) ω) - F (L (0, true) ω)) ∂field (rates r) -
        ∫ ω, (∫ v in (0 : ℝ)..t, (recorder r A).gen F (L (v, true) ω)) ∂field (rates r) :=
    integral_sub i1 i2
  have h2 : ∫ ω, (F (L (t, true) ω) - F (L (0, true) ω)) ∂field (rates r) =
      ∫ ω, F (L (t, true) ω) ∂field (rates r) - ∫ ω, F (L (0, true) ω) ∂field (rates r) :=
    integral_sub (hL.integrable_at hF t) (hL.integrable_at hF 0)
  have h3 : ∫ ω, F (L (0, true) ω) ∂field (rates r) = F [] := by
    have e : (fun ω ↦ F (L (0, true) ω)) =ᵐ[field (rates r)] fun _ ↦ F [] :=
      hL.ae_zero.mono fun ω hω ↦ congrArg F hω
    rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
  have h4 : ∫ ω, (∫ v in (0 : ℝ)..t, (recorder r A).gen F (L (v, true) ω)) ∂field (rates r) =
      ∫ v in (0 : ℝ)..t, ∫ ω, (recorder r A).gen F (L (v, true) ω) ∂field (rates r) := by
    simp only [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap (hL.integrable_prod hG t)
  have h5 := h1.symm.trans h0
  rw [h2, h3, h4] at h5
  linarith

/-! ### The equation has only one bounded solution -/

/-- The difference of the two solutions is small of every order. -/
theorem abs_sub_le (hL : IsRecord A K L) (hr : ∀ j, 0 ≤ r j) (n : ℕ) :
    ∀ (F : List A → ℝ) (M : ℝ), (∀ l, |F l| ≤ M) → ∀ t : ℝ, 0 ≤ t → t ≤ K →
      |∫ ω, F (L (t, true) ω) ∂field (rates r) - (recorder r A).semi t F []| ≤
        (M + M) * (((recorder r A).total + (recorder r A).total) ^ n * (t ^ n / (n ! : ℝ))) := by
  have hN := nonneg_recorder (A := A) hr
  induction n with
  | zero =>
    intro F M hF t ht _
    have h1 : ∀ ω, ‖F (L (t, true) ω)‖ ≤ M := fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hF _
    have h2 := norm_integral_le_of_norm_le_const (μ := field (rates r)) (Eventually.of_forall h1)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact (Rings.abs_sub_le_add _ _).trans (add_le_add h2 (Rings.abs_semi_le hN ht hF []))
  | succ n ih =>
    intro F M hF t ht hK
    obtain ⟨q, hq⟩ : ∃ q, q = (recorder r A).total + (recorder r A).total := ⟨_, rfl⟩
    rw [← hq] at ih ⊢
    have hG : ∀ l, |(recorder r A).gen F l| ≤ q * M := by
      rw [hq]
      exact abs_gen_le_total hN hF
    obtain ⟨i1, h1⟩ := semi_eq (r := r) hF t
    have i2 : IntervalIntegrable
        (fun v ↦ ∫ ω, (recorder r A).gen F (L (v, true) ω) ∂field (rates r)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
        (hL.integrable_prod hG t).integral_prod_right
    have h2 : ∫ ω, F (L (t, true) ω) ∂field (rates r) - (recorder r A).semi t F [] =
        ∫ v in (0 : ℝ)..t, (∫ ω, (recorder r A).gen F (L (v, true) ω) ∂field (rates r) -
          (recorder r A).semi v ((recorder r A).gen F) []) := by
      rw [intervalIntegral.integral_sub i2 i1, hL.mean_eq hr hF ht hK, h1]
      ring
    have h3 : ∀ v : ℝ, HasDerivAt
        (fun y : ℝ ↦ (M + M) * (q ^ (n + 1) * (y ^ (n + 1) / ((n + 1).factorial : ℝ))))
        ((M + M) * (q ^ (n + 1) * (v ^ n / (n.factorial : ℝ)))) v := fun v ↦
      ((hasDerivAt_pow_div_factorial n v).const_mul (q ^ (n + 1))).const_mul (M + M)
    have hc : Continuous fun v : ℝ ↦ (M + M) * (q ^ (n + 1) * (v ^ n / (n.factorial : ℝ))) :=
      continuous_const.mul (continuous_const.mul ((continuous_pow n).div_const _))
    have h4 : ∫ v in (0 : ℝ)..t, (M + M) * (q ^ (n + 1) * (v ^ n / (n.factorial : ℝ))) =
        (M + M) * (q ^ (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℝ))) -
          (M + M) * (q ^ (n + 1) * ((0 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ h3 v) (hc.intervalIntegrable 0 t)
    rw [zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero, mul_zero, sub_zero] at h4
    rw [h2, ← h4, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun v hv ↦ ?_)
      (hc.intervalIntegrable 0 t)
    rw [Real.norm_eq_abs]
    refine (ih _ (q * M) hG v hv.1.le (hv.2.trans hK)).trans (le_of_eq ?_)
    ring

/-- The mean of a bounded function of the list. -/
theorem mean_of_bounded (hL : IsRecord A K L) (hr : ∀ j, 0 ≤ r j) {F : List A → ℝ} {M : ℝ}
    (hF : ∀ l, |F l| ≤ M) {t : ℝ} (ht : 0 ≤ t) (hK : t ≤ K) :
    ∫ ω, F (L (t, true) ω) ∂field (rates r) = (recorder r A).semi t F [] := by
  have h1 := (FloorSemiring.tendsto_pow_div_factorial_atTop
    (((recorder r A).total + (recorder r A).total) * t)).const_mul (M + M)
  rw [mul_zero] at h1
  have h2 := ge_of_tendsto' h1 (b := |∫ ω, F (L (t, true) ω) ∂field (rates r) -
    (recorder r A).semi t F []|) fun n ↦ by
      refine (hL.abs_sub_le hr n F M hF t ht hK).trans (le_of_eq ?_)
      rw [mul_pow, mul_div_assoc]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-! ### The law of the list, and means for any set of states -/

/-- **Up to the time `t` the clocks in `A` ring in the order `l` with the probability
`weight t l`.** -/
theorem law (hL : IsRecord A K L) (hr : ∀ j, 0 ≤ r j) {t : ℝ} (ht : 0 ≤ t) (hK : t ≤ K)
    (l : List A) :
    (field (rates r)).real {ω | L (t, true) ω = l} = (recorder r A).weight t l := by
  classical
  have h0 : ∀ l' : List A, |(if l' = l then (1 : ℝ) else 0)| ≤ 1 := by
    intro l'
    split_ifs <;> simp
  have h1 := hL.mean_of_bounded hr (F := fun l' ↦ if l' = l then (1 : ℝ) else 0) h0 ht hK
  have h2 : (fun ω ↦ if L (t, true) ω = l then (1 : ℝ) else 0) =
      {ω | L (t, true) ω = l}.indicator fun _ ↦ 1 := by
    funext ω
    by_cases h : L (t, true) ω = l
    · rw [if_pos h, indicator_of_mem (show ω ∈ {ω | L (t, true) ω = l} from h)]
    · rw [if_neg h, indicator_of_notMem (show ω ∉ {ω | L (t, true) ω = l} from h)]
  have h3 : (recorder r A).semi t (fun l' ↦ if l' = l then (1 : ℝ) else 0) [] =
      (recorder r A).weight t l := by
    have e : ∀ l' : List A, (recorder r A).run [] l' = l' := fun l' ↦
      (run_recorder r A l' []).trans (List.nil_append l')
    unfold Rings.semi
    simp only [e]
    refine (tsum_eq_single l fun l' h ↦ ?_).trans ?_
    · rw [if_neg h, mul_zero]
    · rw [if_pos rfl, mul_one]
  have h4 : ∫ ω, (if L (t, true) ω = l then (1 : ℝ) else 0) ∂field (rates r) =
      (field (rates r)).real {ω | L (t, true) ω = l} := by
    rw [h2, integral_indicator_const (1 : ℝ) (hL.measurableSet_eq t l), smul_eq_mul, mul_one]
  exact h4.symm.trans (h1.trans h3)

/-- **The mean over the clocks is the mean over the lists of rings**, for every set of states and
every tame function. -/
theorem mean (hL : IsRecord A K L) (hr : ∀ j, 0 ≤ r j) {t : ℝ} (ht : 0 ≤ t) (hK : t ≤ K)
    {Ω : Type*} {R : Rings Ω A} (hR : ∀ a, R.rate a = r a) {f : Ω → ℝ} (hf : R.Tame f) (x : Ω) :
    ∫ ω, f (R.run x (L (t, true) ω)) ∂field (rates r) = R.semi t f x := by
  have e1 : R.rate = (recorder r A).rate := funext hR
  have hw : ∀ l, (field (rates r)).real {ω | L (t, true) ω = l} = R.weight t l := fun l ↦ by
    rw [hL.law hr ht hK l]
    unfold Rings.weight Rings.total
    rw [e1]
  have hs := hL.measurableSet_eq t
  have h1 : ∀ l, Integrable (fun ω ↦ {ω | L (t, true) ω = l}.indicator
      (fun _ ↦ f (R.run x l)) ω) (field (rates r)) := fun l ↦
    (integrable_const (f (R.run x l))).indicator (hs l)
  have h2 : ∀ l, ∫ ω, {ω | L (t, true) ω = l}.indicator (fun _ ↦ f (R.run x l)) ω
      ∂field (rates r) = R.weight t l * f (R.run x l) := fun l ↦ by
    rw [integral_indicator_const _ (hs l), smul_eq_mul, hw]
  have h3 : ∀ l, ∫ ω, ‖{ω | L (t, true) ω = l}.indicator (fun _ ↦ f (R.run x l)) ω‖
      ∂field (rates r) = |R.weight t l * f (R.run x l)| := fun l ↦ by
    have e : (fun ω ↦ ‖{ω | L (t, true) ω = l}.indicator (fun _ ↦ f (R.run x l)) ω‖) =
        {ω | L (t, true) ω = l}.indicator fun _ ↦ ‖f (R.run x l)‖ :=
      funext fun ω ↦ norm_indicator_eq_indicator_norm _ _
    have hw0 : 0 ≤ R.weight t l := by
      rw [← hw]
      exact measureReal_nonneg
    rw [e, integral_indicator_const _ (hs l), smul_eq_mul, hw, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hw0]
  have h4 : Summable fun l ↦ ∫ ω, ‖{ω | L (t, true) ω = l}.indicator
      (fun _ ↦ f (R.run x l)) ω‖ ∂field (rates r) := by
    simp only [h3]
    exact (hf.summable t x).abs
  have h5 := (hasSum_integral_of_summable_integral_norm h1 h4).tsum_eq
  have h6 : ∀ ω, ∑' l, {ω | L (t, true) ω = l}.indicator (fun _ ↦ f (R.run x l)) ω =
      f (R.run x (L (t, true) ω)) := fun ω ↦ by
    refine (tsum_eq_single (L (t, true) ω) fun l h ↦ ?_).trans ?_
    · have h' : ω ∉ {ω | L (t, true) ω = l} := fun h' : L (t, true) ω = l ↦ h h'.symm
      exact indicator_of_notMem h' _
    · have h' : ω ∈ {ω' | L (t, true) ω' = L (t, true) ω} := rfl
      exact indicator_of_mem h' _
  simp only [h2, h6] at h5
  exact h5.symm

end IsRecord

end FiniteRangeExclusion.Growth.Line
