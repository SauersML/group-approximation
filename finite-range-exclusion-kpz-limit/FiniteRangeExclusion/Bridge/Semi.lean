/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.History
public import FiniteRangeExclusion.Growth.Rings.Semigroup

/-!
# The graphical construction has the semigroup of the rates

Finitely many clocks of rate `β`; a ring of clock `k` moves the state with probability `a k`,
decided by the uniform mark. The state at time `t` so constructed has the law given by the
semigroup of the rates `β a k` (`lintegral_stateAt`), and it is a Markov process
(`lintegral_walk`).
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal Nat

namespace FiniteRangeExclusion.Bridge

open Growth (Rings)

variable {n : ℕ} {X : Type*} (a : Fin (n + 1) → ℝ) (move : Fin (n + 1) → X → X)

open Classical in
/-- One ring. -/
noncomputable def step (k : Fin (n + 1)) (u : unitInterval) (x : X) : X :=
  if (u : ℝ) < a k then move k x else x

/-- The rings of the clocks `l` with the marks `v`. -/
noncomputable def runW : List (Fin (n + 1)) → List unitInterval → X → X
  | k :: l, u :: v, x => runW l v (step a move k u x)
  | _, _, x => x

theorem hist_unique {d : ℝ} {l l' : List (Fin (n + 1))} {ω : Waits n} (h : Hist d l ω)
    (h' : Hist d l' ω) : l = l' := by
  induction l generalizing d l' ω with
  | nil =>
    cases l' with
    | nil => rfl
    | cons k t => exact absurd h'.2.1 (not_le.2 (h k))
  | cons k t ih =>
    cases l' with
    | nil => exact absurd h.2.1 (not_le.2 (h' k))
    | cons k' t' =>
      have e : k = k' := by
        by_contra hc
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hc)
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hc
        have h1 := h.1 j
        have h2 := h'.1 j'
        rw [hj] at h1
        rw [hj'] at h2
        exact lt_asymm h1 h2
      subst e
      rw [ih h.2.2 h'.2.2]

open Classical in
/-- The state after the time `d`, in units of the waiting times. -/
noncomputable def stateAt (d : ℝ) (x : X) (ω : Waits n) : X :=
  if h : ∃ l : List (Fin (n + 1)), Hist d l ω then runW a move h.choose (marks h.choose ω) x else x

open Classical in
/-- What remains of the waiting times after the time `d`. -/
noncomputable def restAt (d : ℝ) (ω : Waits n) : Waits n :=
  if h : ∃ l : List (Fin (n + 1)), Hist d l ω then rest d h.choose ω else ω

theorem stateAt_eq {d : ℝ} {l : List (Fin (n + 1))} {ω : Waits n} (h : Hist d l ω) (x : X) :
    stateAt a move d x ω = runW a move l (marks l ω) x := by
  have e : ∃ l : List (Fin (n + 1)), Hist d l ω := ⟨l, h⟩
  rw [stateAt, dif_pos e, hist_unique e.choose_spec h]

theorem restAt_eq {d : ℝ} {l : List (Fin (n + 1))} {ω : Waits n} (h : Hist d l ω) :
    restAt d ω = rest d l ω := by
  have e : ∃ l : List (Fin (n + 1)), Hist d l ω := ⟨l, h⟩
  rw [restAt, dif_pos e, hist_unique e.choose_spec h]

theorem markInt_one (m : ℕ) : markInt m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [markInt, ih]

/-- Lists of rings, by their length. -/
theorem tsum_list (F : List (Fin (n + 1)) → ℝ≥0∞) :
    ∑' l, F l = ∑' m : ℕ, ∑ c : Fin m → Fin (n + 1), F (List.ofFn c) := by
  rw [← (List.equivSigmaTuple (α := Fin (n + 1))).symm.tsum_eq F, ENNReal.tsum_sigma']
  exact tsum_congr fun m => tsum_fintype _

theorem tsum_weight {d : ℝ} (hd : 0 ≤ d) :
    ∑' l : List (Fin (n + 1)), ENNReal.ofReal (weightOf n d l.length) = 1 := by
  rw [tsum_list]
  have e : ∀ m : ℕ, ∑ c : Fin m → Fin (n + 1), ENNReal.ofReal (weightOf n d (List.ofFn c).length) =
      ENNReal.ofReal (Real.exp (-((n + 1) * d)) * (((n + 1) * d) ^ m / m !)) := by
    intro m
    simp only [List.length_ofFn, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold weightOf
    push_cast
    rw [mul_pow]
    ring
  have hs : HasSum (fun m : ℕ => Real.exp (-((n + 1) * d)) * (((n + 1) * d) ^ m / m !)) 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((n + 1) * d : ℝ)).mul_left
      (Real.exp (-((n + 1) * d)))
    rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

/-- Almost surely there are finitely many rings. -/
theorem ae_exists_hist {d : ℝ} (hd : 0 ≤ d) :
    ∀ᵐ ω ∂(waitLaw n), ∃ l : List (Fin (n + 1)), Hist d l ω := by
  have hm : ∀ l : List (Fin (n + 1)), MeasurableSet {ω : Waits n | Hist d l ω} :=
    measurableSet_histAt d
  have hp : ∀ l : List (Fin (n + 1)), waitLaw n {ω | Hist d l ω} =
      ENNReal.ofReal (weightOf n d l.length) := by
    intro l
    have h := lintegral_hist l hd (g := fun _ => 1) (G := fun _ => 1)
      (measurable_const : MarkMeasurable l.length fun _ => 1) measurable_const
    simp only [markInt_one, lintegral_one, measure_univ, mul_one] at h
    rw [← h, ← lintegral_indicator_one (hm l)]
    simp only [mul_one]
    rfl
  have hU : waitLaw n (⋃ l : List (Fin (n + 1)), {ω | Hist d l ω}) = 1 := by
    rw [measure_iUnion _ hm, tsum_congr hp, tsum_weight hd]
    intro l l' hne
    exact Set.disjoint_left.2 fun ω h h' => hne (hist_unique h h')
  rw [ae_iff]
  have : {ω : Waits n | ¬ ∃ l : List (Fin (n + 1)), Hist d l ω} =
      (⋃ l : List (Fin (n + 1)), {ω | Hist d l ω})ᶜ := by
    ext ω; simp
  rw [this, prob_compl_eq_one_sub (MeasurableSet.iUnion hm), hU, tsub_self]

/-! ## The sum over the lists -/

/-- One ring of a uniform clock, with its mark integrated out. -/
noncomputable def once1 : Module.End ℝ (X → ℝ) where
  toFun h x := ∑ k, (a k * h (move k x) + (1 - a k) * h x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem once1_apply (h : X → ℝ) (x : X) :
    once1 a move h x = ∑ k, (a k * h (move k x) + (1 - a k) * h x) := rfl

theorem lintegral_step (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x)
    (k : Fin (n + 1)) (x : X) :
    ∫⁻ u : unitInterval, ENNReal.ofReal (h (step a move k u x)) =
      ENNReal.ofReal (a k * h (move k x) + (1 - a k) * h x) := by
  set p : unitInterval := ⟨a k, ha k⟩ with hp
  have e : ∀ u : unitInterval, ENNReal.ofReal (h (step a move k u x)) =
      (Iio p).indicator (fun _ => ENNReal.ofReal (h (move k x))) u +
        (Iio p)ᶜ.indicator (fun _ => ENNReal.ofReal (h x)) u := by
    intro u
    have : u ∈ Iio p ↔ (u : ℝ) < a k := Iff.rfl
    unfold step
    by_cases hu : (u : ℝ) < a k
    · rw [if_pos hu, indicator_of_mem (this.2 hu),
        indicator_of_notMem (Set.notMem_compl_iff.2 (this.2 hu)), add_zero]
    · rw [if_neg hu, indicator_of_notMem (fun c => hu (this.1 c)),
        indicator_of_mem (show u ∈ (Iio p)ᶜ from fun c => hu (this.1 c)), zero_add]
  simp only [e]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio,
    lintegral_indicator_const measurableSet_Iio.compl,
    prob_compl_eq_one_sub measurableSet_Iio, unitInterval.volume_Iio]
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (a k) = ENNReal.ofReal (1 - a k) := by
    rw [ENNReal.ofReal_sub _ (ha k).1, ENNReal.ofReal_one]
  change ENNReal.ofReal (h (move k x)) * ENNReal.ofReal (a k) +
    ENNReal.ofReal (h x) * (1 - ENNReal.ofReal (a k)) = _
  rw [h1, ENNReal.ofReal_add (mul_nonneg (ha k).1 (h0 _))
    (mul_nonneg (sub_nonneg.2 (ha k).2) (h0 _)), ENNReal.ofReal_mul (ha k).1,
    ENNReal.ofReal_mul (sub_nonneg.2 (ha k).2)]
  ring

theorem once1_nonneg (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (m : ℕ)
    (x : X) : 0 ≤ (once1 a move ^ m) h x := by
  induction m generalizing x with
  | zero => exact h0 x
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, once1_apply]
    exact sum_nonneg fun k _ => add_nonneg (mul_nonneg (ha k).1 (ih _))
      (mul_nonneg (sub_nonneg.2 (ha k).2) (ih _))

variable [Countable X]

theorem measurable_runW (l : List (Fin (n + 1))) (x : X) (h : X → ℝ≥0∞) :
    MarkMeasurable l.length fun v => h (runW a move l v x) := by
  letI : MeasurableSpace X := ⊤
  have key : ∀ (l : List (Fin (n + 1))),
      Measurable fun p : X × (Fin l.length → unitInterval) =>
        runW a move l (List.ofFn p.2) p.1 := by
    intro l
    induction l with
    | nil => exact measurable_fst
    | cons k l ih =>
      have hs : Measurable fun p : X × unitInterval => step a move k p.2 p.1 := by
        refine measurable_from_prod_countable_right fun y => ?_
        unfold step
        exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
          (measurable_const : Measurable fun _ : unitInterval => move k y)
          (measurable_const : Measurable fun _ : unitInterval => y)
      have e : ∀ p : X × (Fin (k :: l).length → unitInterval),
          runW a move (k :: l) (List.ofFn p.2) p.1 =
            runW a move l (List.ofFn fun i : Fin l.length => p.2 i.succ)
              (step a move k (p.2 (0 : Fin (l.length + 1))) p.1) := by
        intro p
        change runW a move (k :: l) (List.ofFn (n := l.length + 1) p.2) p.1 = _
        rw [List.ofFn_succ]
        rfl
      simp only [e]
      exact ih.comp ((hs.comp (measurable_fst.prodMk
        ((measurable_pi_apply (0 : Fin (l.length + 1))).comp measurable_snd))).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd))
  have := (measurable_from_top (f := h)).comp
    ((key l).comp (measurable_prodMk_left (x := x)))
  exact this

/-- All the lists of a given length together. -/
theorem sum_markInt (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x) (m : ℕ) (x : X) :
    ∑ c : Fin m → Fin (n + 1), markInt m (fun v => ENNReal.ofReal (h (runW a move (List.ofFn c) v x)))
      = ENNReal.ofReal ((once1 a move ^ m) h x) := by
  induction m generalizing x with
  | zero => simp [markInt, runW]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (k : Fin (n + 1)) (c : Fin m → Fin (n + 1)),
        markInt (m + 1) (fun v => ENNReal.ofReal (h (runW a move
            (List.ofFn (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (n + 1)) (k, c))) v x))) =
          ∫⁻ u : unitInterval, markInt m (fun v => ENNReal.ofReal
            (h (runW a move (List.ofFn c) v (step a move k u x)))) := by
      intro k c
      have : List.ofFn (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (n + 1)) (k, c)) =
          k :: List.ofFn c := by
        simp [Fin.consEquiv, List.ofFn_succ]
      rw [this]
      rfl
    simp only [e]
    rw [pow_succ, Module.End.mul_apply]
    have e2 : ∀ k : Fin (n + 1),
        ∑ c : Fin m → Fin (n + 1), ∫⁻ u : unitInterval, markInt m (fun v => ENNReal.ofReal
            (h (runW a move (List.ofFn c) v (step a move k u x)))) =
          ENNReal.ofReal (a k * (once1 a move ^ m) h (move k x) +
            (1 - a k) * (once1 a move ^ m) h x) := by
      intro k
      rw [← lintegral_finsetSum]
      · simp only [ih]
        exact lintegral_step a move ha (once1_nonneg a move ha h0 m) k x
      · intro c _
        letI : MeasurableSpace X := ⊤
        have hF : Measurable fun y : X => markInt m (fun v => ENNReal.ofReal
            (h (runW a move (List.ofFn c) v y))) := measurable_from_top
        refine hF.comp ?_
        unfold step
        exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
          (measurable_const : Measurable fun _ : unitInterval => move k y)
          (measurable_const : Measurable fun _ : unitInterval => y)
    rw [sum_congr rfl fun k _ => e2 k, ← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      have hc : Commute (once1 a move) (once1 a move ^ m) := Commute.self_pow _ _
      have := LinearMap.congr_fun hc.eq h
      rw [← Module.End.mul_apply (once1 a move ^ m), ← this, Module.End.mul_apply, once1_apply]
    · intro k _
      exact add_nonneg (mul_nonneg (ha k).1 (once1_nonneg a move ha h0 m _))
        (mul_nonneg (sub_nonneg.2 (ha k).2) (once1_nonneg a move ha h0 m _))

/-! ## The semigroup -/

/-- The rates: clock `k` rings at rate `β` and moves with probability `a k`. -/
def rulesOf (β : ℝ) : Rings X (Fin (n + 1)) where
  rate k := β * a k
  move := move

theorem semi_eq_once1 {β d : ℝ} {h : X → ℝ} {M : ℝ} (hM : ∀ x, |h x| ≤ M) (x : X) :
    HasSum (fun m : ℕ => weightOf n (β * d) m * (once1 a move ^ m) h x)
      ((rulesOf a move β).semi d h x) := by
  set R := rulesOf a move β with hR
  have tame : R.Tame h := Growth.Rings.tame_of_bounded hM
  have hA : β • once1 a move =
      (β * (n + 1) - R.total) • (1 : Module.End ℝ (X → ℝ)) + R.once := by
    refine LinearMap.ext fun f => funext fun y => ?_
    have e1 : R.total = ∑ k, β * a k := rfl
    have e2 : R.once f y = ∑ k, β * a k * f (move k y) := R.once_apply f y
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
      Module.End.one_apply, smul_eq_mul, once1_apply, e1, e2]
    have e3 : (β * ((n : ℝ) + 1)) * f y = ∑ _k : Fin (n + 1), β * f y := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [sub_mul, e3, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hs := Growth.Rings.hasSum_semi_once tame d x
  have hs' : HasSum (fun m : ℕ => d ^ m / (m ! : ℝ) * (R.once ^ m) h x)
      (Real.exp (d * R.total) * R.semi d h x) := by
    have := hs.mul_left (Real.exp (d * R.total))
    refine this.congr_fun fun m => ?_
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨C, B, _, _, hb⟩ := tame x
  have h2 := Growth.Rings.hasSum_exp_add (Growth.Rings.abs_once_pow_le hb) hs'
    (β * (n + 1) - R.total)
  rw [← hA] at h2
  have h3 := h2.mul_left (Real.exp (-((n + 1) * (β * d))))
  have e : Real.exp (-((n + 1) * (β * d))) *
      (Real.exp ((β * (n + 1) - R.total) * d) * (Real.exp (d * R.total) * R.semi d h x)) =
      R.semi d h x := by
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have : -((n + 1) * (β * d)) + (β * (n + 1) - R.total) * d + d * R.total = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [e] at h3
  refine h3.congr_fun fun m => ?_
  rw [smul_pow, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  unfold weightOf
  rw [mul_pow]
  ring

/-- **The Markov property**, and the law of the state. -/
theorem lintegral_stateAt (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (x : X) {Φ : X → Waits n → ℝ≥0∞} (hΦ : ∀ y, Measurable (Φ y)) :
    ∫⁻ ω, Φ (stateAt a move (β * d) x ω) (restAt (β * d) ω) ∂(waitLaw n) =
      ∑' y : X, ENNReal.ofReal ((rulesOf a move β).semi d (({y} : Set X).indicator 1) x) *
        ∫⁻ ω, Φ y ω ∂(waitLaw n) := by
  classical
  have hbd : 0 ≤ β * d := mul_nonneg hβ hd
  set D := β * d with hD
  have hind : ∀ (y z : X), 0 ≤ ({y} : Set X).indicator (1 : X → ℝ) z := fun y z =>
    indicator_nonneg (fun _ _ => zero_le_one) z
  -- split by the list of rings and the state
  set F : List (Fin (n + 1)) → X → Waits n → ℝ≥0∞ := fun l y =>
    {ω | Hist D l ω}.indicator (fun ω =>
      ENNReal.ofReal (({y} : Set X).indicator 1 (runW a move l (marks l ω) x)) *
        Φ y (rest D l ω)) with hF
  have hFm : ∀ l y, Measurable (F l y) := by
    intro l y
    refine Measurable.indicator (Measurable.mul ?_ ((hΦ y).comp ((measurable_rest l).comp
      (measurable_prodMk_left (x := D))))) (measurableSet_histAt D l)
    exact measurable_marks l (measurable_runW a move l x
      (fun z => ENNReal.ofReal (({y} : Set X).indicator 1 z)))
  have e1 : ∀ᵐ ω ∂(waitLaw n), Φ (stateAt a move D x ω) (restAt D ω) =
      ∑' l : List (Fin (n + 1)), ∑' y : X, F l y ω := by
    refine (ae_exists_hist hbd).mono fun ω h => ?_
    obtain ⟨l, hl⟩ := h
    rw [tsum_eq_single l, tsum_eq_single (stateAt a move D x ω)]
    · simp only [hF, indicator_of_mem (show ω ∈ {ω | Hist D l ω} from hl)]
      rw [← stateAt_eq a move hl, ← restAt_eq hl, indicator_of_mem (mem_singleton _),
        Pi.one_apply, ENNReal.ofReal_one, one_mul]
    · intro y hy
      simp only [hF, indicator_of_mem (show ω ∈ {ω | Hist D l ω} from hl)]
      rw [← stateAt_eq a move hl, indicator_of_notMem (by simpa using Ne.symm hy),
        ENNReal.ofReal_zero, zero_mul]
    · intro l' hl'
      refine ENNReal.tsum_eq_zero.2 fun y => ?_
      exact indicator_of_notMem (fun h : Hist D l' ω => hl' (hist_unique h hl)) _
  rw [lintegral_congr_ae e1,
    lintegral_tsum fun l => (Measurable.tsum fun y => hFm l y).aemeasurable]
  simp only [lintegral_tsum fun y => (hFm _ y).aemeasurable]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  have e2 : ∀ l : List (Fin (n + 1)), ∫⁻ ω, F l y ω ∂(waitLaw n) =
      ENNReal.ofReal (weightOf n D l.length) *
        markInt l.length (fun v => ENNReal.ofReal (({y} : Set X).indicator 1 (runW a move l v x))) *
        ∫⁻ ω, Φ y ω ∂(waitLaw n) := fun l =>
    lintegral_hist l hbd (measurable_runW a move l x
      (fun z => ENNReal.ofReal (({y} : Set X).indicator 1 z))) (hΦ y)
  simp only [e2]
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [tsum_list]
  have hb : ∀ z, |({y} : Set X).indicator (1 : X → ℝ) z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (hind y z)]
    exact indicator_le_self' (fun _ _ => zero_le_one) z
  have hs := semi_eq_once1 a move (β := β) (d := d) hb x
  have hw : ∀ m, 0 ≤ weightOf n D m := by
    intro m; unfold weightOf; positivity
  have e3 : ∀ m : ℕ, ∑ c : Fin m → Fin (n + 1),
      ENNReal.ofReal (weightOf n D (List.ofFn c).length) * markInt (List.ofFn c).length
        (fun v => ENNReal.ofReal (({y} : Set X).indicator 1 (runW a move (List.ofFn c) v x))) =
      ENNReal.ofReal (weightOf n D m * (once1 a move ^ m) (({y} : Set X).indicator 1) x) := by
    intro m
    simp only [List.length_ofFn]
    rw [← mul_sum, sum_markInt a move ha (hind y), ← ENNReal.ofReal_mul (hw m)]
  rw [tsum_congr e3, ← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hw m)
    (once1_nonneg a move ha (hind y) m x)) hs.summable, hs.tsum_eq]

end FiniteRangeExclusion.Bridge
