/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Line
public import FiniteRangeExclusion.Growth.General.Energy
public import FiniteRangeExclusion.Donsker.Main

/-!
# The rule `L + V` from equilibrium

The fair law is stationary for `L + V`, and the limit from equilibrium follows from that of TASEP.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open FiniteRangeExclusion.Growth.General
open scoped ENNReal NNReal Topology Nat BoundedContinuousFunction

namespace FiniteRangeExclusion.Bridge.Dep

variable {m : ℕ} {V : Pattern m → Pattern m → ℝ} {M n : ℕ}
  (c : Fin (n + 1) → ℤ × Lex (Pattern m))

/-- The mean over the clocks of a function of the state of the ring. -/
theorem integral_ringAt [NeZero (2 * M)] (hc : IsLoop c M) (hV : Admissible m V)
    {t : ℝ} (ht : 0 ≤ t) (f : RingHeight (2 * M) → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ h, 0 ≤ f h ∧ f h ≤ B) (h : RingHeight (2 * M)) :
    ∫ w, f (stateAt (accept V c) (ringMove c M) (ringSeen c M) ((generalRule m V).bound * t) h w) ∂(waitLaw n) =
      (rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).semi t f h := by
  have bpos := bound_pos (m := m) (V := V)
  have ha : ∀ k q, 0 ≤ accept V c k q ∧ accept V c k q ≤ 1 := fun k q =>
    accept_mem V c hV (fun k => ((hc.mem (c k)).1 ⟨k, rfl⟩).2) k q
  have hl : ∀ x ∈ [(t, f)], 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨ht, hf⟩
  have i := lintegral_walk (accept V c) (ringMove c M) (ringSeen c M) ha bpos.le hB (g := 1)
    (fun _ => ⟨zero_le_one, hB⟩) _ hl h
  have le := (later_bounds (accept V c) (ringMove c M) (ringSeen c M) (fun k q => (ha k q).1) bpos.le hB
    (g := 1) (fun _ => ⟨zero_le_one, hB⟩) _ hl h).1
  have e : (rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).later [(t, f)] 1 =
      (rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).semi t f := by
    change (rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).semi t
      (fun x => f x * 1) = _
    simp only [mul_one]
  rw [e] at i le
  have m1 : Measurable fun w : Waits n =>
      f (stateAt (accept V c) (ringMove c M) (ringSeen c M) ((generalRule m V).bound * t) h w) := by
    letI : MeasurableSpace (RingHeight (2 * M)) := ⊤
    exact (measurable_from_top (f := f)).comp (measurable_stateAt _ _ _ _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (hf _).1) m1.aestronglyMeasurable]
  have e2 : ∫⁻ w, ENNReal.ofReal (f (stateAt (accept V c) (ringMove c M) (ringSeen c M)
        ((generalRule m V).bound * t) h w)) ∂(waitLaw n) =
      ∫⁻ w, walk (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound 1 [(t, f)] h w ∂(waitLaw n) :=
    lintegral_congr fun w => by simp [walk]
  rw [e2, i, ENNReal.toReal_ofReal le]

/-- The mean of a local function of the state on the line is its mean under the fair law. -/
theorem integral_state_fair (hV : Admissible m V) {t : ℝ} (ht : 0 ≤ t) {W : Finset ℤ}
    {G : Config → ℝ} (hG : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) → G η = G η') {B : ℝ}
    (hB : 1 ≤ B) (hGb : ∀ η, 0 ≤ G η ∧ G η ≤ B) (hGm : Measurable G) :
    ∫ x, G (state (generalRule m V) x.2 t x.1).1 ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))) =
      ∫ η, G η ∂fairLaw := by
  set L : ℝ := ∑ y ∈ W, |(y : ℝ)| with hL
  have hLW : ∀ y ∈ W, |(y : ℝ)| ≤ L := fun y hy =>
    single_le_sum (f := fun y : ℤ => |(y : ℝ)|) (fun _ _ => abs_nonneg _) hy
  have F : LocalFunctional (fun S => G (S t).1) [t] L B := by
    refine ⟨fun S => (hGb _).1, fun S => (hGb _).2, fun S S' h => ?_, fun S hS => ?_,
      fun s hs => ?_⟩
    · refine hG _ _ fun y hy => ?_
      exact (h t (List.mem_singleton_self t)).1 y (hLW y hy)
    · exact hGm.comp (measurable_fst.comp (hS t))
    · rw [List.mem_singleton] at hs
      rw [hs]; exact ht
  have t1 := tendsto_ring_line hV F
  have t2 := tendsto_ringAverage hG
  refine tendsto_nhds_unique t1 (t2.congr' ?_)
  filter_upwards [eventually_ge_atTop (2 * m + 2)] with M hM
  haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
  set c := loopClock m (Nat.succ_pos M) with hcdef
  have hc : IsLoop c (M + 1) := isLoop m (Nat.succ_pos M)
  set obs : (ZMod (2 * (M + 1)) → Bool) → ℝ :=
    fun τ => G (fun y => τ (y : ZMod (2 * (M + 1)))) with hobs
  have e0 : (fun h : RingHeight (2 * (M + 1)) => G (proj h).1) =
      fun h => obs (occupation h) := rfl
  have e1 : (fun h : RingHeight (2 * (M + 1)) =>
      ∫ ω, G (ringAt V c h ω t).1 ∂(clockLaw (Lex (Pattern m)))) =
      (rulesOf (accept V c) (ringMove c (M + 1)) (ringSeen c (M + 1))
        (generalRule m V).bound).semi t (fun h => obs (occupation h)) := by
    funext h
    rw [← integral_ringAt c hc hV ht (fun h => obs (occupation h)) hB (fun _ => hGb _) h]
    have mp := measurePreserving_pick c hc.injective
    have m1 : Measurable fun w : Waits ((loopSet m (M + 1)).card - 1) =>
        obs (occupation (stateAt (accept V c) (ringMove c (M + 1)) (ringSeen c (M + 1))
          ((generalRule m V).bound * t) h w)) := by
      letI : MeasurableSpace (RingHeight (2 * (M + 1))) := ⊤
      exact (measurable_from_top (f := fun h => obs (occupation h))).comp
        (measurable_stateAt _ _ _ _ _)
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable m1.aestronglyMeasurable]
    rfl
  rw [e1, e0]
  exact (ringAverage_semi c hV hc (by omega) t obs).symm

/-- **The fair law is stationary.** -/
theorem map_state_fairLaw (hV : Admissible m V) {t : ℝ} (ht : 0 ≤ t) :
    (fairLaw.prod (clockLaw (Lex (Pattern m)))).map (fun x => (state (generalRule m V) x.2 t x.1).1) = fairLaw := by
  have m : Measurable fun x : Config × Marks (Lex (Pattern m)) => (state (generalRule m V) x.2 t x.1).1 :=
    measurable_fst.comp (Donsker.measurable_state _ (measurable_rate_general hV) _)
  have prob : IsProbabilityMeasure ((fairLaw.prod (clockLaw (Lex (Pattern m)))).map
      (fun x => (state (generalRule m V) x.2 t x.1).1)) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  -- it is enough to compare the cylinders
  have cyl : ∀ (W : Finset ℤ) (a : ℤ → Bool),
      (fairLaw.prod (clockLaw (Lex (Pattern m)))).map (fun x => (state (generalRule m V) x.2 t x.1).1)
        (Set.pi (W : Set ℤ) fun y => {a y}) = fairLaw (Set.pi (W : Set ℤ) fun y => {a y}) := by
    intro W a
    set S : Set Config := Set.pi (W : Set ℤ) fun y => {a y} with hS
    have Sm : MeasurableSet S :=
      MeasurableSet.pi W.countable_toSet fun _ _ => measurableSet_singleton _
    have loc : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) →
        S.indicator (1 : Config → ℝ) η = S.indicator 1 η' := by
      intro η η' h
      have : η ∈ S ↔ η' ∈ S := by
        simp only [hS, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
        exact forall₂_congr fun y hy => by rw [h y hy]
      by_cases c : η ∈ S
      · rw [indicator_of_mem c, indicator_of_mem (this.1 c)]
        rfl
      · rw [indicator_of_notMem c, indicator_of_notMem (mt this.2 c)]
    have bnd : ∀ η : Config, 0 ≤ S.indicator (1 : Config → ℝ) η ∧ S.indicator (1 : Config → ℝ) η ≤ 1 := by
      intro η
      by_cases c : η ∈ S <;> simp [c]
    have h := integral_state_fair hV ht loc le_rfl bnd (measurable_const.indicator Sm)
    have im := integral_map (μ := fairLaw.prod (clockLaw (Lex (Pattern m)))) m.aemeasurable
      (f := S.indicator (1 : Config → ℝ))
      (measurable_const.indicator Sm).aestronglyMeasurable
    rw [← im, integral_indicator_one Sm, integral_indicator_one Sm] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  unfold fairLaw at cyl ⊢
  refine Measure.eq_infinitePi _ fun W s hs => ?_
  classical
  -- a box with arbitrary sides is a finite union of boxes with single points
  have split : Set.pi (W : Set ℤ) s =
      ⋃ a ∈ W.pi (fun y => univ.filter fun b => b ∈ s y),
        Set.pi (W : Set ℤ) fun y => {if h : y ∈ W then a y h else false} := by
    ext η
    simp only [Set.mem_pi, Finset.mem_coe, mem_iUnion, Finset.mem_pi, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      refine ⟨fun y _ => η y, fun y hy => h y hy, fun y hy => ?_⟩
      rw [dif_pos hy]
    · rintro ⟨a, ha, h⟩ y hy
      rw [h y hy, dif_pos hy]
      exact ha y hy
  have disj : ((W.pi fun y => univ.filter fun b => b ∈ s y : Finset (∀ y ∈ W, Bool)) :
      Set (∀ y ∈ W, Bool)).PairwiseDisjoint
      (fun a => Set.pi (W : Set ℤ) fun y => ({if h : y ∈ W then a y h else false} : Set Bool)) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun η ha hb => hab ?_
    funext y hy
    have h1 := ha y hy
    have h2 := hb y hy
    simp only [dif_pos hy, Set.mem_singleton_iff] at h1 h2
    exact h1.symm.trans h2
  have meas : ∀ a ∈ W.pi (fun y => univ.filter fun b => b ∈ s y), MeasurableSet
      (Set.pi (W : Set ℤ) fun y => ({if h : y ∈ W then a y h else false} : Set Bool)) :=
    fun a _ => MeasurableSet.pi W.countable_toSet fun _ _ => measurableSet_singleton _
  have eq := fun a : ∀ y ∈ W, Bool => cyl W (fun y => if h : y ∈ W then a y h else false)
  have u := measure_biUnion_finset (μ := Measure.infinitePi fun _ : ℤ => siteLaw 0) disj meas
  rw [← split] at u
  have v := measure_biUnion_finset (μ := (Measure.prod (Measure.infinitePi fun _ : ℤ => siteLaw 0)
    (clockLaw (Lex (Pattern m)))).map (fun x => (state (generalRule m V) x.2 t x.1).1)) disj meas
  rw [← split] at v
  rw [v, sum_congr rfl fun a _ => eq a, ← u, Measure.infinitePi_pi _ fun y hy => hs y hy]

/-- The value of `H_T` for `L + V`. -/
noncomputable def value (V : Pattern m → Pattern m → ℝ) (T : ℝ)
    (w : Config × Marks (Lex (Pattern m))) (time x : ℝ) : ℝ :=
  - scaledHeight (generalRule m V) 1 T w.2 w.1 0 time x

theorem measurable_value (hV : Admissible m V) (T time x : ℝ) :
    Measurable fun w : Config × Marks (Lex (Pattern m)) => value V T w time x :=
  (Donsker.measurable_scaledHeight_rule (generalRule m V) (measurable_rate_general hV)
    1 T time x).neg

theorem heightVector_apply (T : ℝ) {k : ℕ} (t : Fin k → ℝ)
    (w : Config × Marks (Lex (Pattern m))) (i : Fin (k + 1)) (x : ℝ) :
    heightVector (generalRule m V) 1 T t w i x =
      value V T w ((Fin.cons 0 t : Fin (k + 1) → ℝ) i) x := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    unfold heightVector value
    simp only [Fin.cons_succ]
    rfl

section Looks

variable {J : ℕ}

/-- **The values are close to the looks.** -/
theorem tendsto_value_sub_line (hV : Admissible m V) (time x : Fin J → ℝ) (t0 : ∀ i, 0 ≤ time i)
    (f : Fin J → ℝ → ℝ) (hf : ∀ i, Test (f i)) (l : List (Fin J))
    (hl : l.Pairwise fun i j => time i ≤ time j) (all : ∀ g : Fin J → ℝ, (l.map g).prod = ∏ i, g i) :
    Tendsto (fun R : ℝ =>
      ∫ w, ∏ i, f i (value V (R ^ 3) w (time i) (x i)) ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))) -
      Window.Local.lineOf (ruleK V) R (looksAt time (fun i R => ⌊2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋)
        (fun i u => f i (-(2 ^ (1 / 3 : ℝ)) * u)) 0 l)) atTop (𝓝 0) := by
  set site : Fin J → ℝ → ℤ := fun i R => ⌊2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋ with hsite
  set test : Fin J → ℝ → ℝ := fun i u => f i (-(2 ^ (1 / 3 : ℝ)) * u) with htest
  set P := looksAt time site test 0 l with hP
  choose Λ Λ0 hΛ using fun i => (hf i).lipschitz
  set L : ℝ := ∑ i, Λ i with hL
  have L0 : 0 ≤ L := sum_nonneg fun i _ => Λ0 i
  have hΛL : ∀ i u v, |f i u - f i v| ≤ L * |u - v| := fun i u v =>
    (hΛ i u v).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun j _ => Λ0 j) (Finset.mem_univ i)) (abs_nonneg _))
  set c : ℝ := 2 ^ (1 / 3 : ℝ) with hc
  have c0 : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  set K : ℝ := (univ : Finset (Fin J)).card * 2 ^ (univ : Finset (Fin J)).card * (L * c) with hK
  have bound : ∀ R : ℝ, 1 ≤ R →
      |∫ w, ∏ i, f i (value V (R ^ 3) w (time i) (x i)) ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))) -
        Window.Local.lineOf (ruleK V) R P| ≤ K / R := by
    intro R hR
    have R0 : 0 < R := zero_lt_one.trans_le hR
    have facts := mem_looksAt time site test l 0 hl fun i _ => t0 i
    have waits : ∀ r ∈ P, 0 ≤ r.wait := fun r hr => (facts r hr).1
    have meas : ∀ r ∈ P, Measurable r.test := by
      intro r hr
      obtain ⟨i, _, e⟩ := (facts r hr).2
      rw [e]
      exact (hf i).continuous.measurable.comp (measurable_id.const_mul _)
    have bd : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ 2 := by
      intro r hr u
      obtain ⟨i, _, e⟩ := (facts r hr).2
      rw [e]
      exact ⟨(hf i).nonneg _, (hf i).le _⟩
    rw [lineOf_eq hV R0.le waits meas bd one_le_two]
    set Va : Config × Marks (Lex (Pattern m)) → ℝ := fun w =>
      ∏ i, f i (value V (R ^ 3) w (time i) (x i)) with hVa
    set U : Config × Marks (Lex (Pattern m)) → ℝ := fun w =>
      lookProd R (fun s => state (generalRule m V) w.2 (s * R ^ 3) w.1) 0 P with hU
    have mV : Measurable Va := Finset.measurable_prod _ fun i _ =>
      (hf i).continuous.measurable.comp (measurable_value hV _ _ _)
    have mU : Measurable U := measurable_lookProd meas
      (S := fun s (w : Config × Marks (Lex (Pattern m))) => state (generalRule m V) w.2 (s * R ^ 3) w.1)
      (fun s => Donsker.measurable_state _ (measurable_rate_general hV) _) 0
    have bU : ∀ w, ‖U w‖ ≤ 2 ^ P.length := by
      intro w
      have h := lookProd_bounds (R := R) bd zero_le_two
        (fun s => state (generalRule m V) w.2 (s * R ^ 3) w.1) 0
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    have iV : Integrable Va (fairLaw.prod (clockLaw (Lex (Pattern m)))) := by
      refine Integrable.of_bound mV.aestronglyMeasurable (2 ^ J) (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hf i).nonneg _)]
      refine (prod_le_prod₀ (fun i _ => (hf i).nonneg _) fun i _ => (hf i).le _).trans
        (le_of_eq ?_)
      rw [prod_const, card_univ, Fintype.card_fin]
    have iU : Integrable U (fairLaw.prod (clockLaw (Lex (Pattern m)))) :=
      Integrable.of_bound mU.aestronglyMeasurable _ (ae_of_all _ bU)
    rw [← integral_sub iV iU, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K / R) (ae_of_all _ fun w => ?_)).trans
      (le_of_eq (by simp))
    have eU : U w = ∏ i, f i (-c * (((heightOf
        (state (generalRule m V) w.2 (time i * R ^ 3) w.1).1
        (2 * (state (generalRule m V) w.2 (time i * R ^ 3) w.1).2) (site i R) : ℝ) -
          time i * R ^ 3 / 2) / R)) := by
      rw [hU]
      change lookProd R _ 0 (looksAt time site test 0 l) = _
      rw [lookProd_looksAt, all]
    rw [Real.norm_eq_abs, eU]
    have near : ∀ i, |f i (value V (R ^ 3) w (time i) (x i)) - f i (-c * (((heightOf
        (state (generalRule m V) w.2 (time i * R ^ 3) w.1).1
        (2 * (state (generalRule m V) w.2 (time i * R ^ 3) w.1).2) (site i R) : ℝ) -
          time i * R ^ 3 / 2) / R))| ≤ L * c / R := by
      intro i
      set S := state (generalRule m V) w.2 (time i * R ^ 3) w.1 with hS
      set h : ℤ → ℤ := heightOf S.1 (2 * S.2) with hh
      set z : ℝ := 2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ) with hz
      have ev : value V (R ^ 3) w (time i) (x i) =
          -(c / R * (interp (fun y => (h y : ℝ)) z - time i * R ^ 3 / 2)) := by
        unfold value scaledHeight rescale
        rw [rpow_scale R0, zero_add, div_one]
      have es : site i R = ⌊z⌋ := rfl
      refine (hΛL i _ _).trans ?_
      rw [mul_div_assoc L c R]
      refine mul_le_mul_of_nonneg_left ?_ L0
      rw [ev, es]
      have e : -(c / R * (interp (fun y => (h y : ℝ)) z - time i * R ^ 3 / 2)) -
          -c * (((h ⌊z⌋ : ℝ) - time i * R ^ 3 / 2) / R) =
          -(c / R * (interp (fun y => (h y : ℝ)) z - (h ⌊z⌋ : ℝ))) := by ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (div_nonneg c0 R0.le)]
      refine mul_le_of_le_one_right (div_nonneg c0 R0.le) ?_
      refine (abs_interp_sub_le (fun y => (h y : ℝ)) z).trans (le_of_eq ?_)
      have := abs_heightOf_succ S.1 (2 * S.2) ⌊z⌋
      rw [← hh] at this
      exact_mod_cast this
    refine (abs_prod_sub_prod_le' univ one_le_two (fun i _ => ⟨(hf i).nonneg _, (hf i).le _⟩)
      (fun i _ => ⟨(hf i).nonneg _, (hf i).le _⟩) (fun i _ => near i)
      (div_nonneg (mul_nonneg L0 c0) R0.le)).trans (le_of_eq ?_)
    rw [hK]
    ring
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto
    (fun R : ℝ => K / R) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [Real.norm_eq_abs]
  exact bound R hR

/-- **The transfer** of the looks from TASEP to a jump law of finite range. -/
theorem tendsto_products (hV : Admissible m V)
    (H : EquilibriumLimit (exclusion tasep) 1)
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t))
    (β : Measure C(ℝ, ℝ)) (hβ : IsBrownianLaw β) (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (htm : StrictMono t) (τ : Fin J → Fin (n + 1)) (x : Fin J → ℝ) (f : Fin J → ℝ → ℝ)
    (hf : ∀ i, Test (f i)) :
    Tendsto (fun T => ∫ w, ∏ i, f i (heightVector (generalRule m V) 1 T t w (τ i) (x i))
        ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) atTop
      (𝓝 (∫ h, pathMeanFrom κ t h (fun r => ∏ i, f i (r (τ i) (x i))) ∂β)) := by
  set y : ℝ := ∫ h, pathMeanFrom κ t h (fun r => ∏ i, f i (r (τ i) (x i))) ∂β with hy
  set time : Fin J → ℝ := fun i => (Fin.cons 0 t : Fin (n + 1) → ℝ) (τ i) with htime
  have t0 : ∀ i, 0 ≤ time i := by
    intro i
    have : ∀ k : Fin (n + 1), 0 ≤ (Fin.cons 0 t : Fin (n + 1) → ℝ) k := fun k => by
      induction k using Fin.cases with
      | zero => simp
      | succ j => simpa using (ht j).le
    exact this _
  set σ := Tuple.sort time with hσ
  set l := List.ofFn σ with hl
  have sorted : l.Pairwise fun i j => time i ≤ time j := by
    rw [hl, List.pairwise_ofFn]
    exact fun i j hij => Tuple.monotone_sort time hij.le
  have all : ∀ g : Fin J → ℝ, (l.map g).prod = ∏ i, g i := by
    intro g
    rw [hl, List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp σ g
  set site : Fin J → ℝ → ℤ := fun i R => ⌊2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋ with hsite
  set test : Fin J → ℝ → ℝ := fun i u => f i (-(2 ^ (1 / 3 : ℝ)) * u) with htest
  set P := looksAt time site test 0 l with hP
  have vals : ∀ T : ℝ,
      (fun w : Config × Marks (Lex (Pattern m)) =>
          ∏ i, f i (heightVector (generalRule m V) 1 T t w (τ i) (x i))) =
        fun w => ∏ i, f i (value V T w (time i) (x i)) := by
    intro T
    funext w
    exact prod_congr rfl fun i _ => by rw [heightVector_apply]
  have valsT : ∀ T : ℝ,
      (fun w : Config × Marks ℤ => ∏ i, f i (heightVector (exclusion tasep) 1 T t w (τ i) (x i))) =
        fun w => ∏ i, f i (Bridge.value tasep 1 T w (time i) (x i)) := by
    intro T
    funext w
    exact prod_congr rfl fun i _ => by rw [Bridge.heightVector_apply]
  -- TASEP
  have tas : Tendsto (fun T => ∫ w, ∏ i, f i (Bridge.value tasep 1 T w (time i) (x i))
      ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 y) := by
    have cont : Continuous fun r : Fin (n + 1) → C(ℝ, ℝ) => ∏ i, f i (r (τ i) (x i)) :=
      continuous_finsetProd _ fun i _ => (hf i).continuous.comp
        ((continuous_eval_const (x i)).comp (continuous_apply _))
    set F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      _ cont (2 ^ J) (fun r => by
        rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hf i).nonneg _)]
        refine (prod_le_prod₀ (fun i _ => (hf i).nonneg _) fun i _ => (hf i).le _).trans
          (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin]) with hF
    have h := (H κ hκ β hβ n t ht htm).1 F
    refine h.congr fun T => ?_
    exact congrArg (fun g => ∫ w, g w ∂(fairLaw.prod (clockLaw ℤ))) (valsT T)
  have supT : tasep.support.Nonempty := by rw [tasep_support]; exact singleton_nonempty _
  have cube : Tendsto (fun R : ℝ => R ^ 3) atTop atTop := tendsto_pow_atTop three_ne_zero
  have tasLine : Tendsto (fun R => lineProduct (Finsupp.single 1 1) R P) atTop (𝓝 y) := by
    have q : ∀ v : ℤ, (Finsupp.single 1 1 : ℤ →₀ ℝ) v = tasep v / (1 : ℝ) := by
      intro v
      rw [div_one]
      unfold tasep
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split <;> simp
    have diff := Bridge.tendsto_value_sub_line supT one_pos q time x t0 f hf l sorted all
    have h := (tas.comp cube).sub diff
    rw [sub_zero] at h
    exact h.congr fun R => sub_sub_cancel _ _
  -- the other jump law
  have tame : ∀ r ∈ P, r.Tame 2 ((∑ i, Classical.choose (hf i).lipschitz) * 2 ^ (1 / 3 : ℝ)) := by
    intro r hr
    have facts := mem_looksAt time site test l 0 sorted (fun i _ => t0 i) r hr
    obtain ⟨w0, i, _, e⟩ := facts
    have c0 : (0 : ℝ) ≤ 2 ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
    refine ⟨w0, fun u => ?_, fun u v => ?_⟩
    · rw [e, htest]
      rw [abs_of_nonneg ((hf i).nonneg _)]
      exact (hf i).le _
    · have h := (Classical.choose_spec (hf i).lipschitz).2
      rw [e, htest]
      refine (h _ _).trans ?_
      have n1 : |-(2 ^ (1 / 3 : ℝ)) * u - -(2 ^ (1 / 3 : ℝ)) * v| =
          2 ^ (1 / 3 : ℝ) * |u - v| := by
        rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg c0]
      rw [n1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ c0) (abs_nonneg _)
      exact single_le_sum (f := fun j => Classical.choose (hf j).lipschitz)
        (fun j _ => (Classical.choose_spec (hf j).lipschitz).1) (Finset.mem_univ i)
  have sites : ∀ r ∈ P, ∀ R : ℝ, 1 ≤ R →
      |((r.site R : ℤ) : ℝ)| ≤ (∑ i, (2 * |x i| + 1)) * R ^ 2 := by
    intro r hr R hR
    obtain ⟨_, i, e, _⟩ := mem_looksAt time site test l 0 sorted (fun i _ => t0 i) r hr
    rw [e]
    refine (abs_site_le (x i) hR).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact single_le_sum (f := fun j => 2 * |x j| + 1) (fun j _ => by positivity) (Finset.mem_univ i)
  have line := Window.Local.late_limit (admissibleRule hV) tame sites tasLine
  have diff := tendsto_value_sub_line hV time x t0 f hf l sorted all
  have h := diff.add line
  rw [zero_add] at h
  have h3 : Tendsto (fun R : ℝ => ∫ w, ∏ i, f i (value V (R ^ 3) w (time i) (x i))
      ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) atTop (𝓝 y) :=
    h.congr fun R => sub_add_cancel _ _
  have root : Tendsto (fun T : ℝ => T ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine (h3.comp root).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have e : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
    have := Real.rpow_inv_natCast_pow hT (n := 3) (by norm_num)
    rwa [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  change ∫ w, ∏ i, f i (value V ((T ^ (1 / 3 : ℝ)) ^ 3) w (time i) (x i))
    ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))) = _
  rw [e]
  exact congrArg (fun g => ∫ w, g w ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) (vals T).symm

theorem equilibriumLimit_of_tasep (H : EquilibriumLimit (exclusion tasep) 1)
    (hV : Admissible m V) : EquilibriumLimit (generalRule m V) 1 := by
  intro κ hκ β hβ n t ht0 htm
  have := hβ.1
  have hd : ∀ i : Fin n, IsMarkovKernel (κ (increments t i)) := by
    intro i
    refine (hκ _ ?_).markov
    unfold increments
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · simpa using ht0 ⟨0, hi⟩
    · have e : (⟨i + 1, hi⟩ : Fin n).castSucc =
          (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n).succ := rfl
      rw [e, Fin.cons_succ]
      exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  have := Donsker.isMarkovKernel_chainKernel κ n (increments t) hd
  set Q : Measure (C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ))) :=
    β.compProd (Donsker.chainKernel κ n (increments t)) with hQ
  set Z₀ : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) → Fin (n + 1) → C(ℝ, ℝ) := fun q => Fin.cons q.1 q.2
    with hZ₀
  have mZ : Measurable Z₀ := Donsker.measurable_cons n
  have limit : ∀ G : (Fin (n + 1) → C(ℝ, ℝ)) → ℝ, Measurable G → ∀ M : ℝ, (∀ r, |G r| ≤ M) →
      ∫ q, G (Z₀ q) ∂Q = ∫ h, pathMeanFrom κ t h G ∂β := by
    intro G mG M bG
    have i : Integrable (fun q => G (Z₀ q)) Q :=
      Integrable.of_bound (mG.comp mZ).aestronglyMeasurable M (ae_of_all _ fun q => bG _)
    rw [hQ, Measure.integral_compProd (hQ ▸ i)]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    exact Donsker.integral_chainKernel κ n (increments t) hd h (fun r => G (Fin.cons h r))
      (mG.comp (mZ.comp (measurable_const.prodMk measurable_id))) (fun r => bG _)
  have fdd : ∀ s : Finset ℝ, ∀ G : (Fin (n + 1) × s → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, G (fun q => heightVector (generalRule m V) 1 T t ω q.1 q.2)
        ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) atTop (𝓝 (∫ ω, G (fun q => Z₀ ω q.1 q.2) ∂Q)) := by
    intro s G
    set N := Fintype.card (Fin (n + 1) × s) with hN
    set ix : Fin N ≃ Fin (n + 1) × s := (Fintype.equivFin (Fin (n + 1) × s)).symm with hix
    set Va : ℝ → Config × Marks (Lex (Pattern m)) → Fin N → ℝ := fun T w i =>
      heightVector (generalRule m V) 1 T t w (ix i).1 ((ix i).2 : ℝ) with hVa
    set Z : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) → Fin N → ℝ := fun q i =>
      Z₀ q (ix i).1 ((ix i).2 : ℝ) with hZ
    have mV : ∀ T, Measurable (Va T) := by
      intro T
      refine measurable_pi_iff.2 fun i => ?_
      simp only [hVa, heightVector_apply]
      exact measurable_value hV _ _ _
    have mZ' : Measurable Z := measurable_pi_iff.2 fun i =>
      (continuous_eval_const ((ix i).2 : ℝ)).measurable.comp
        ((measurable_pi_apply (ix i).1).comp mZ)
    set Φ : (Fin N → ℝ) → (Fin (n + 1) × s → ℝ) := fun a q => a (ix.symm q) with hΦ
    have cΦ : Continuous Φ := continuous_pi fun q => continuous_apply _
    have back : ∀ g : Fin (n + 1) × s → ℝ, Φ (fun i => g (ix i)) = g := by
      intro g
      funext q
      simp only [hΦ, Equiv.apply_symm_apply]
    have h := tendsto_of_products (μ := fairLaw.prod (clockLaw (Lex (Pattern m)))) (μ' := Q) (V := Va) (Z := Z)
      mV mZ' (fun f hf => ?_) (G.compContinuous ⟨Φ, cΦ⟩)
    · change Tendsto (fun T => ∫ ω, G (Φ (Va T ω)) ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) atTop
        (𝓝 (∫ ω, G (Φ (Z ω)) ∂Q)) at h
      have e1 : ∀ T ω, Φ (Va T ω) =
          fun q => heightVector (generalRule m V) 1 T t ω q.1 q.2 := fun T ω =>
        back fun q => heightVector (generalRule m V) 1 T t ω q.1 q.2
      have e2 : ∀ ω, Φ (Z ω) = fun q => Z₀ ω q.1 q.2 := fun ω => back fun q => Z₀ ω q.1 q.2
      simpa only [e1, e2] using h
    · have conv := tendsto_products hV H κ hκ β hβ n t ht0 htm (fun i => (ix i).1)
        (fun i => ((ix i).2 : ℝ)) f hf
      set F : (Fin (n + 1) → C(ℝ, ℝ)) → ℝ := fun r => ∏ i, f i (r (ix i).1 ((ix i).2 : ℝ))
        with hF
      have mF : Measurable F := Finset.measurable_prod _ fun i _ =>
        (hf i).continuous.measurable.comp ((continuous_eval_const ((ix i).2 : ℝ)).measurable.comp
          (measurable_pi_apply (ix i).1))
      have bF : ∀ r, |F r| ≤ 2 ^ N := by
        intro r
        rw [abs_of_nonneg (prod_nonneg fun i _ => (hf i).nonneg _)]
        refine (prod_le_prod₀ (fun i _ => (hf i).nonneg _) fun i _ => (hf i).le _).trans
          (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin]
      have e := limit F mF _ bF
      change Tendsto (fun T => ∫ ω, ∏ i, f i (Va T ω i) ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) atTop
        (𝓝 (∫ q, F (Z₀ q) ∂Q))
      rw [e]
      exact conv
  have main : ∀ F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, F (heightVector (generalRule m V) 1 T t ω)
        ∂(fairLaw.prod (clockLaw (Lex (Pattern m))))) atTop (𝓝 (∫ h, pathMeanFrom κ t h F ∂β)) := by
    intro F
    have conv := Donsker.equilibrium_of_fdd (P' := Q) (generalRule m V)
      (measurable_rate_general hV) one_pos t
      (fun i => (ht0 i).le) (fun s hs => map_state_fairLaw hV hs) Z₀
      (fun k x => (continuous_eval_const x).measurable.comp ((measurable_pi_apply k).comp mZ))
      fdd F
    rwa [limit F F.continuous.measurable ‖F‖
      (fun r => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)] at conv
  refine ⟨main, fun ρ _ hne F => ?_⟩
  set ρ₀ : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ := ρ.compContinuous ⟨fun v => v 0, continuous_apply 0⟩
    with hρ₀
  have num := main (ρ₀ * F)
  have den := main ρ₀
  have e1 : ∀ h, pathMeanFrom κ t h ⇑(ρ₀ * F) = ρ h * pathMeanFrom κ t h F := by
    intro h
    unfold pathMeanFrom
    rw [← Donsker.chainMean_const_mul]
    rfl
  have e2 : ∀ h, pathMeanFrom κ t h ρ₀ = ρ h := by
    intro h
    exact Donsker.chainMean_const κ (ρ h) n (increments t) hd h
  simp only [e1] at num
  simp only [e2] at den
  exact num.div den hne

end Looks

/-- **The equilibrium statement for `L + V`** follows from TASEP. -/
theorem generalEquilibriumStatement_of_tasep (H : EquilibriumLimit (exclusion tasep) 1) :
    GeneralEquilibriumStatement :=
  fun _ _ hV => equilibriumLimit_of_tasep H hV

end FiniteRangeExclusion.Bridge.Dep
