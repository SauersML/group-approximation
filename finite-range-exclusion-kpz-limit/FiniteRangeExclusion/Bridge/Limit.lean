/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Invariance
public import FiniteRangeExclusion.Bridge.Levy
public import FiniteRangeExclusion.Donsker.ExclusionEquilibrium
public import FiniteRangeExclusion.Donsker.Stationary
public import FiniteRangeExclusion.Growth.Window.LateHeights

/-!
# From TASEP to every exclusion process of finite range

`equilibriumLimit_of_tasep`: if TASEP started from fair coins converges to the KPZ fixed point,
then so does every exclusion process of finite range with positive drift whose jumps generate `ℤ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace FiniteRangeExclusion.Bridge

variable {M : ℕ}

/-- The looks at the times `time i`, in the order of the list. -/
noncomputable def looksAt (time : Fin M → ℝ) (site : Fin M → ℝ → ℤ) (test : Fin M → ℝ → ℝ) :
    ℝ → List (Fin M) → List Look
  | _, [] => []
  | prev, i :: l => ⟨time i - prev, site i, test i⟩ :: looksAt time site test (time i) l

theorem lookProd_looksAt (time : Fin M → ℝ) (site : Fin M → ℝ → ℤ) (test : Fin M → ℝ → ℝ)
    (R : ℝ) (S : ℝ → Config × ℤ) (l : List (Fin M)) (prev : ℝ) :
    lookProd R S prev (looksAt time site test prev l) = (l.map fun i => test i
      (((heightOf (S (time i)).1 (2 * (S (time i)).2) (site i R) : ℝ) -
        time i * R ^ 3 / 2) / R)).prod := by
  induction l generalizing prev with
  | nil => rfl
  | cons i l ih =>
    have e : prev + (time i - prev) = time i := by ring
    simp only [looksAt, lookProd, lookValue, List.map_cons, List.prod_cons]
    rw [e, ih]

theorem mem_looksAt (time : Fin M → ℝ) (site : Fin M → ℝ → ℤ) (test : Fin M → ℝ → ℝ)
    (l : List (Fin M)) (prev : ℝ) (hl : l.Pairwise fun i j => time i ≤ time j)
    (h0 : ∀ i ∈ l, prev ≤ time i) :
    ∀ r ∈ looksAt time site test prev l,
      0 ≤ r.wait ∧ ∃ i, r.site = site i ∧ r.test = test i := by
  induction l generalizing prev with
  | nil => simp [looksAt]
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨sub_nonneg.2 (h0 i (List.mem_cons_self ..)), i, rfl, rfl⟩
    · exact ih (time i) hl.2 (fun j hj => hl.1 j hj) r hr

theorem abs_prod_sub_prod_le' {ι : Type} (s : Finset ι) {a b : ι → ℝ} {B e : ℝ} (hB : 1 ≤ B)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ B) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ B)
    (he : ∀ i ∈ s, |a i - b i| ≤ e) (e0 : 0 ≤ e) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * B ^ s.card * e := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have B0 : 0 ≤ B := zero_le_one.trans hB
    have ha' := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' := fun i hi => hb i (mem_insert_of_mem hi)
    have h := ih ha' hb' fun i hi => he i (mem_insert_of_mem hi)
    have pb0 : 0 ≤ ∏ i ∈ s, b i := prod_nonneg fun i hi => (hb' i hi).1
    have pb : ∏ i ∈ s, b i ≤ B ^ s.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun i hi => (hb' i hi).1) fun i hi => (hb' i hi).2
    have aj := ha j (mem_insert_self _ _)
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have e1 : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg aj.1, abs_of_nonneg pb0]
    have t1 : a j * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ B * (s.card * B ^ s.card * e) :=
      mul_le_mul aj.2 h (abs_nonneg _) B0
    have t2 : |a j - b j| * ∏ i ∈ s, b i ≤ e * B ^ s.card :=
      mul_le_mul (he j (mem_insert_self _ _)) pb pb0 e0
    have mono : B ^ s.card ≤ B ^ (s.card + 1) := pow_le_pow_right₀ hB (Nat.le_succ _)
    have t3 : e * B ^ s.card ≤ B ^ (s.card + 1) * e := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right mono e0
    refine (add_le_add t1 (t2.trans t3)).trans (le_of_eq ?_)
    push_cast
    rw [pow_succ]
    ring

theorem abs_heightOf_succ (η : Config) (a x : ℤ) :
    |heightOf η a (x + 1) - heightOf η a x| = 1 := by
  have key : heightOf η a (x + 1) - heightOf η a x = stepOf (η x) := by
    unfold heightOf
    by_cases h : 0 ≤ x
    · have e : Finset.Ico (0 : ℤ) (x + 1) = insert x (Finset.Ico 0 x) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [if_pos h, if_pos (by omega), e, sum_insert (by simp)]
      ring
    · have e : Finset.Ico x (0 : ℤ) = insert x (Finset.Ico (x + 1) 0) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [if_neg h, e, sum_insert (by simp)]
      by_cases h' : 0 ≤ x + 1
      · have z : x + 1 = 0 := by omega
        rw [if_pos h', z, Finset.Ico_self, sum_empty]
        ring
      · rw [if_neg h']
        ring
  rw [key]
  unfold stepOf
  split <;> rfl

theorem abs_interp_sub_le (f : ℤ → ℝ) (z : ℝ) :
    |interp f z - f ⌊z⌋| ≤ |f (⌊z⌋ + 1) - f ⌊z⌋| := by
  unfold interp
  rw [add_sub_cancel_left, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  have h1 := Int.floor_le z
  have h2 := Int.lt_floor_add_one z
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem rpow_scale {R : ℝ} (hR : 0 < R) :
    (R ^ 3 / 2) ^ (-(1 / 3 : ℝ)) = 2 ^ (1 / 3 : ℝ) / R := by
  have h3 : (R ^ 3) ^ (1 / 3 : ℝ) = R := by
    have := Real.pow_rpow_inv_natCast hR.le (n := 3) (by norm_num)
    rwa [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num), h3, inv_div]

theorem abs_site_le (x : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    |((⌊2 * x * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋ : ℤ) : ℝ)| ≤ (2 * |x| + 1) * R ^ 2 := by
  have R0 : 0 ≤ R := zero_le_one.trans hR
  have s : (R ^ 3 / 2) ^ (2 / 3 : ℝ) ≤ R ^ 2 := by
    have e : (R ^ 3) ^ (2 / 3 : ℝ) = R ^ 2 := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_mul R0, ← Real.rpow_natCast R 2]
      norm_num
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (by linarith [pow_nonneg R0 3]) (by norm_num)
  have s0 : 0 ≤ (R ^ 3 / 2) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  set z := 2 * x * (R ^ 3 / 2) ^ (2 / 3 : ℝ) with hz
  have hz' : |z| ≤ 2 * |x| * R ^ 2 := by
    rw [hz, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg s0]
    exact mul_le_mul_of_nonneg_left s (by positivity)
  have h1 := Int.floor_le z
  have h2 := Int.lt_floor_add_one z
  have R2 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
  have a := abs_le.1 hz'
  rw [abs_le]
  constructor <;> nlinarith

/-- The value of the height function of the process with jump law `p` at the time `time` and the
place `x`, as in `heightVector`. -/
noncomputable def value (p : ℤ →₀ ℝ≥0) (d T : ℝ) (w : Config × Marks ℤ) (time x : ℝ) : ℝ :=
  - scaledHeight (exclusion p) d T w.2 w.1 0 time x

theorem measurable_value (p : ℤ →₀ ℝ≥0) (d T time x : ℝ) :
    Measurable fun w : Config × Marks ℤ => value p d T w time x := by
  have h := Donsker.measurable_scaledHeight p d T time x
  exact (h.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).neg

theorem heightVector_apply (p : ℤ →₀ ℝ≥0) (d T : ℝ) {n : ℕ} (t : Fin n → ℝ)
    (w : Config × Marks ℤ) (k : Fin (n + 1)) (x : ℝ) :
    heightVector (exclusion p) d T t w k x =
      value p d T w ((Fin.cons 0 t : Fin (n + 1) → ℝ) k) x := by
  induction k using Fin.cases with
  | zero => rfl
  | succ i =>
    unfold heightVector value
    simp only [Fin.cons_succ]
    rfl

/-- **The values are close to the looks.** -/
theorem tendsto_value_sub_line {p : ℤ →₀ ℝ≥0} (hp : p.support.Nonempty) {d : ℝ} (hd : 0 < d)
    {q : ℤ →₀ ℝ} (hq : ∀ v, q v = p v / d) (time x : Fin M → ℝ) (t0 : ∀ i, 0 ≤ time i)
    (f : Fin M → ℝ → ℝ) (hf : ∀ i, Test (f i)) (l : List (Fin M))
    (hl : l.Pairwise fun i j => time i ≤ time j) (all : ∀ g : Fin M → ℝ, (l.map g).prod = ∏ i, g i) :
    Tendsto (fun R : ℝ =>
      ∫ w, ∏ i, f i (value p d (R ^ 3) w (time i) (x i)) ∂(fairLaw.prod (clockLaw ℤ)) -
      lineProduct q R (looksAt time (fun i R => ⌊2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋)
        (fun i u => f i (-(2 ^ (1 / 3 : ℝ)) * u)) 0 l)) atTop (𝓝 0) := by
  set site : Fin M → ℝ → ℤ := fun i R => ⌊2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋ with hsite
  set test : Fin M → ℝ → ℝ := fun i u => f i (-(2 ^ (1 / 3 : ℝ)) * u) with htest
  set P := looksAt time site test 0 l with hP
  choose Λ Λ0 hΛ using fun i => (hf i).lipschitz
  set L : ℝ := ∑ i, Λ i with hL
  have L0 : 0 ≤ L := sum_nonneg fun i _ => Λ0 i
  have hΛL : ∀ i u v, |f i u - f i v| ≤ L * |u - v| := fun i u v =>
    (hΛ i u v).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun j _ => Λ0 j) (mem_univ i)) (abs_nonneg _))
  set c : ℝ := 2 ^ (1 / 3 : ℝ) with hc
  have c0 : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  set K : ℝ := (univ : Finset (Fin M)).card * 2 ^ (univ : Finset (Fin M)).card * (L * c) with hK
  have bound : ∀ R : ℝ, 1 ≤ R →
      |∫ w, ∏ i, f i (value p d (R ^ 3) w (time i) (x i)) ∂(fairLaw.prod (clockLaw ℤ)) -
        lineProduct q R P| ≤ K / R := by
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
    rw [lineProduct_eq hp hd hq R0.le waits meas bd one_le_two]
    set V : Config × Marks ℤ → ℝ := fun w =>
      ∏ i, f i (value p d (R ^ 3) w (time i) (x i)) with hV
    set U : Config × Marks ℤ → ℝ := fun w =>
      lookProd R (fun s => state (exclusion p) w.2 (s * R ^ 3 / d) w.1) 0 P with hU
    have mV : Measurable V := Finset.measurable_prod _ fun i _ =>
      (hf i).continuous.measurable.comp (measurable_value _ _ _ _ _)
    have mU : Measurable U := measurable_lookProd meas
      (S := fun s (w : Config × Marks ℤ) => state (exclusion p) w.2 (s * R ^ 3 / d) w.1)
      (fun s => Donsker.measurable_state _ (Donsker.measurable_rate_exclusion p) _) 0
    have bU : ∀ w, ‖U w‖ ≤ 2 ^ P.length := by
      intro w
      have h := lookProd_bounds (R := R) bd zero_le_two
        (fun s => state (exclusion p) w.2 (s * R ^ 3 / d) w.1) 0
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    have iV : Integrable V (fairLaw.prod (clockLaw ℤ)) := by
      refine Integrable.of_bound mV.aestronglyMeasurable (2 ^ M) (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hf i).nonneg _)]
      refine (prod_le_prod₀ (fun i _ => (hf i).nonneg _) fun i _ => (hf i).le _).trans
        (le_of_eq ?_)
      rw [prod_const, card_univ, Fintype.card_fin]
    have iU : Integrable U (fairLaw.prod (clockLaw ℤ)) :=
      Integrable.of_bound mU.aestronglyMeasurable _ (ae_of_all _ bU)
    rw [← integral_sub iV iU, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K / R) (ae_of_all _ fun w => ?_)).trans
      (le_of_eq (by simp))
    have eU : U w = ∏ i, f i (-c * (((heightOf
        (state (exclusion p) w.2 (time i * R ^ 3 / d) w.1).1
        (2 * (state (exclusion p) w.2 (time i * R ^ 3 / d) w.1).2) (site i R) : ℝ) -
          time i * R ^ 3 / 2) / R)) := by
      rw [hU]
      change lookProd R _ 0 (looksAt time site test 0 l) = _
      rw [lookProd_looksAt, all]
    rw [Real.norm_eq_abs, eU]
    have near : ∀ i, |f i (value p d (R ^ 3) w (time i) (x i)) - f i (-c * (((heightOf
        (state (exclusion p) w.2 (time i * R ^ 3 / d) w.1).1
        (2 * (state (exclusion p) w.2 (time i * R ^ 3 / d) w.1).2) (site i R) : ℝ) -
          time i * R ^ 3 / 2) / R))| ≤ L * c / R := by
      intro i
      set S := state (exclusion p) w.2 (time i * R ^ 3 / d) w.1 with hS
      set h : ℤ → ℤ := heightOf S.1 (2 * S.2) with hh
      set z : ℝ := 2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ) with hz
      have ev : value p d (R ^ 3) w (time i) (x i) =
          -(c / R * (interp (fun y => (h y : ℝ)) z - time i * R ^ 3 / 2)) := by
        unfold value scaledHeight rescale
        rw [rpow_scale R0, zero_add]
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

/-! ## The jump laws -/

/-- The jump law with real rates. -/
noncomputable def realLaw (p : ℤ →₀ ℝ≥0) : ℤ →₀ ℝ := p.mapRange ((↑) : ℝ≥0 → ℝ) NNReal.coe_zero

theorem realLaw_apply (p : ℤ →₀ ℝ≥0) (v : ℤ) : realLaw p v = p v := rfl

theorem drift_realLaw (p : ℤ →₀ ℝ≥0) : Loops.drift (realLaw p) = drift p := by
  unfold Loops.drift realLaw drift
  rw [Finsupp.sum_mapRange_index (fun v => zero_mul _)]
  exact sum_congr rfl fun v _ => mul_comm _ _

theorem symmIrreducible_realLaw {p : ℤ →₀ ℝ≥0} (h : Generates p) :
    Loops.SymmIrreducible (realLaw p) := by
  set E : ℤ → ℤ → Prop := fun a b => 0 < realLaw p (b - a) + realLaw p (a - b) with hE
  have symm : ∀ a b, Relation.ReflTransGen E a b → Relation.ReflTransGen E b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ e ih =>
      refine .head ?_ ih
      change 0 < _
      rw [add_comm]
      exact e
  have key : ∀ v ∈ AddSubgroup.closure {v : ℤ | 0 < p v + p (-v)},
      ∀ a : ℤ, Relation.ReflTransGen E a (a + v) := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem u hu =>
      intro a
      refine .single ?_
      change 0 < realLaw p (a + u - a) + realLaw p (a - (a + u))
      rw [add_sub_cancel_left, sub_add_cancel_left, realLaw_apply, realLaw_apply]
      exact_mod_cast hu
    | zero => intro a; rw [add_zero]
    | add u w _ _ hu hw =>
      intro a
      rw [← add_assoc]
      exact (hu a).trans (hw (a + u))
    | neg u _ hu =>
      intro a
      have := hu (a + -u)
      rw [neg_add_cancel_right] at this
      exact symm _ _ this
  intro a b
  have := key (b - a) (h.symm ▸ AddSubgroup.mem_top _) a
  rwa [add_sub_cancel] at this

/-- TASEP: particles jump one step to the right at rate one. -/
noncomputable def tasep : ℤ →₀ ℝ≥0 := Finsupp.single 1 1

theorem tasep_support : tasep.support = {1} := Finsupp.support_single 1 one_ne_zero

theorem drift_tasep : drift tasep = 1 := by
  unfold drift
  rw [tasep_support, sum_singleton]
  simp [tasep]

/-- **The transfer** of the looks from TASEP to a jump law of finite range. -/
theorem tendsto_products {p : ℤ →₀ ℝ≥0} (hd : 0 < drift p) (hgen : Generates p)
    (H : EquilibriumLimit (exclusion tasep) 1)
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t))
    (β : Measure C(ℝ, ℝ)) (hβ : IsBrownianLaw β) (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (htm : StrictMono t) (τ : Fin M → Fin (n + 1)) (x : Fin M → ℝ) (f : Fin M → ℝ → ℝ)
    (hf : ∀ i, Test (f i)) :
    Tendsto (fun T => ∫ w, ∏ i, f i (heightVector (exclusion p) (drift p) T t w (τ i) (x i))
        ∂(fairLaw.prod (clockLaw ℤ))) atTop
      (𝓝 (∫ h, pathMeanFrom κ t h (fun r => ∏ i, f i (r (τ i) (x i))) ∂β)) := by
  set y : ℝ := ∫ h, pathMeanFrom κ t h (fun r => ∏ i, f i (r (τ i) (x i))) ∂β with hy
  set time : Fin M → ℝ := fun i => (Fin.cons 0 t : Fin (n + 1) → ℝ) (τ i) with htime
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
  have all : ∀ g : Fin M → ℝ, (l.map g).prod = ∏ i, g i := by
    intro g
    rw [hl, List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp σ g
  set site : Fin M → ℝ → ℤ := fun i R => ⌊2 * x i * (R ^ 3 / 2) ^ (2 / 3 : ℝ)⌋ with hsite
  set test : Fin M → ℝ → ℝ := fun i u => f i (-(2 ^ (1 / 3 : ℝ)) * u) with htest
  set P := looksAt time site test 0 l with hP
  have vals : ∀ (p' : ℤ →₀ ℝ≥0) (d T : ℝ),
      (fun w : Config × Marks ℤ => ∏ i, f i (heightVector (exclusion p') d T t w (τ i) (x i))) =
        fun w => ∏ i, f i (value p' d T w (time i) (x i)) := by
    intro p' d T
    funext w
    exact prod_congr rfl fun i _ => by rw [heightVector_apply]
  -- TASEP
  have tas : Tendsto (fun T => ∫ w, ∏ i, f i (value tasep 1 T w (time i) (x i))
      ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 y) := by
    have cont : Continuous fun r : Fin (n + 1) → C(ℝ, ℝ) => ∏ i, f i (r (τ i) (x i)) :=
      continuous_finsetProd _ fun i _ => (hf i).continuous.comp
        ((continuous_eval_const (x i)).comp (continuous_apply _))
    set F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      _ cont (2 ^ M) (fun r => by
        rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hf i).nonneg _)]
        refine (prod_le_prod₀ (fun i _ => (hf i).nonneg _) fun i _ => (hf i).le _).trans
          (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin]) with hF
    have h := (H κ hκ β hβ n t ht htm).1 F
    refine h.congr fun T => ?_
    exact congrArg (fun g => ∫ w, g w ∂(fairLaw.prod (clockLaw ℤ))) (vals tasep 1 T)
  have supT : tasep.support.Nonempty := by rw [tasep_support]; exact singleton_nonempty _
  have sup : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [drift, h, Finset.sum_empty] at hd
    exact lt_irrefl 0 hd
  have cube : Tendsto (fun R : ℝ => R ^ 3) atTop atTop := tendsto_pow_atTop three_ne_zero
  have tasLine : Tendsto (fun R => lineProduct (Finsupp.single 1 1) R P) atTop (𝓝 y) := by
    have q : ∀ v : ℤ, (Finsupp.single 1 1 : ℤ →₀ ℝ) v = tasep v / (1 : ℝ) := by
      intro v
      rw [div_one]
      unfold tasep
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split <;> simp
    have diff := tendsto_value_sub_line supT one_pos q time x t0 f hf l sorted all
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
        (fun j _ => (Classical.choose_spec (hf j).lipschitz).1) (mem_univ i)
  have sites : ∀ r ∈ P, ∀ R : ℝ, 1 ≤ R →
      |((r.site R : ℤ) : ℝ)| ≤ (∑ i, (2 * |x i| + 1)) * R ^ 2 := by
    intro r hr R hR
    obtain ⟨_, i, e, _⟩ := mem_looksAt time site test l 0 sorted (fun i _ => t0 i) r hr
    rw [e]
    refine (abs_site_le (x i) hR).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact single_le_sum (f := fun j => 2 * |x j| + 1) (fun j _ => by positivity) (mem_univ i)
  have dr := drift_realLaw p
  have line := late_limit_given_growth_limit (p := realLaw p)
    (fun v => by rw [realLaw_apply]; exact NNReal.coe_nonneg _) (dr ▸ hd)
    (symmIrreducible_realLaw hgen) tame sites tasLine
  rw [dr] at line
  have q : ∀ v : ℤ, ((drift p)⁻¹ • realLaw p) v = p v / drift p := by
    intro v
    rw [Finsupp.smul_apply, realLaw_apply, smul_eq_mul, inv_mul_eq_div]
  have diff := tendsto_value_sub_line sup hd q time x t0 f hf l sorted all
  have h := diff.add line
  rw [zero_add] at h
  have h3 : Tendsto (fun R : ℝ => ∫ w, ∏ i, f i (value p (drift p) (R ^ 3) w (time i) (x i))
      ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 y) := h.congr fun R => sub_add_cancel _ _
  have root : Tendsto (fun T : ℝ => T ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine (h3.comp root).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have e : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
    have := Real.rpow_inv_natCast_pow hT (n := 3) (by norm_num)
    rwa [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  change ∫ w, ∏ i, f i (value p (drift p) ((T ^ (1 / 3 : ℝ)) ^ 3) w (time i) (x i))
    ∂(fairLaw.prod (clockLaw ℤ)) = _
  rw [e]
  exact congrArg (fun g => ∫ w, g w ∂(fairLaw.prod (clockLaw ℤ))) (vals p (drift p) T).symm

/-- **Every exclusion process of finite range** with positive drift, whose jumps generate `ℤ`,
has the limit of TASEP. -/
theorem equilibriumLimit_of_tasep (H : EquilibriumLimit (exclusion tasep) 1) (p : ℤ →₀ ℝ≥0)
    (hp : 0 < drift p) (hgen : Generates p) : EquilibriumLimit (exclusion p) (drift p) := by
  intro κ hκ β hβ n t ht0 htm
  have := hβ.1
  have supp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [drift, h, Finset.sum_empty] at hp
    exact lt_irrefl 0 hp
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
      Tendsto (fun T => ∫ ω, G (fun q => heightVector (exclusion p) (drift p) T t ω q.1 q.2)
        ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 (∫ ω, G (fun q => Z₀ ω q.1 q.2) ∂Q)) := by
    intro s G
    set N := Fintype.card (Fin (n + 1) × s) with hN
    set ix : Fin N ≃ Fin (n + 1) × s := (Fintype.equivFin (Fin (n + 1) × s)).symm with hix
    set V : ℝ → Config × Marks ℤ → Fin N → ℝ := fun T w i =>
      heightVector (exclusion p) (drift p) T t w (ix i).1 ((ix i).2 : ℝ) with hV
    set Z : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) → Fin N → ℝ := fun q i =>
      Z₀ q (ix i).1 ((ix i).2 : ℝ) with hZ
    have mV : ∀ T, Measurable (V T) := by
      intro T
      refine measurable_pi_iff.2 fun i => ?_
      simp only [hV, heightVector_apply]
      exact measurable_value _ _ _ _ _
    have mZ' : Measurable Z := measurable_pi_iff.2 fun i =>
      (continuous_eval_const ((ix i).2 : ℝ)).measurable.comp
        ((measurable_pi_apply (ix i).1).comp mZ)
    set Φ : (Fin N → ℝ) → (Fin (n + 1) × s → ℝ) := fun a q => a (ix.symm q) with hΦ
    have cΦ : Continuous Φ := continuous_pi fun q => continuous_apply _
    have back : ∀ g : Fin (n + 1) × s → ℝ, Φ (fun i => g (ix i)) = g := by
      intro g
      funext q
      simp only [hΦ, Equiv.apply_symm_apply]
    have h := tendsto_of_products (μ := fairLaw.prod (clockLaw ℤ)) (μ' := Q) (V := V) (Z := Z)
      mV mZ' (fun f hf => ?_) (G.compContinuous ⟨Φ, cΦ⟩)
    · change Tendsto (fun T => ∫ ω, G (Φ (V T ω)) ∂(fairLaw.prod (clockLaw ℤ))) atTop
        (𝓝 (∫ ω, G (Φ (Z ω)) ∂Q)) at h
      have e1 : ∀ T ω, Φ (V T ω) =
          fun q => heightVector (exclusion p) (drift p) T t ω q.1 q.2 := fun T ω =>
        back fun q => heightVector (exclusion p) (drift p) T t ω q.1 q.2
      have e2 : ∀ ω, Φ (Z ω) = fun q => Z₀ ω q.1 q.2 := fun ω => back fun q => Z₀ ω q.1 q.2
      simpa only [e1, e2] using h
    · have conv := tendsto_products hp hgen H κ hκ β hβ n t ht0 htm (fun i => (ix i).1)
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
      change Tendsto (fun T => ∫ ω, ∏ i, f i (V T ω i) ∂(fairLaw.prod (clockLaw ℤ))) atTop
        (𝓝 (∫ q, F (Z₀ q) ∂Q))
      rw [e]
      exact conv
  have main : ∀ F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, F (heightVector (exclusion p) (drift p) T t ω)
        ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 (∫ h, pathMeanFrom κ t h F ∂β)) := by
    intro F
    have conv := Donsker.equilibrium_of_fdd (P' := Q) (exclusion p)
      (Donsker.measurable_rate_exclusion p) hp t
      (fun i => (ht0 i).le) (fun s hs => map_state_fairLaw supp hs) Z₀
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

/-- **The equilibrium statement** follows from TASEP and the existence of the limit objects. -/
theorem equilibriumStatement_of_tasep (hK : KPZExists)
    (H : EquilibriumLimit (exclusion tasep) 1) : ExclusionEquilibriumStatement := by
  refine ⟨hK, fun p hp hgen => ?_⟩
  have d := Donsker.drift_oriented hp
  have g : Generates (oriented p) := by
    refine top_le_iff.1 ((Donsker.closure_oriented hgen) ▸ (AddSubgroup.closure_le _).2
      fun v hv => AddSubgroup.subset_closure ?_)
    exact show 0 < oriented p v + oriented p (-v) from add_pos_of_pos_of_nonneg hv bot_le
  rw [← d]
  exact equilibriumLimit_of_tasep H (oriented p) (d ▸ abs_pos.2 hp) g

end FiniteRangeExclusion.Bridge
