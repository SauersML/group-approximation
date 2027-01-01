/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Semi

/-!
# How far a difference can travel

Each clock acts on finitely many sites. Starting from no damaged site, a ring damages all its sites
if it touches a damaged one, or if it is a *source*. The weight `∑ e^{-|y|}` of the damaged sites
grows at most exponentially in time, with a rate that does not depend on the number of clocks
(`lintegral_damage_le`). So a difference between two processes made of the same rings does not reach
the middle (`measure_damage_le`).
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal Nat

namespace FiniteRangeExclusion.Bridge

variable {n : ℕ} (s : Fin (n + 1) → Finset ℤ) (src : Fin (n + 1) → Prop) [DecidablePred src]

/-- The damaged sites after one more ring. -/
def spoil (D : Finset ℤ) (k : Fin (n + 1)) : Finset ℤ :=
  if src k ∨ ¬ Disjoint (s k) D then D ∪ s k else D

/-- The damaged sites after the rings `l`. -/
def damage (l : List (Fin (n + 1))) : Finset ℤ :=
  l.foldl (spoil s src) ∅

/-- The weight of a set of sites. -/
noncomputable def siteWeight (D : Finset ℤ) : ℝ :=
  ∑ y ∈ D, Real.exp (-|(y : ℝ)|)

theorem siteWeight_nonneg (D : Finset ℤ) : 0 ≤ siteWeight D :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem siteWeight_mono {D E : Finset ℤ} (h : D ⊆ E) : siteWeight D ≤ siteWeight E :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (Real.exp_pos _).le

theorem siteWeight_union_le (D E : Finset ℤ) :
    siteWeight (D ∪ E) ≤ siteWeight D + siteWeight E := by
  have h := sum_union_inter (s₁ := D) (s₂ := E) (f := fun y : ℤ => Real.exp (-|(y : ℝ)|))
  have h0 := siteWeight_nonneg (D ∩ E)
  unfold siteWeight at *
  linarith

theorem damage_concat (l : List (Fin (n + 1))) (k : Fin (n + 1)) :
    damage s src (l ++ [k]) = spoil s src (damage s src l) k := by
  simp [damage, List.foldl_append]

/-- The total weight over all lists of `m` rings. -/
noncomputable def spread (m : ℕ) : ℝ :=
  ∑ c : Fin m → Fin (n + 1), siteWeight (damage s src (List.ofFn c))

theorem spread_zero : spread s src 0 = 0 := by
  simp [spread, damage, siteWeight]

theorem spread_succ_le {K σ : ℝ}
    (hstep : ∀ D, ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤ K * siteWeight D + σ)
    (m : ℕ) : spread s src (m + 1) ≤ (n + 1 + K) * spread s src m + σ * (n + 1) ^ m := by
  have e : spread s src (m + 1) = ∑ c : Fin m → Fin (n + 1), ∑ k,
      siteWeight (spoil s src (damage s src (List.ofFn c)) k) := by
    unfold spread
    rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin (n + 1)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun k _ => ?_
    have : List.ofFn (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin (n + 1)) (k, c)) =
        List.ofFn c ++ [k] := by
      rw [List.ofFn_succ_last]
      simp [Fin.snocEquiv]
    rw [this, damage_concat]
  have h : ∀ D, ∑ k, siteWeight (spoil s src D k) ≤ (n + 1 + K) * siteWeight D + σ := by
    intro D
    have := hstep D
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  rw [e]
  refine (sum_le_sum fun c _ => h (damage s src (List.ofFn c))).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  unfold spread
  push_cast
  ring

theorem spread_le {K σ : ℝ} (hK : 0 < K)
    (hstep : ∀ D, ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤ K * siteWeight D + σ)
    (m : ℕ) : spread s src m ≤ σ / K * ((n + 1 + K) ^ m - (n + 1) ^ m) := by
  induction m with
  | zero => simp [spread_zero]
  | succ m ih =>
    have h0 : (0 : ℝ) ≤ n + 1 + K := by positivity
    refine (spread_succ_le s src hstep m).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih h0) le_rfl).trans (le_of_eq ?_)
    field_simp
    ring

/-- **The mean weight of the damage.** -/
theorem tsum_damage_le {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hstep : ∀ D, ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤ K * siteWeight D + σ)
    {d : ℝ} (hd : 0 ≤ d) :
    ∑' l : List (Fin (n + 1)), ENNReal.ofReal (weightOf n d l.length * siteWeight (damage s src l))
      ≤ ENNReal.ofReal (σ / K * (Real.exp (K * d) - 1)) := by
  rw [tsum_list]
  have hw : ∀ m, 0 ≤ weightOf n d m := by intro m; unfold weightOf; positivity
  have e : ∀ m : ℕ, ∑ c : Fin m → Fin (n + 1), ENNReal.ofReal
        (weightOf n d (List.ofFn c).length * siteWeight (damage s src (List.ofFn c))) =
      ENNReal.ofReal (weightOf n d m * spread s src m) := by
    intro m
    simp only [List.length_ofFn]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hw m) (siteWeight_nonneg _)),
      ← mul_sum]
    rfl
  rw [tsum_congr e]
  set E : ℝ := Real.exp (-((n + 1) * d)) with hE
  have hs : ∀ x : ℝ, HasSum (fun m : ℕ => (x * d) ^ m / m !) (Real.exp (x * d)) := by
    intro x
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x * d)
  have hS : HasSum (fun m : ℕ => σ / K * E * (((n + 1 + K) * d) ^ m / m !) -
      σ / K * E * (((n + 1) * d) ^ m / m !))
      (σ / K * E * Real.exp ((n + 1 + K) * d) - σ / K * E * Real.exp ((n + 1) * d)) :=
    ((hs (n + 1 + K)).mul_left _).sub ((hs (n + 1)).mul_left _)
  have hb : ∀ m, weightOf n d m * spread s src m ≤
      σ / K * E * (((n + 1 + K) * d) ^ m / m !) - σ / K * E * (((n + 1) * d) ^ m / m !) := by
    intro m
    refine (mul_le_mul_of_nonneg_left (spread_le s src hK hstep m) (hw m)).trans (le_of_eq ?_)
    unfold weightOf
    rw [← hE, mul_pow, mul_pow]
    ring
  have h0 : ∀ m, 0 ≤ weightOf n d m * spread s src m := fun m =>
    mul_nonneg (hw m) (sum_nonneg fun _ _ => siteWeight_nonneg _)
  have hsum : Summable fun m => weightOf n d m * spread s src m :=
    Summable.of_nonneg_of_le h0 hb hS.summable
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hsum]
  refine ENNReal.ofReal_le_ofReal ((hsum.tsum_le_tsum hb hS.summable).trans (le_of_eq ?_))
  have e1 : -((n + 1 : ℝ) * d) + (n + 1 + K) * d = K * d := by ring
  have e2 : -((n + 1 : ℝ) * d) + (n + 1) * d = 0 := by ring
  rw [hS.tsum_eq, hE, mul_assoc, mul_assoc, ← mul_sub, ← Real.exp_add, ← Real.exp_add, e1, e2,
    Real.exp_zero]

/-- **The damage rarely reaches the middle.** -/
theorem measure_damage_le {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hstep : ∀ D, ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤ K * siteWeight D + σ)
    {d : ℝ} (hd : 0 ≤ d) (L : ℝ) :
    waitLaw n {ω | ∃ l, Hist d l ω ∧ ∃ y ∈ damage s src l, |(y : ℝ)| ≤ L} ≤
      ENNReal.ofReal (Real.exp L * (σ / K * (Real.exp (K * d) - 1))) := by
  classical
  set T : Set (List (Fin (n + 1))) := {l | ∃ y ∈ damage s src l, |(y : ℝ)| ≤ L} with hT
  have e : {ω : Waits n | ∃ l, Hist d l ω ∧ ∃ y ∈ damage s src l, |(y : ℝ)| ≤ L} =
      ⋃ l, {ω | Hist d l ω ∧ l ∈ T} := by
    ext ω; simp [hT]
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  have hp : ∀ l : List (Fin (n + 1)), waitLaw n {ω | Hist d l ω} =
      ENNReal.ofReal (weightOf n d l.length) := by
    intro l
    have h := lintegral_hist l hd (g := fun _ => 1) (G := fun _ => 1)
      (measurable_const : MarkMeasurable l.length fun _ => 1) measurable_const
    simp only [markInt_one, lintegral_one, measure_univ, mul_one] at h
    rw [← h, ← lintegral_indicator_one (measurableSet_histAt d l)]
    rfl
  have hw : ∀ m, 0 ≤ weightOf n d m := by intro m; unfold weightOf; positivity
  have hb : ∀ l : List (Fin (n + 1)), waitLaw n {ω | Hist d l ω ∧ l ∈ T} ≤
      ENNReal.ofReal (Real.exp L) *
        ENNReal.ofReal (weightOf n d l.length * siteWeight (damage s src l)) := by
    intro l
    by_cases h : l ∈ T
    · obtain ⟨y, hy, hyL⟩ := h
      refine (measure_mono (show {ω : Waits n | Hist d l ω ∧ l ∈ T} ⊆ {ω | Hist d l ω} from
        fun _ h => h.1)).trans ?_
      rw [hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-L) ≤ siteWeight (damage s src l) :=
        (Real.exp_le_exp.2 (neg_le_neg hyL)).trans (single_le_sum
          (f := fun y : ℤ => Real.exp (-|(y : ℝ)|)) (fun _ _ => (Real.exp_pos _).le) hy)
      have h2 : 1 ≤ Real.exp L * siteWeight (damage s src l) := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos L).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc weightOf n d l.length = weightOf n d l.length * 1 := (mul_one _).symm
        _ ≤ weightOf n d l.length * (Real.exp L * siteWeight (damage s src l)) :=
          mul_le_mul_of_nonneg_left h2 (hw _)
        _ = _ := by ring
    · have : {ω : Waits n | Hist d l ω ∧ l ∈ T} = ∅ := by
        ext ω; simp [h]
      rw [this, measure_empty]
      exact bot_le
  refine (ENNReal.tsum_le_tsum hb).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  exact tsum_damage_le s src hK hσ hstep hd

/-! ## The bound for one ring -/

/-- If the sites of the clocks that are no sources lie within `r` of each other, each site belongs
to at most `Q` clocks and each clock has at most `q` sites, then the condition of the bounds above
holds with `K = q * e^r * Q`, and `σ` the total weight of the sources. -/
theorem step_bound (r : ℝ) (q Q : ℕ) (hq : ∀ k, (s k).card ≤ q)
    (hdiam : ∀ k, ¬ src k → ∀ y ∈ s k, ∀ z ∈ s k, |(y : ℝ) - z| ≤ r)
    (hQ : ∀ y : ℤ, (univ.filter fun k => y ∈ s k).card ≤ Q) (D : Finset ℤ) :
    ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤
      (q * Real.exp r * Q) * siteWeight D +
        ∑ k ∈ univ.filter (fun k => src k), siteWeight (s k) := by
  have h : ∀ k, siteWeight (spoil s src D k) - siteWeight D ≤
      (q * Real.exp r) * siteWeight (s k ∩ D) + (if src k then siteWeight (s k) else 0) := by
    intro k
    have h0 : 0 ≤ (q * Real.exp r) * siteWeight (s k ∩ D) :=
      mul_nonneg (by positivity) (siteWeight_nonneg _)
    have hu : siteWeight (D ∪ s k) - siteWeight D ≤ siteWeight (s k) := by
      have := siteWeight_union_le D (s k)
      linarith
    unfold spoil
    by_cases hs : src k
    · rw [if_pos (Or.inl hs), if_pos hs]
      linarith
    · rw [if_neg hs, add_zero]
      by_cases hd : Disjoint (s k) D
      · rw [if_neg (by tauto), sub_self]
        exact h0
      · rw [if_pos (Or.inr hd)]
        refine hu.trans ?_
        obtain ⟨z, hz, hzD⟩ := not_disjoint_iff.1 hd
        have hz' : z ∈ s k ∩ D := mem_inter.2 ⟨hz, hzD⟩
        have h1 : ∀ y ∈ s k, Real.exp (-|(y : ℝ)|) ≤ Real.exp r * siteWeight (s k ∩ D) := by
          intro y hy
          have h2 : |(z : ℝ)| - |(y : ℝ)| ≤ r :=
            (abs_sub_abs_le_abs_sub _ _).trans (hdiam k hs z hz y hy)
          have h3 : Real.exp (-|(y : ℝ)|) ≤ Real.exp r * Real.exp (-|(z : ℝ)|) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
          exact h3.trans (mul_le_mul_of_nonneg_left (single_le_sum
            (f := fun y : ℤ => Real.exp (-|(y : ℝ)|)) (fun _ _ => (Real.exp_pos _).le) hz')
            (Real.exp_pos _).le)
        refine (sum_le_card_nsmul _ _ _ h1).trans ?_
        rw [nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (siteWeight_nonneg _)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hq k)) (Real.exp_pos _).le
  have hc : ∑ k, siteWeight (s k ∩ D) ≤ Q * siteWeight D := by
    have e : ∀ k, siteWeight (s k ∩ D) =
        ∑ y ∈ D, if y ∈ s k then Real.exp (-|(y : ℝ)|) else 0 := by
      intro k
      rw [sum_ite_mem, Finset.inter_comm D]
      rfl
    simp only [e]
    rw [sum_comm]
    unfold siteWeight
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hQ y)) (Real.exp_pos _).le
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  refine add_le_add ?_ le_rfl
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ q * Real.exp r by positivity)
  refine this.trans (le_of_eq ?_)
  ring

end FiniteRangeExclusion.Bridge
