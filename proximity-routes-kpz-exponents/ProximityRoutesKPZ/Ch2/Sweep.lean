/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Void
public import ProximityRoutesKPZ.Ch2.LocalErrors
public import ProximityRoutesKPZ.Ch2.Deviation

/-!
# Chapter 2: all places near one place, and the norm at any distance

`cst` is the cost between two places. `exists_sweep`: the cost from `y` to all places within `ρ` of
`y` at once is at most `C (ρ + 1) + N`, where `N` has a norm which does not depend on `ρ`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

/-- The cost between the points nearest to two places. -/
noncomputable def cst (E : Set ℂ → ℂ → ℂ → Prop) (μ : ℝ) (V : Set ℂ) (x y : ℂ) : ℝ :=
  Rate.T E V x y / μ

lemma cst_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℂ) : 0 ≤ cst E μ V x y :=
  div_nonneg (Rate.T_nonneg _ _) hμ

lemma cst_comm (hE : IsNetworkRule E) (μ : ℝ) (x y : ℂ) : cst E μ V x y = cst E μ V y x := by
  unfold cst
  rw [Rate.T_comm hE]

lemma measurable_cst [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (hE : IsNetworkRule E)
    (μ : ℝ) (x y : ℂ) : Measurable fun a => cst E μ (ω a) x y :=
  (Rate.measurable_T h hE x y).div_const μ

lemma T_self {x : ℂ} (hx : (nearest V x).Nonempty) : Rate.T E V x x = 0 := by
  obtain ⟨v, hv⟩ := hx
  have hc : Connects E V (nearest V x) (nearest V x) [v] :=
    ⟨fun w hw => by rw [List.mem_singleton.1 hw]; exact hv.1, List.isChain_singleton v,
      ⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩⟩
  refine le_antisymm ?_ (Rate.T_nonneg _ _)
  exact (routeDist_le hc).trans (by simp [pathLength])

/-- A constant has a norm at most twice its size. -/
lemma expBound_const [IsProbabilityMeasure P] {k b : ℝ} (hk : |k| ≤ b) (hb : 0 < b) :
    ExpBound P (fun _ => k) (2 * b) := by
  have h2b : (0 : ℝ) < 2 * b := by positivity
  have key : exp (|k| / (2 * b)) ≤ 2 := by
    have h1 : |k| / (2 * b) ≤ log 2 := by
      rw [div_le_iff₀ h2b]
      have := log_two_gt_d9
      nlinarith [abs_nonneg k]
    exact (exp_le_exp.2 h1).trans_eq (exp_log two_pos)
  refine ⟨h2b, aestronglyMeasurable_const, integrable_const _, ?_⟩
  simpa using key

/-- The norm of a constant plus a finite sum. -/
lemma ExpBound.add_sum [IsProbabilityMeasure P] {ι : Type*} {X : Ω → ℝ} {a : ℝ}
    (hX : ExpBound P X a) (s : Finset ι) {Y : ι → Ω → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, ExpBound P (Y i) (b i)) :
    ExpBound P (fun w => X w + ∑ i ∈ s, Y i w) (a + ∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert i s hi ih =>
    have h1 := (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).add
      (h i (Finset.mem_insert_self _ _))
    simp only [Finset.sum_insert hi]
    have e1 : a + (b i + ∑ j ∈ s, b j) = (a + ∑ j ∈ s, b j) + b i := by ring
    have e2 : (fun w => X w + (Y i w + ∑ j ∈ s, Y j w))
        = fun w => (X w + ∑ j ∈ s, Y j w) + Y i w := funext fun w => by ring
    rw [e1, e2]
    exact h1

/-- Equal laws have equal norms. -/
lemma ExpBound.of_map_eq [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a : ℝ} (hX : Measurable X)
    (hY : Measurable Y) (he : P.map X = P.map Y) (h : ExpBound P X a) : ExpBound P Y a := by
  have hg : Measurable fun x : ℝ => exp (|x| / a) :=
    measurable_exp.comp (measurable_norm.div_const a)
  have i1 : Integrable (fun x : ℝ => exp (|x| / a)) (P.map X) :=
    (integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable).2 h.integrable
  have i2 : Integrable (fun w => exp (|Y w| / a)) P :=
    (integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).1 (he ▸ i1)
  refine ⟨h.pos, hY.aestronglyMeasurable, i2, ?_⟩
  have e1 := integral_map (μ := P) hX.aemeasurable hg.aestronglyMeasurable
  have e2 := integral_map (μ := P) hY.aemeasurable hg.aestronglyMeasurable
  rw [← e2, ← he, e1]
  exact h.le_two

/-- A norm which is at most `a` in the sense of `expNorm` is a bound. -/
lemma ExpBound.of_expNorm_le [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (h : ExpBound P X b)
    (ha : 0 < a) (hle : expNorm P X ≤ a) : ExpBound P X a := by
  refine ExpBound.of_forall_gt ha h.meas fun c hc => ?_
  obtain ⟨d, hd, hdc⟩ := (csInf_lt_iff (s := {t | ExpBound P X t}) ⟨0, fun _ h => h.pos.le⟩
    ⟨b, h⟩).1 (hle.trans_lt hc)
  exact ExpBound.mono hd hdc.le

/-- **All places near one place.** -/
theorem exists_sweep : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ E, IsNetworkRule E →
      ∀ (y : ℂ) (ρ : ℝ), 0 ≤ ρ →
        ∃ N : Ω → ℝ, ExpBound P N C ∧ (∀ a, 0 ≤ N a) ∧
          ∀ᵐ a ∂P, ∀ z : ℂ, dist z y ≤ ρ → Rate.T E (ω a) y z ≤ C * (ρ + 1) + N a := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := exists_locErr_bound.{u}
  set D : ℝ := 100 * B * exp (c / 2 * 1) * (1 + 8 / c) ^ 2 + 1 with hD
  have hD0 : 0 < D := by positivity
  set c' : ℝ := min (c / 4) 1 with hc'
  have hc'0 : 0 < c' := lt_min (by positivity) one_pos
  obtain ⟨C1, hC1, hnorm⟩ := exists_expBound_of_tail.{u} (K := 2 * K) (B := D * exp c') (c := c')
    (by positivity) (by positivity) hc'0
  set C2 : ℝ := K * (20 + 16 / c) with hC2
  refine ⟨max 1 (max C1 C2), le_max_left _ _, fun Ω _ P _ ω hω E hE y ρ hρ => ?_⟩
  set m : ℕ := ⌈4 / c * log (ρ + 2)⌉₊ with hm
  have hlog : 0 ≤ log (ρ + 2) := log_nonneg (by linarith)
  have hmge : 4 / c * log (ρ + 2) ≤ m := Nat.le_ceil _
  have hmle : (m : ℝ) ≤ 4 / c * (ρ + 1) + 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 / c * log (ρ + 2) by positivity)
    have h2 : log (ρ + 2) ≤ ρ + 1 := by
      have := log_le_sub_one_of_pos (show 0 < ρ + 2 by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 / c by positivity)
    linarith
  have hpoly : (ρ + 2) ^ 2 * exp (-c / 2 * m) ≤ 1 := by
    have h2 : 2 * log (ρ + 2) ≤ c / 2 * m := by
      have := mul_le_mul_of_nonneg_left hmge (show 0 ≤ c / 2 by positivity)
      have e : c / 2 * (4 / c * log (ρ + 2)) = 2 * log (ρ + 2) := by field_simp; ring
      linarith
    have e : (ρ + 2) ^ 2 = exp (2 * log (ρ + 2)) := by
      rw [two_mul, exp_add, exp_log (by linarith), pow_two]
    rw [e, ← exp_add, exp_le_one_iff]
    linarith
  set Q : ℕ → Ω → Prop := fun n a =>
    LocErr E (ω a) y (2 * ρ + (n + m : ℕ) + 1) (K * (2 * ρ + (n + m : ℕ) + 1 + 1 + ((n + m : ℕ) + 1)))
      ∧ (ω a ∩ ball y ((n + m : ℕ) + 1)).Nonempty with hQ
  have hfail : ∀ n : ℕ, P {a | ¬ Q n a} ≤ ENNReal.ofReal (D * exp (-c' * n)) := by
    intro n
    set k : ℕ := n + m with hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : P {a | ¬ LocErr E (ω a) y (2 * ρ + k + 1) (K * (2 * ρ + k + 1 + 1 + (k + 1)))}
        ≤ ENNReal.ofReal ((D - 1) * exp (-c' * n)) := by
      refine (hb Ω P ω hω E hE y (2 * ρ + k + 1) (k + 1) (by linarith) (by linarith)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have p1 : (k : ℝ) + 1 ≤ (1 + 8 / c) * exp (c / 8 * k) := by
        have h3 := add_one_le_exp (c / 8 * k)
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 8 / c by positivity)
        have e : (1 + 8 / c) * (c / 8 * k + 1) = k + 1 + (c / 8 * k + 8 / c) := by
          field_simp
          ring
        have : 0 ≤ c / 8 * k + 8 / c := by positivity
        linarith
      have p2 : 2 * (2 * ρ + k + 1) + 4 ≤ 5 * (ρ + 2) * (k + 1) := by
        nlinarith [mul_nonneg hρ hk0]
      have p3 : 2 * (2 * ρ + k + 1) + 4 ≤ 5 * (ρ + 2) * ((1 + 8 / c) * exp (c / 8 * k)) :=
        p2.trans (mul_le_mul_of_nonneg_left p1 (by positivity))
      have p4 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * (2 * ρ + k + 1) + 4 by positivity) p3 2
      have p5 : exp (c / 8 * k) ^ 2 * exp (-c * ((k : ℝ) + 1))
          ≤ exp (-c / 2 * m) * exp (-c' * n) := by
        rw [pow_two, ← exp_add, ← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have h8 : c' * n ≤ c / 4 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
        have e : (k : ℝ) = n + m := by rw [hk]; push_cast; ring
        have : 0 ≤ c * m := by positivity
        have : 0 ≤ c * n := by positivity
        rw [e]
        linarith
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p4 hB.le)
        (exp_pos _).le).trans ?_
      have e : (5 * (ρ + 2) * ((1 + 8 / c) * exp (c / 8 * k))) ^ 2 * B * exp (-c * ((k : ℝ) + 1))
          = 25 * B * (1 + 8 / c) ^ 2 * (ρ + 2) ^ 2
            * (exp (c / 8 * k) ^ 2 * exp (-c * ((k : ℝ) + 1))) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left p5 (by positivity)).trans ?_
      have e' : 25 * B * (1 + 8 / c) ^ 2 * (ρ + 2) ^ 2 * (exp (-c / 2 * m) * exp (-c' * n))
          = 25 * B * (1 + 8 / c) ^ 2 * ((ρ + 2) ^ 2 * exp (-c / 2 * m)) * exp (-c' * n) := by ring
      rw [e']
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      refine (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans ?_
      have h9 : (1 : ℝ) ≤ exp (c / 2 * 1) := one_le_exp (by positivity)
      have h10 : 0 ≤ B * (1 + 8 / c) ^ 2 := by positivity
      rw [hD]
      nlinarith [mul_le_mul_of_nonneg_left h9 h10]
    have h2 : P {a | ¬ (ω a ∩ ball y (k + 1)).Nonempty} ≤ ENNReal.ofReal (1 * exp (-c' * n)) := by
      have hvol : (k : ℝ) + 1 ≤ (volume (ball y ((k : ℝ) + 1))).toReal := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
        have h1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
        exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith [pi_gt_three]))
      refine (measure_mono fun a ha => ?_).trans
        ((hω.void (A := ball y ((k : ℝ) + 1)) measurableSet_ball isBounded_ball).trans_le (ENNReal.ofReal_le_ofReal ?_))
      · have e : ω a ∩ ball y ((k : ℝ) + 1) = ∅ := not_nonempty_iff_eq_empty.1 ha
        simp [e]
      · rw [one_mul]
        refine exp_le_exp.2 ?_
        have h8 : c' * n ≤ 1 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn0
        have e : (k : ℝ) = n + m := by rw [hk]; push_cast; ring
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
    have sub : {a | ¬ Q n a} ⊆
        {a | ¬ LocErr E (ω a) y (2 * ρ + k + 1) (K * (2 * ρ + k + 1 + 1 + (k + 1)))} ∪
          {a | ¬ (ω a ∩ ball y (k + 1)).Nonempty} := fun a ha => not_and_or.1 ha
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
    have h0 : 0 ≤ (D - 1) * exp (-c' * n) := by
      refine mul_nonneg ?_ (exp_pos _).le
      rw [hD, add_sub_cancel_right]
      positivity
    rw [← ENNReal.ofReal_add h0 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  obtain ⟨N, hNm, hNQ, hNt⟩ := exists_first (P := P) (Q := Q) hD0.le hc'0 hfail
  set Z : Ω → ℝ := fun a => 2 * K * (N a) with hZ
  have hZm : Measurable Z :=
    ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp hNm).const_mul _
  have hZ0 : ∀ a, 0 ≤ Z a := fun a => mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hZn : ExpBound P Z (C1 * (0 + 1)) := by
    refine hnorm Ω P Z 0 hZm hZ0 le_rfl fun t ht => ?_
    refine (measure_mono (show {a | 2 * K * (0 + t) < Z a} ⊆ {a | ⌊t⌋₊ < N a} from
      fun a ha => ?_)).trans ((hNt _).trans (ENNReal.ofReal_le_ofReal ?_))
    · change 2 * K * (0 + t) < 2 * K * (N a) at ha
      rw [zero_add] at ha
      have h1 := lt_of_mul_lt_mul_left ha (by positivity)
      change ⌊t⌋₊ < N a
      rw [Nat.floor_lt (by linarith)]
      exact h1
    · have h1 := (Nat.lt_floor_add_one t).le
      have h2 := mul_le_mul_of_nonneg_left h1 hc'0.le
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hD0.le
      linarith
  rw [zero_add, mul_one] at hZn
  refine ⟨Z, hZn.mono (le_trans (le_max_left _ _) (le_max_right _ _)), hZ0, ?_⟩
  filter_upwards [hNQ, hω.ae_nearest] with a ha hn z hz
  obtain ⟨hloc, w, hwV, hwb⟩ := ha
  set k : ℕ := N a + m with hk
  obtain ⟨v, hv⟩ := (hn z).1
  have hvy : dist v y ≤ 2 * ρ + k + 1 := by
    have h1 : dist z v ≤ dist z w := hv.2 w hwV
    have h2 := dist_triangle z y w
    have h3 : dist y w ≤ k + 1 := by
      rw [dist_comm]
      exact (mem_ball.1 hwb).le
    have h4 := dist_triangle v z y
    rw [dist_comm v z] at h4
    linarith
  obtain ⟨l, hl, hlen⟩ := hloc v hv.1 hvy
  have hc2 : Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l.reverse := by
    have h := connects_symm hE hl
    refine ⟨h.mem, h.chain, h.head, ?_⟩
    obtain ⟨p, hp, hpl⟩ := h.last
    rw [mem_singleton_iff] at hp
    exact ⟨p, hp ▸ hv, hpl⟩
  have h1 : Rate.T E (ω a) y z ≤ pathLength l.reverse := routeDist_le hc2
  rw [Rate.pathLength_reverse] at h1
  refine h1.trans (hlen.trans ?_)
  have e : (k : ℝ) = N a + m := by rw [hk]; push_cast; ring
  have h2 : K * (2 * ρ + k + 1 + 1 + (k + 1)) ≤ C2 * (ρ + 1) + Z a := by
    have h3 : 2 * ρ + 2 * m + 3 ≤ (20 + 16 / c) * (ρ + 1) := by
      have e2 : (20 + 16 / c) * (ρ + 1) = 20 * (ρ + 1) + 4 * (4 / c * (ρ + 1)) := by ring
      have : (0 : ℝ) ≤ 4 / c * (ρ + 1) := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hK.le
    have e3 : K * (2 * ρ + k + 1 + 1 + (k + 1))
        = K * (2 * ρ + 2 * m + 3) + 2 * K * (N a) := by rw [e]; ring
    rw [e3, hC2]
    exact add_le_add (h4.trans_eq (mul_assoc _ _ _).symm) le_rfl
  refine h2.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)

end Ch2
end ProximityRoutesKPZ
