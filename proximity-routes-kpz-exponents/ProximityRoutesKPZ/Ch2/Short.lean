/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Sweep
public import ProximityRoutesKPZ.Ch2.QLittle

/-!
# Chapter 2, §2: the setting of Lemmas 2.1 and 2.2, and short connections (2.1)
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology ComplexConjugate

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α L A : ℝ}

/-- `Q_s = (s / L) ^ α A`. -/
noncomputable def Qs (α L A s : ℝ) : ℝ := (s / L) ^ α * A

/-- The setting of Lemmas 2.1 and 2.2: `q(s) ≤ Q_s` for the integers `s ≤ L`. -/
structure Setting (E : Set ℂ → ℂ → ℂ → Prop) (μ : ℝ) (P : Measure Ω) (ω : Ω → Set ℂ)
    (α L A : ℝ) : Prop where
  one_le : 1 ≤ L
  rpow_le : L ^ α ≤ A
  q_le : ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ L → qdev E μ P ω s ≤ Qs α L A s

lemma Qs_mono (hα : 0 ≤ α) (hL : 0 < L) (hA : 0 ≤ A) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    Qs α L A s ≤ Qs α L A t :=
  mul_le_mul_of_nonneg_right
    (rpow_le_rpow (div_nonneg hs hL.le) (div_le_div_of_nonneg_right h hL.le) hα) hA

lemma Qs_mul (hL : 0 < L) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Qs α L A (r * t) = r ^ α * Qs α L A t := by
  unfold Qs
  rw [mul_div_assoc, mul_rpow hr (div_nonneg ht hL.le), mul_assoc]

lemma rpow_le_Qs (hL : 0 < L) (hA : L ^ α ≤ A) {s : ℝ} (hs : 0 ≤ s) : s ^ α ≤ Qs α L A s := by
  unfold Qs
  rw [div_rpow hs hL.le, div_mul_eq_mul_div, le_div_iff₀ (rpow_pos_of_pos hL _)]
  exact mul_le_mul_of_nonneg_left hA (rpow_nonneg hs _)

/-- **The norm at any distance** up to `L`. -/
theorem exists_dist_bound (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ μ : ℝ, 1 ≤ μ → ∀ L A : ℝ,
        Setting E μ P ω α L A → ∀ x y : ℂ, dist x y ≤ L →
          ExpBound P (fun a => cst E μ (ω a) x y - dist x y) (C * (Qs α L A (dist x y) + 1)) := by
  obtain ⟨C0, hC0, h0⟩ := exists_expBound_dev.{u}
  obtain ⟨C1, hC1, h1⟩ := exists_expBound_of_tail.{u} (K := 1) (B := 1) (c := 1) one_pos zero_le_one
    one_pos
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_bound
  obtain ⟨C2, hC2, h2⟩ := exists_expBound_of_tail.{u} hK hB.le hc
  refine ⟨6 * C2 + 10, by positivity, fun Ω _ P _ ω hω μ hμ L A hS x y hd => ?_⟩
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hL0 : 0 < L := one_pos.trans_le hS.one_le
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  set d := dist x y with hdd
  have hd0 : 0 ≤ d := dist_nonneg
  have hQ0 : 0 ≤ Qs α L A d := mul_nonneg (rpow_nonneg (div_nonneg hd0 hL0.le) _) hA0.le
  -- short distances
  have short : ∀ u v : ℂ, dist u v ≤ 1 → ExpBound P (fun a => cst E μ (ω a) u v) (2 * C2) := by
    intro u v huv
    have h3 : ExpBound P (fun a => Rate.T E (ω a) u v) (C2 * (dist u v + 1)) := by
      refine h2 Ω P _ _ (Rate.measurable_T hω hE u v) (fun a => Rate.T_nonneg _ _) dist_nonneg
        fun t ht => ?_
      exact hb Ω P ω hω E hE u v t ht
    refine (h3.mono' (measurable_cst hω hE μ u v).aestronglyMeasurable le_rfl
      (ae_of_all _ fun a => ?_)).mono (by nlinarith)
    rw [abs_of_nonneg (cst_nonneg hμ0.le _ _), abs_of_nonneg (Rate.T_nonneg _ _)]
    exact div_le_self (Rate.T_nonneg _ _) hμ
  -- distances along the axis
  have hmain : ExpBound P (fun a => cst E μ (ω a) 0 (d : ℂ) - d)
      ((6 * C2 + 10) * (Qs α L A d + 1)) := by
    have hm : Measurable fun a => cst E μ (ω a) 0 (d : ℂ) - d :=
      (measurable_cst hω hE μ 0 (d : ℂ)).sub_const d
    rcases lt_or_ge d 1 with hd1 | hd1
    · have h3 := (short 0 (d : ℂ) (by
        rw [dist_zero_left, Complex.norm_real, norm_of_nonneg hd0]; exact hd1.le)).add
        (expBound_const (P := P) (k := -d) (b := 1) (by rw [abs_neg, abs_of_nonneg hd0]; exact hd1.le)
          one_pos)
      simp only [← sub_eq_add_neg] at h3
      refine h3.mono ?_
      nlinarith [mul_nonneg hC2.le hQ0]
    set n : ℕ := ⌊d⌋₊ with hn
    have hn1 : 1 ≤ n := (Nat.le_floor_iff hd0).2 (by exact_mod_cast hd1)
    have hnd : (n : ℝ) ≤ d := Nat.floor_le hd0
    have hdn : d - n ≤ 1 := by
      have := Nat.lt_floor_add_one d
      rw [← hn] at this
      linarith
    have hnL : (n : ℝ) ≤ L := hnd.trans hd
    have hnd' : dist (n : ℂ) (d : ℂ) ≤ 1 := by
      have e : (n : ℂ) - (d : ℂ) = (((n : ℝ) - d : ℝ) : ℂ) := by push_cast; ring
      rw [dist_eq_norm, e, Complex.norm_real, norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      exact hdn
    have hqn : ExpBound P (fun a => tau E μ ω n a - n) (Qs α L A d) := by
      have hQn : 0 < Qs α L A n :=
        mul_pos (rpow_pos_of_pos (div_pos (by exact_mod_cast hn1) hL0) _) hA0
      have h3 := h0 Ω P ω hω E hE μ hμ n (by exact_mod_cast hn1)
      exact (h3.of_expNorm_le hQn (hS.q_le n hn1 hnL)).mono
        (Qs_mono hα hL0 hA0.le (Nat.cast_nonneg n) hnd)
    have hqn' : ExpBound P (fun a => |tau E μ ω n a - n|) (Qs α L A d) :=
      hqn.mono' (continuous_abs.comp_aestronglyMeasurable hqn.meas) le_rfl
        (ae_of_all _ fun a => by rw [abs_abs])
    have h4 := (hqn'.add (short _ _ hnd')).add
      (expBound_const (P := P) (k := 1) (b := 1) (by simp) one_pos)
    refine (h4.mono' hm.aestronglyMeasurable le_rfl ?_).mono (by nlinarith [mul_nonneg hC2.le hQ0])
    filter_upwards [Rate.ae_triangle hω hE 0 (n : ℂ) (d : ℂ),
      Rate.ae_triangle hω hE 0 (d : ℂ) (n : ℂ)] with a t1 t2
    have c1 : cst E μ (ω a) 0 d ≤ cst E μ (ω a) 0 n + cst E μ (ω a) n d := by
      unfold cst
      rw [← add_div]
      exact div_le_div_of_nonneg_right t1 hμ0.le
    have c2 : cst E μ (ω a) 0 n ≤ cst E μ (ω a) 0 d + cst E μ (ω a) n d := by
      unfold cst
      rw [← add_div, Rate.T_comm hE (n : ℂ)]
      exact div_le_div_of_nonneg_right t2 hμ0.le
    have c3 : 0 ≤ cst E μ (ω a) n d := cst_nonneg hμ0.le _ _
    have e : tau E μ ω n a = cst E μ (ω a) 0 n := by
      unfold tau cst
      norm_num
    rw [e]
    refine le_trans ?_ (le_abs_self _)
    have h5 := le_abs_self (cst E μ (ω a) 0 n - n)
    have h6 := neg_abs_le (cst E μ (ω a) 0 n - n)
    rw [abs_le]
    constructor <;> linarith
  -- the law depends on the distance only
  refine hmain.of_map_eq ((measurable_cst hω hE μ 0 (d : ℂ)).sub_const d)
    ((measurable_cst hω hE μ x y).sub_const d) ?_
  have hm : Measurable fun t : ℝ => t / μ - d := (measurable_id.div_const μ).sub_const d
  have h3 := congrArg (Measure.map fun t : ℝ => t / μ - d) (map_T_eq hω hE x y)
  rw [Measure.map_map hm (Rate.measurable_T hω hE _ _),
    Measure.map_map hm (Rate.measurable_T hω hE _ _), ← hdd] at h3
  exact h3.symm

/-! ### Short connections -/

/-- The sign of a corner. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- A corner of the rectangle. -/
def corner (t c l1 l2 : ℝ) (σ : Bool × Bool) : ℂ := ⟨t + sg σ.1 * l1, c + sg σ.2 * l2⟩

/-- The points of generation `j`. -/
noncomputable def gen (t c l1 l2 : ℝ) : ℕ → Finset ℂ
  | 0 => {0}
  | j + 1 => (gen t c l1 l2 j ×ˢ (Finset.univ : Finset (Bool × Bool))).image
      fun p => p.1 + (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ) * corner t c l1 l2 p.2

lemma card_gen (t c l1 l2 : ℝ) : ∀ j, (gen t c l1 l2 j).card ≤ 4 ^ j
  | 0 => by simp [gen]
  | j + 1 => by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul_right _ (card_gen t c l1 l2 j)

lemma gen_nonempty (t c l1 l2 : ℝ) : ∀ j, (gen t c l1 l2 j).Nonempty
  | 0 => by simp [gen]
  | j + 1 => ((gen_nonempty t c l1 l2 j).product Finset.univ_nonempty).image _

/-- One digit of a binary expansion. -/
lemma digit {a s l h : ℝ} (hh : |a - s| ≤ 2 * h * l) :
    ∃ b : Bool, |a - (s + sg b * l * h)| ≤ h * l := by
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  rcases le_total s a with h3 | h3
  · refine ⟨true, abs_le.2 ?_⟩
    simp only [sg, if_true]
    constructor <;> linarith
  · refine ⟨false, abs_le.2 ?_⟩
    simp only [sg, Bool.false_eq_true, if_false]
    constructor <;> linarith

/-- The excess of the length of a chord over its projection. -/
lemma norm_le_re_add {w : ℂ} {p : ℝ} (hp : 0 < p) (hre : p ≤ w.re) :
    ‖w‖ ≤ w.re + w.im ^ 2 / (2 * p) := by
  have hr : 0 < w.re := hp.trans_le hre
  have h1 : ‖w‖ ≤ w.re + w.im ^ 2 / (2 * w.re) := by
    have h0 : 0 ≤ w.re + w.im ^ 2 / (2 * w.re) := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) h0, Complex.sq_norm, Complex.normSq_apply]
    have e : (w.re + w.im ^ 2 / (2 * w.re)) ^ 2
        = w.re * w.re + w.im * w.im + (w.im ^ 2 / (2 * w.re)) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine h1.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

lemma norm_unit_mul {e w w' : ℂ} (he : ‖e‖ = 1) (x : ℂ) :
    dist (x + e * w) (x + e * w') = ‖w - w'‖ := by
  rw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, he, one_mul]

/-- **Short connections, statement (2.1).** A rectangle with centre `x + e (t + i c)`, half sides
`l1 ≤ t/16` along `e` and `l2` across, within `D W_t` of the axis. -/
theorem exists_short (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ μ : ℝ, 1 ≤ μ → ∀ L A : ℝ,
        Setting E μ P ω α L A → ∀ (x e : ℂ), ‖e‖ = 1 → ∀ t l1 l2 c D : ℝ, 16 ≤ t → t ≤ L →
          0 ≤ l1 → l1 ≤ t / 16 → 0 ≤ l2 → 1 ≤ D → |c| + l2 ≤ D * √(t * Qs α L A t) →
            ∃ U : Ω → ℝ, ExpBound P U (C * Qs α L A t) ∧
              ∀ᵐ a ∂P, ∀ a' b' : ℝ, |a'| ≤ l1 → |b'| ≤ l2 →
                cst E μ (ω a) x (x + e * ⟨t + a', c + b'⟩) - (t + a')
                  ≤ C * D ^ 2 * Qs α L A t + U a := by
  obtain ⟨C0, hC0, hsw⟩ := exists_sweep.{u}
  obtain ⟨C1, hC1, hdb⟩ := exists_dist_bound.{u} E hE α hα.le
  set r : ℝ := (1 / 2 : ℝ) ^ α with hr
  have hr0 : 0 < r := rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := rpow_lt_one (by norm_num) (by norm_num) hα
  have hsum : Summable fun i : ℕ => (2 * (i : ℝ) + 4) * r ^ i := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖r‖ < 1 by rwa [norm_of_nonneg hr0.le])).mul_left 2
    have h2 := (summable_geometric_of_lt_one hr0.le hr1).mul_left 4
    refine (h1.add h2).congr fun i => ?_
    rw [pow_one]
    ring
  set S : ℝ := ∑' i : ℕ, (2 * (i : ℝ) + 4) * r ^ i with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun i => by positivity
  set F : ℝ := 2 / (α / 2 * log 2) with hF
  have hl2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hF0 : 0 < F := by positivity
  set C : ℝ := 80 * C0 + 20 * C0 + 3 * C1 * S + C0 * (2 + 2 * F) + C0 + 1 with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun Ω _ P _ ω hω μ hμ L A hSet x e he t l1 l2 c D ht htL hl10 hl1 hl20 hD
    hcl => ?_⟩
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hL0 : 0 < L := one_pos.trans_le hSet.one_le
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hSet.rpow_le
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  set Q : ℝ := Qs α L A t with hQ
  have htQ : t ^ α ≤ Q := rpow_le_Qs hL0 hSet.rpow_le ht0.le
  have hQ1 : 1 ≤ Q := (one_le_rpow ht1 hα.le).trans htQ
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  set W : ℝ := √(t * Q) with hW
  have hW2 : W ^ 2 = t * Q := sq_sqrt (by positivity)
  have hD0 : 0 < D := one_pos.trans_le hD
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hDQ : Q ≤ D ^ 2 * Q := le_mul_of_one_le_left hQ0.le hD2
  have cdiv : ∀ {a : Ω} {u v : ℂ} {k : ℝ}, 0 ≤ k → Rate.T E (ω a) u v ≤ k →
      cst E μ (ω a) u v ≤ k := by
    intro a u v k hk h
    unfold cst
    exact (div_le_div_of_nonneg_right h hμ0.le).trans (div_le_self hk hμ)
  by_cases hfar : t / 8 < |c| + l2
  · -- far rectangles: the linear bound
    set R : ℝ := 19 / 2 * D * W with hR
    have hR0 : 0 ≤ R := by positivity
    obtain ⟨N, hN, hN0, hNs⟩ := hsw Ω P ω hω E hE x R hR0
    have hDW : t / 8 < D * W := hfar.trans_le hcl
    have hDW2 : D * W ≤ 8 * (D ^ 2 * Q) := by
      have h1 := mul_le_mul_of_nonneg_left hDW.le (show 0 ≤ D * W by positivity)
      have e1 : D * W * (D * W) = t * (D ^ 2 * Q) := by
        linear_combination D ^ 2 * hW2
      have h2 : D * W * t ≤ 8 * (D ^ 2 * Q) * t := by linarith
      exact le_of_mul_le_mul_right h2 ht0
    refine ⟨N, hN.mono ?_, ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ1 hCpos.le)
      rw [mul_one, hC]
      have : 0 ≤ C1 * S := mul_nonneg hC1.le hS0
      have : 0 ≤ C0 * F := by positivity
      linarith
    filter_upwards [hNs] with a ha a' b' ha' hb'
    set z : ℂ := x + e * ⟨t + a', c + b'⟩ with hz
    have hzx : dist z x ≤ R := by
      have e1 : dist z x = ‖(⟨t + a', c + b'⟩ : ℂ)‖ := by
        rw [hz, dist_eq_norm, add_sub_cancel_left, norm_mul, he, one_mul]
      rw [e1]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |t + a'| + |c + b'| ≤ R
      have h1 := abs_add_le t a'
      have h2 := abs_add_le c b'
      rw [abs_of_pos ht0] at h1
      rw [hR]
      linarith
    have h1 := cdiv (add_nonneg (mul_nonneg (by linarith) (by linarith)) (hN0 a)) (ha z hzx)
    have h2 : 0 ≤ t + a' := by
      have := (abs_le.1 ha').1
      linarith
    have h3 : C0 * (R + 1) ≤ C * D ^ 2 * Q := by
      have h4 : R + 1 ≤ 77 * (D ^ 2 * Q) := by
        rw [hR]
        linarith [hQ1.trans hDQ]
      refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans ?_
      have h5 : C0 * 77 ≤ C := by
        rw [hC]
        have : 0 ≤ C1 * S := mul_nonneg hC1.le hS0
        have : 0 ≤ C0 * F := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ D ^ 2 * Q by positivity)
      linarith
    linarith
  -- near rectangles: halving
  rw [not_lt] at hfar
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, (2 : ℝ) ^ J ≤ t ^ (1 - α / 2) ∧ t ^ (1 - α / 2) < 2 ^ (J + 1) :=
    exists_nat_pow_near (one_le_rpow ht1 (by linarith)) one_lt_two
  set h : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ i with hh
  have hh0 : ∀ i, 0 < h i := fun i => pow_pos (by norm_num) i
  have hhs : ∀ i, h i = 2 * h (i + 1) := fun i => by simp only [hh, pow_succ]; ring
  have htα : 1 ≤ t ^ (α / 2) := one_le_rpow ht1 (by linarith)
  have htsplit : t ^ (α / 2) * t ^ (1 - α / 2) = t := by
    rw [← rpow_add ht0, add_sub_cancel, rpow_one]
  have hstep : ∀ i, i ≤ J → t ^ (α / 2) ≤ h i * t := by
    intro i hi
    have h1 : (2 : ℝ) ^ i ≤ t ^ (1 - α / 2) := (pow_le_pow_right₀ one_le_two hi).trans hJ1
    have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg ht0.le (α / 2))
    rw [htsplit] at h2
    have e1 : h i * 2 ^ i = 1 := by simp only [hh]; rw [← mul_pow]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (hh0 i).le
    have e2 : h i * (t ^ (α / 2) * 2 ^ i) = t ^ (α / 2) * (h i * 2 ^ i) := by ring
    rwa [e2, e1, mul_one] at h3
  have hρ : h J * t ≤ 2 * t ^ (α / 2) := by
    have h2 := mul_le_mul_of_nonneg_left hJ2.le (rpow_nonneg ht0.le (α / 2))
    rw [htsplit] at h2
    have e1 : h J * 2 ^ (J + 1) = 2 := by
      simp only [hh, pow_succ]; rw [← mul_assoc, ← mul_pow]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (hh0 J).le
    have e2 : h J * (t ^ (α / 2) * 2 ^ (J + 1)) = t ^ (α / 2) * (h J * 2 ^ (J + 1)) := by ring
    rw [e2, e1, mul_comm (t ^ (α / 2))] at h3
    exact h3
  set G := gen t c l1 l2 with hG
  -- the random errors of the steps
  set X : ℕ → ℂ × (Bool × Bool) → Ω → ℝ := fun i p a =>
    cst E μ (ω a) (x + e * p.1) (x + e * (p.1 + (h (i + 1) : ℂ) * corner t c l1 l2 p.2))
      - dist (x + e * p.1) (x + e * (p.1 + (h (i + 1) : ℂ) * corner t c l1 l2 p.2)) with hX
  have hne : ∀ i, (G i ×ˢ (Finset.univ : Finset (Bool × Bool))).Nonempty := fun i =>
    (gen_nonempty t c l1 l2 i).product Finset.univ_nonempty
  set Vm : ℕ → Ω → ℝ := fun i a => (G i ×ˢ Finset.univ).sup' (hne i) fun p => |X i p a| with hVm
  have hcre : ∀ σ : Bool × Bool, 15 / 16 * t ≤ t + sg σ.1 * l1 := by
    intro σ
    have h1 := abs_sg σ.1
    have h2 : -1 ≤ sg σ.1 := by
      rw [← h1]
      exact neg_abs_le _
    have h3 := mul_le_mul_of_nonneg_right h2 hl10
    linarith
  have hcim : ∀ σ : Bool × Bool, |c + sg σ.2 * l2| ≤ |c| + l2 := by
    intro σ
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sg, one_mul, abs_of_nonneg hl20]
  have hVb : ∀ i, i < J → ExpBound P (Vm i) (3 * C1 * Q * ((2 * (i : ℝ) + 4) * r ^ i)) := by
    intro i hi
    have hV : ∀ p ∈ G i ×ˢ (Finset.univ : Finset (Bool × Bool)),
        ExpBound P (X i p) (3 * C1 * (r ^ i * Q)) := by
      intro p _
      set w : ℂ := (h (i + 1) : ℂ) * corner t c l1 l2 p.2 with hw
      set d : ℝ := dist (x + e * p.1) (x + e * (p.1 + w)) with hd
      have hdn : d = h (i + 1) * ‖corner t c l1 l2 p.2‖ := by
        rw [hd, norm_unit_mul he, show p.1 - (p.1 + w) = -w by ring, norm_neg, hw, norm_mul,
          Complex.norm_real, norm_of_nonneg (hh0 _).le]
      have hlow : h (i + 1) * (15 / 16 * t) ≤ d := by
        rw [hdn]
        refine mul_le_mul_of_nonneg_left ((hcre p.2).trans ?_) (hh0 _).le
        exact Complex.re_le_norm (corner t c l1 l2 p.2)
      have hup : d ≤ h i * t := by
        have h1 : ‖corner t c l1 l2 p.2‖ ≤ 2 * t := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          change |t + sg p.2.1 * l1| + |c + sg p.2.2 * l2| ≤ 2 * t
          have h2 := hcim p.2
          have h3 := abs_add_le t (sg p.2.1 * l1)
          rw [abs_mul, abs_sg, one_mul, abs_of_nonneg hl10, abs_of_pos ht0] at h3
          linarith
        rw [hdn, hhs i]
        refine (mul_le_mul_of_nonneg_left h1 (hh0 _).le).trans_eq (by ring)
      have h15 : 15 / 16 ≤ d := by
        have h1 := htα.trans (hstep (i + 1) (Nat.succ_le_of_lt hi))
        refine le_trans ?_ hlow
        linarith
      have hhi1 : h i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hdL : d ≤ L := hup.trans ((mul_le_of_le_one_left ht0.le hhi1).trans htL)
      have hQd : Qs α L A d ≤ r ^ i * Q := by
        refine (Qs_mono hα.le hL0 hA0.le dist_nonneg hup).trans_eq ?_
        rw [Qs_mul hL0 (hh0 i).le ht0.le, ← hQ]
        congr 1
        simp only [hh, hr]
        rw [← rpow_natCast ((1 / 2 : ℝ) ^ α) i, ← rpow_mul (by norm_num), mul_comm α,
          rpow_mul (by norm_num), rpow_natCast]
      have hQd1 : 1 ≤ 2 * Qs α L A d := by
        have h1 := rpow_le_Qs hL0 hSet.rpow_le (s := d) dist_nonneg
        have h2 : (15 / 16 : ℝ) ≤ (15 / 16 : ℝ) ^ α := by
          have := rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 15 / 16 by norm_num) (by norm_num)
            (show α ≤ 1 by linarith)
          rwa [rpow_one] at this
        have h3 := rpow_le_rpow (by norm_num) h15 hα.le
        linarith
      refine (hdb Ω P ω hω μ hμ L A hSet _ _ hdL).mono ?_
      rw [← hd]
      have h1 : C1 * (Qs α L A d + 1) ≤ C1 * (3 * (r ^ i * Q)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC1.le
      linarith
    have h1 := ExpBound.sup (hne i) hV
    have h2 : Nat.log 2 (G i ×ˢ (Finset.univ : Finset (Bool × Bool))).card ≤ 2 * i + 2 := by
      have h3 : (G i ×ˢ (Finset.univ : Finset (Bool × Bool))).card ≤ 2 ^ (2 * i + 2) := by
        rw [Finset.card_product]
        have h4 := card_gen t c l1 l2 i
        rw [← hG] at h4
        have e1 : (Finset.univ : Finset (Bool × Bool)).card = 4 := rfl
        rw [e1, show 2 * i + 2 = 2 * (i + 1) by ring, pow_mul, pow_succ]
        exact Nat.mul_le_mul_right _ h4
      exact (Nat.log_mono_right h3).trans_eq (Nat.log_pow one_lt_two _)
    refine h1.mono ?_
    have h5 : ((Nat.log 2 (G i ×ˢ (Finset.univ : Finset (Bool × Bool))).card + 2 : ℕ) : ℝ)
        ≤ 2 * (i : ℝ) + 4 := by exact_mod_cast (by omega : _ + 2 ≤ 2 * i + 4)
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by ring)
  -- the last step
  set ρ : ℝ := h J * (2 * t) with hρd
  have hρ0 : 0 ≤ ρ := mul_nonneg (hh0 J).le (by linarith)
  choose N hN hN0 hNs using fun p : ℂ => hsw Ω P ω hω E hE (x + e * p) ρ hρ0
  set M : Ω → ℝ := fun a => (G J).sup' (gen_nonempty t c l1 l2 J) fun p => |N p a| with hM
  have hMb : ExpBound P M (C0 * (2 + 2 * F) * Q) := by
    have h1 := ExpBound.sup (gen_nonempty t c l1 l2 J) (Z := N) fun p (_ : p ∈ G J) => hN p
    refine h1.mono ?_
    have h2 : Nat.log 2 (G J).card ≤ 2 * J := by
      have h3 : (G J).card ≤ 2 ^ (2 * J) := by
        rw [pow_mul]
        exact card_gen t c l1 l2 J
      exact (Nat.log_mono_right h3).trans_eq (Nat.log_pow one_lt_two _)
    have h4 : ((Nat.log 2 (G J).card + 2 : ℕ) : ℝ) ≤ 2 * (J : ℝ) + 2 := by
      exact_mod_cast (by omega : _ + 2 ≤ 2 * J + 2)
    have h5 : (J : ℝ) ≤ F * Q := by
      have h6 : (J : ℝ) * log 2 ≤ log t := by
        rw [← log_pow]
        refine log_le_log (by positivity) (hJ1.trans ?_)
        refine (rpow_le_rpow_of_exponent_le ht1 (show 1 - α / 2 ≤ 1 by linarith)).trans_eq
          (rpow_one t)
      have h7 : log t ≤ t ^ (α / 2) / (α / 2) := log_le_rpow_div ht0.le (by positivity)
      have h8 : t ^ (α / 2) ≤ Q :=
        (rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans htQ
      have h9 : (J : ℝ) * log 2 ≤ Q / (α / 2) :=
        h6.trans (h7.trans (div_le_div_of_nonneg_right h8 (by positivity)))
      rw [← le_div_iff₀ hl2] at h9
      refine h9.trans ?_
      rw [hF, div_div]
      exact (div_le_div_of_nonneg_right (show Q ≤ 2 * Q by linarith)
        (by positivity)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right h4 (by linarith)).trans ?_
    have h10 : 2 * (J : ℝ) + 2 ≤ (2 + 2 * F) * Q := by
      have e : (2 + 2 * F) * Q = 2 * Q + 2 * (F * Q) := by ring
      linarith
    refine (mul_le_mul_of_nonneg_right h10 (by linarith)).trans_eq (by ring)
  -- assemble
  set k : ℝ := C0 * (ρ + 1) with hk
  have hk0 : 0 ≤ k := mul_nonneg (by linarith) (by linarith)
  have hkQ : k ≤ 5 * C0 * Q := by
    have h1 : ρ ≤ 4 * Q := by
      have h2 : t ^ (α / 2) ≤ Q := (rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans htQ
      have e : ρ = 2 * (h J * t) := by rw [hρd]; ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left (show ρ + 1 ≤ 5 * Q by linarith) (show 0 ≤ C0 by linarith)
    linarith
  set U : Ω → ℝ := fun a => k + M a + ∑ i ∈ Finset.range J, Vm i a with hU
  have hUb : ExpBound P U (C * Q) := by
    have h1 := ((expBound_const (P := P) (k := k) (b := 5 * C0 * Q)
      (by rwa [abs_of_nonneg hk0]) (by positivity)).add hMb).add_sum (Finset.range J)
      (Y := Vm) (b := fun i => 3 * C1 * Q * ((2 * (i : ℝ) + 4) * r ^ i))
      fun i hi => hVb i (Finset.mem_range.1 hi)
    refine h1.mono ?_
    have h2 : ∑ i ∈ Finset.range J, 3 * C1 * Q * ((2 * (i : ℝ) + 4) * r ^ i) ≤ 3 * C1 * Q * S := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum _ fun i _ => by positivity) (by positivity)
    have e : C * Q = 80 * C0 * Q + 20 * C0 * Q + 3 * C1 * Q * S + C0 * (2 + 2 * F) * Q
        + C0 * Q + Q := by rw [hC]; ring
    have h3 : 0 ≤ C0 * Q := mul_nonneg (by linarith) hQ0.le
    linarith
  refine ⟨U, hUb, ?_⟩
  have tri : ∀ᵐ a ∂P, ∀ i ∈ Finset.range (J + 1), ∀ p ∈ G i, ∀ u v : ℂ,
      Rate.T E (ω a) u v ≤ Rate.T E (ω a) u (x + e * p) + Rate.T E (ω a) (x + e * p) v := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro p _
    exact Rate.ae_triangle_all hω hE _
  have last : ∀ᵐ a ∂P, ∀ p ∈ G J, ∀ z : ℂ, dist z (x + e * p) ≤ ρ →
      Rate.T E (ω a) (x + e * p) z ≤ k + N p a := by
    rw [eventually_all_finset]
    exact fun p _ => hNs p
  filter_upwards [tri, last, hω.ae_nearest] with a htri hlast hnear a' b' ha' hb'
  have ctri : ∀ i ≤ J, ∀ p ∈ G i, ∀ u v : ℂ,
      cst E μ (ω a) u v ≤ cst E μ (ω a) u (x + e * p) + cst E μ (ω a) (x + e * p) v := by
    intro i hi p hp u v
    unfold cst
    rw [← add_div]
    exact div_le_div_of_nonneg_right (htri i (Finset.mem_range.2 (by omega)) p hp u v) hμ0.le
  -- the chain
  have chain : ∀ j ≤ J, ∃ p ∈ G j, |a' - (p.re - (1 - h j) * t)| ≤ h j * l1 ∧
      |b' - (p.im - (1 - h j) * c)| ≤ h j * l2 ∧
      cst E μ (ω a) x (x + e * p) - p.re
        ≤ (1 - h j) * (D ^ 2 * Q) + ∑ i ∈ Finset.range j, Vm i a := by
    intro j
    induction j with
    | zero =>
      intro _
      have h00 : h 0 = 1 := pow_zero _
      refine ⟨0, by simp [hG, gen], ?_, ?_, ?_⟩
      · simpa [h00] using ha'
      · simpa [h00] using hb'
      · have : cst E μ (ω a) x x = 0 := by
          rw [cst, T_self (hnear x).1, zero_div]
        simp [h00, this]
    | succ j ih =>
      intro hj
      obtain ⟨p, hp, hre, him, hcost⟩ := ih (by omega)
      have e1 : h j * l1 = 2 * h (j + 1) * l1 := by rw [hhs j]
      have e2 : h j * l2 = 2 * h (j + 1) * l2 := by rw [hhs j]
      obtain ⟨σ1, h1⟩ := digit (hre.trans_eq e1)
      obtain ⟨σ2, h2⟩ := digit (him.trans_eq e2)
      set q : ℂ := p + (h (j + 1) : ℂ) * corner t c l1 l2 (σ1, σ2) with hq
      have hqG : q ∈ G (j + 1) := by
        rw [hG, gen]
        exact Finset.mem_image.2 ⟨(p, (σ1, σ2)),
          Finset.mem_product.2 ⟨hp, Finset.mem_univ _⟩, rfl⟩
      have qre : q.re = p.re + h (j + 1) * (t + sg σ1 * l1) := by
        simp [hq, corner, Complex.mul_re]
      have qim : q.im = p.im + h (j + 1) * (c + sg σ2 * l2) := by
        simp [hq, corner, Complex.mul_im]
      refine ⟨q, hqG, ?_, ?_, ?_⟩
      · have e3 : a' - (q.re - (1 - h (j + 1)) * t)
            = a' - (p.re - (1 - h j) * t + sg σ1 * l1 * h (j + 1)) := by
          rw [qre, hhs j]; ring
        rw [e3]; exact h1
      · have e3 : b' - (q.im - (1 - h (j + 1)) * c)
            = b' - (p.im - (1 - h j) * c + sg σ2 * l2 * h (j + 1)) := by
          rw [qim, hhs j]; ring
        rw [e3]; exact h2
      have hstepc := ctri j (by omega) p hp x (x + e * q)
      have hV : |X j (p, (σ1, σ2)) a| ≤ Vm j a :=
        Finset.le_sup' (fun p => |X j p a|)
          (Finset.mem_product.2 ⟨hp, Finset.mem_univ (σ1, σ2)⟩)
      have hXv : cst E μ (ω a) (x + e * p) (x + e * q) - dist (x + e * p) (x + e * q) ≤ Vm j a :=
        (le_abs_self _).trans hV
      set w : ℂ := (h (j + 1) : ℂ) * corner t c l1 l2 (σ1, σ2) with hw
      have wre : w.re = h (j + 1) * (t + sg σ1 * l1) := by simp [hw, corner, Complex.mul_re]
      have wim : w.im = h (j + 1) * (c + sg σ2 * l2) := by simp [hw, corner, Complex.mul_im]
      have hdist : dist (x + e * p) (x + e * q) = ‖w‖ := by
        rw [norm_unit_mul he, show p - q = -w by rw [hq]; ring, norm_neg]
      set p0 : ℝ := h (j + 1) * (15 / 16 * t) with hp0
      have hp00 : 0 < p0 := mul_pos (hh0 _) (by linarith)
      have hp0w : p0 ≤ w.re := by
        rw [wre]
        exact mul_le_mul_of_nonneg_left (hcre (σ1, σ2)) (hh0 _).le
      have hexc : ‖w‖ ≤ w.re + h (j + 1) * (D ^ 2 * Q) := by
        refine (norm_le_re_add hp00 hp0w).trans (add_le_add le_rfl ?_)
        rw [div_le_iff₀ (by positivity), wim, mul_pow]
        have h3 : (c + sg σ2 * l2) ^ 2 ≤ (D * W) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hcim (σ1, σ2)).trans hcl) 2
        have h4 : (D * W) ^ 2 = D ^ 2 * (t * Q) := by rw [mul_pow, hW2]
        have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (h (j + 1)))
        rw [h4] at h5
        have h6 : 0 ≤ h (j + 1) ^ 2 * (D ^ 2 * (t * Q)) := by positivity
        have e3 : h (j + 1) * (D ^ 2 * Q) * (2 * p0)
            = 15 / 8 * (h (j + 1) ^ 2 * (D ^ 2 * (t * Q))) := by rw [hp0]; ring
        linarith
      have e4 : q.re = p.re + w.re := by rw [qre, wre]
      have e5 : (1 - h (j + 1)) * (D ^ 2 * Q)
          = (1 - h j) * (D ^ 2 * Q) + h (j + 1) * (D ^ 2 * Q) := by rw [hhs j]; ring
      rw [Finset.sum_range_succ, e4, e5]
      linarith
  obtain ⟨p, hp, hre, him, hcost⟩ := chain J le_rfl
  set z : ℂ := x + e * ⟨t + a', c + b'⟩ with hz
  have hdz : dist z (x + e * p) ≤ ρ := by
    rw [hz, norm_unit_mul he]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    change |t + a' - p.re| + |c + b' - p.im| ≤ ρ
    have e1 : t + a' - p.re = h J * t + (a' - (p.re - (1 - h J) * t)) := by ring
    have e2 : c + b' - p.im = h J * c + (b' - (p.im - (1 - h J) * c)) := by ring
    have h1 := abs_add_le (h J * t) (a' - (p.re - (1 - h J) * t))
    have h2 := abs_add_le (h J * c) (b' - (p.im - (1 - h J) * c))
    rw [abs_of_pos (mul_pos (hh0 J) ht0)] at h1
    rw [abs_mul, abs_of_pos (hh0 J)] at h2
    rw [e1, e2, hρd]
    have h3 := mul_le_mul_of_nonneg_left (show t + l1 + |c| + l2 ≤ 2 * t by linarith) (hh0 J).le
    linarith
  have hend : cst E μ (ω a) (x + e * p) z ≤ k + M a := by
    have h1 := cdiv (add_nonneg hk0 (hN0 p a)) (hlast p hp z hdz)
    have h2 : N p a ≤ M a :=
      (le_abs_self _).trans (Finset.le_sup' (fun p => |N p a|) hp)
    linarith
  have hproj : p.re ≤ t + a' := by
    have h1 := (abs_le.1 hre).1
    have h2 := mul_le_mul_of_nonneg_left (show l1 ≤ t by linarith) (hh0 J).le
    have e : (1 - h J) * t = t - h J * t := by ring
    linarith
  have htot := ctri J le_rfl p hp x z
  have hD2Q : (1 - h J) * (D ^ 2 * Q) ≤ C * D ^ 2 * Q := by
    have h1 : (1 - h J) ≤ C := by
      have h2 : (1 : ℝ) ≤ C := by
        rw [hC]
        have : 0 ≤ C1 * S := mul_nonneg hC1.le hS0
        have : 0 ≤ C0 * F := by positivity
        linarith
      linarith [hh0 J]
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  simp only [hU]
  linarith

end Ch2
end ProximityRoutesKPZ
