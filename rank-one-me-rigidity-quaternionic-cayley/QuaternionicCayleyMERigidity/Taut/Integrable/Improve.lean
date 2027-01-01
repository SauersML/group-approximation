/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Pulled
public import QuaternionicCayleyMERigidity.Taut.Integrable.Radius

/-!
# A section that cannot be improved has no tame scale

Let `t k` be the measure of the set where the displacement of a section `z` is larger than `2 ^ k`.
The scale `k` is *tame* (`IsTame`) if the numbers `t j` for the other scales `j` are controlled by
`t k`. At a large tame scale there is a section `o` that is moved much less, and `z` can be pulled
towards `o`. This makes the moment of the displacement smaller by an amount comparable with
`2 ^ (q k) * t k`, and it costs no more than a multiple of the same number. So if `z` cannot be
improved in the sense of `exists_minimal_section`, then no large scale is tame (`exists_not_tame`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

/-- The scale `k` controls the other scales. -/
structure IsTame (t : ℕ → ℝ) (a d : ℝ) (k : ℕ) : Prop where
  pos : 0 < t k
  below : ∀ j ≤ k, t j ≤ a ^ (k - j) * t k
  above : ∀ i, t (k + i) ≤ t k / d ^ i

theorem sum_pow_sub_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, v ^ (k - j) ≤ 1 / (1 - v) := by
  have h1 : 0 < 1 - v := by linarith
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    positivity
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h2 : ∑ j ∈ Finset.range k, v ^ (k + 1 - j) = v * ∑ j ∈ Finset.range k, v ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h3 : k + 1 - j = (k - j) + 1 := by
        have := Finset.mem_range.1 hj
        omega
      rw [h3, pow_succ, mul_comm]
    have h3 : k + 1 - k = 1 := by omega
    rw [h2, h3, pow_one]
    rw [le_div_iff₀ h1] at ih ⊢
    nlinarith [sq_nonneg (1 - v)]

theorem two_pow_rpow (r : ℝ) (i : ℕ) : ((2 : ℝ) ^ i) ^ r = (2 ^ r) ^ i := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- The indicator function of a set. -/
noncomputable def ind {X : Type*} (A : Set X) : X → ℝ := A.indicator fun _ => 1

theorem ind_of_mem {X : Type*} {A : Set X} {x : X} (h : x ∈ A) : ind A x = 1 :=
  Set.indicator_of_mem h _

theorem ind_of_notMem {X : Type*} {A : Set X} {x : X} (h : x ∉ A) : ind A x = 0 :=
  Set.indicator_of_notMem h _

theorem ind_nonneg {X : Type*} (A : Set X) (x : X) : 0 ≤ ind A x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem isBdd_ind {X : Type*} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    IsBdd (ind A) := by
  refine ⟨measurable_const.indicator hA, 1, fun x => ?_⟩
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx, abs_one]
  · rw [ind_of_notMem hx, abs_zero]
    exact zero_le_one

theorem integral_ind {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) : ∫ x, ind A x ∂μ = μ.real A := by
  rw [ind, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]

/-- The measure of the set where the displacement is larger than `2 ^ k`. -/
noncomputable def scale (μ : Measure X) (S : Finset G) (T : Set H) (c : G → X → H) (z : X → H)
    (k : ℕ) : ℝ := μ.real {x | (2 : ℝ) ^ k < disp S T c z x}

/-- `z` cannot be improved by more than `δ₀` times the distance. -/
def IsMinimal (μ : Measure X) (S : Finset G) (T : Set H) (c : G → X → H) (q δ₀ : ℝ) (z : X → H) :
    Prop :=
  ∀ w : X → H, HasLevels w → Integrable (fun x => (disp S T c w x : ℝ) ^ q) μ →
    Integrable (fun x => (wordDist T (z x) (w x) : ℝ) ^ q) μ →
    ∫ x, (disp S T c z x : ℝ) ^ q ∂μ ≤ ∫ x, (disp S T c w x : ℝ) ^ q ∂μ +
      δ₀ * ∫ x, (wordDist T (z x) (w x) : ℝ) ^ q ∂μ

variable [MeasurableConstSMul G X] [Countable H] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Finset G} {T : Set H} {c : G → X → H} {δ : ℕ} {r q : ℝ}

omit [MeasurableConstSMul G X] [Countable H] in
theorem scale_antitone (z : X → H) {j k : ℕ} (h : j ≤ k) :
    scale μ S T c z k ≤ scale μ S T c z j := by
  refine measureReal_mono fun x hx => ?_
  have h1 : (2 : ℝ) ^ k < disp S T c z x := hx
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two h
  exact h2.trans_lt h1

/-- At a tame scale the hypotheses of `IsNearlyFixed` hold. -/
theorem integral_le_of_tame (hsys : IsSystem S T c) (hr : 0 ≤ r) {a κ : ℝ} (ha : 1 ≤ a)
    (hab : a < 2 ^ r) {z : X → H} (hz : HasLevels z) {d : ℝ} {k : ℕ}
    (ht : IsTame (scale μ S T c z) a d k)
    (hk : (a / 2 ^ r) ^ k ≤ scale μ S T c z 0 * min κ 1) :
    ((2 ^ k : ℝ) ^ r)⁻¹ ≤ min κ 1 * scale μ S T c z k ∧
      ∫ x, min ((disp S T c z x : ℝ) / 2 ^ k) 1 ^ r ∂μ ≤
        (2 + 2 ^ r * (1 / (1 - a / 2 ^ r))) * scale μ S T c z k := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 ^ r := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  rw [← hb] at hab hk ⊢
  have hv0 : 0 ≤ a / b := div_nonneg ha0.le hb0.le
  have hv1 : a / b < 1 := (div_lt_one hb0).2 hab
  have htk := ht.pos
  have hfirst : ((2 ^ k : ℝ) ^ r)⁻¹ ≤ min κ 1 * scale μ S T c z k := by
    rw [two_pow_rpow, ← hb]
    have h1 := ht.below 0 (Nat.zero_le k)
    rw [Nat.sub_zero] at h1
    have h2 : 0 ≤ min κ 1 := by
      by_contra h3
      have h4 : 0 < scale μ S T c z 0 := lt_of_lt_of_le htk (scale_antitone z (Nat.zero_le k))
      have h5 : 0 ≤ (a / b) ^ k := pow_nonneg hv0 k
      have h6 := mul_neg_of_pos_of_neg h4 (not_le.1 h3)
      linarith
    have h3 : (a / b) ^ k ≤ a ^ k * scale μ S T c z k * min κ 1 :=
      hk.trans (mul_le_mul_of_nonneg_right h1 h2)
    rw [div_pow, div_eq_mul_inv, mul_assoc] at h3
    have h4 := le_of_mul_le_mul_left h3 (pow_pos ha0 k)
    rw [mul_comm (min κ 1)]
    exact h4
  refine ⟨hfirst, ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := integral_min_rpow_le (μ := μ) (measurable_disp_real S T hsys.levels hz)
    (fun x => Nat.cast_nonneg _) (s := fun j => (2 : ℝ) ^ j) (fun j => by positivity) h2k hr k
  have h2 : ((2 : ℝ) ^ 0 / 2 ^ k) ^ r ≤ scale μ S T c z k := by
    rw [pow_zero, one_div, Real.inv_rpow h2k.le]
    exact hfirst.trans (mul_le_of_le_one_left htk.le (min_le_right _ _))
  have h3 : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1) / 2 ^ k) ^ r *
      μ.real {x | (2 : ℝ) ^ j < disp S T c z x} ≤
        b * (1 / (1 - a / b)) * scale μ S T c z k := by
    calc _ ≤ ∑ j ∈ Finset.range k, b * scale μ S T c z k * (a / b) ^ (k - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j < k := Finset.mem_range.1 hj
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjk
          have h4 := ht.below j hjk.le
          have h5 : j + i + 1 - j = i + 1 := by omega
          rw [h5] at h4 ⊢
          have h6 : ((2 : ℝ) ^ (j + 1) / 2 ^ (j + i + 1)) ^ r = b * (b⁻¹) ^ (i + 1) := by
            have h7 : (2 : ℝ) ^ (j + 1) / 2 ^ (j + i + 1) = (2 ^ i)⁻¹ := by
              rw [div_eq_iff (by positivity)]
              have h8 : (2 : ℝ) ^ (j + i + 1) = 2 ^ i * 2 ^ (j + 1) := by ring
              rw [h8, inv_mul_cancel_left₀ (by positivity)]
            rw [h7, Real.inv_rpow (by positivity), two_pow_rpow, ← hb, pow_succ, inv_pow]
            field_simp
          rw [h6]
          calc b * b⁻¹ ^ (i + 1) * μ.real {x | (2 : ℝ) ^ j < disp S T c z x}
              ≤ b * b⁻¹ ^ (i + 1) * (a ^ (i + 1) * scale μ S T c z (j + i + 1)) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = b * scale μ S T c z (j + i + 1) * (a / b) ^ (i + 1) := by
                rw [div_eq_mul_inv, mul_pow]
                ring
      _ = b * scale μ S T c z k * ∑ j ∈ Finset.range k, (a / b) ^ (k - j) := by
          rw [Finset.mul_sum]
      _ ≤ b * scale μ S T c z k * (1 / (1 - a / b)) :=
          mul_le_mul_of_nonneg_left (sum_pow_sub_le hv0 hv1 k) (by positivity)
      _ = _ := by ring
  have h4 : μ.real {x | (2 : ℝ) ^ k < disp S T c z x} = scale μ S T c z k := rfl
  rw [h4] at h1
  calc _ ≤ _ := h1
    _ ≤ scale μ S T c z k + b * (1 / (1 - a / b)) * scale μ S T c z k + scale μ S T c z k :=
        add_le_add (add_le_add h2 h3) le_rfl
    _ = _ := by ring

variable [SMulInvariantMeasure G X μ]

/-- The gain at one scale. If `o` is moved little at the scale `lam = 8 l`, and `z` is mostly within
`R * lam` of `o`, then `z` can be improved. -/
theorem exists_better (hsys : IsSystem S T c) (hδ : IsFourPointHyperbolic T δ) (hq0 : 0 < q)
    (hqle : q ≤ 1) {z o : X → H} (hz : HasLevels z) (ho : HasLevels o)
    (hzi : Integrable (fun x => (disp S T c z x : ℝ) ^ q) μ) {l R : ℕ} (hl : 1 ≤ l) (hR : 1 ≤ R)
    {lam τ ε C₀ : ℝ} (hlam : lam = 8 * l) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hε : 0 < ε)
    (hδτ : 4 * δ ≤ τ * lam) (hzε : μ.real {x | lam < disp S T c z x} = ε)
    (hoτ : μ.real {x | τ * lam < disp S T c o x} ≤ τ * ε)
    (hzo : μ.real {x | lam / 16 < wordDist T (o x) (z x)} ≤ C₀ * ε)
    (hfar : μ.real {x | R * lam < wordDist T (o x) (z x)} ≤ ε / (4 * (S.card + 1))) :
    ∃ w : X → H, HasLevels w ∧ Integrable (fun x => (disp S T c w x : ℝ) ^ q) μ ∧
      Integrable (fun x => (wordDist T (z x) (w x) : ℝ) ^ q) μ ∧
      ∫ x, (wordDist T (z x) (w x) : ℝ) ^ q ∂μ ≤ lam ^ q * ε * (R ^ q * C₀) ∧
      ∫ x, (disp S T c w x : ℝ) ^ q ∂μ + lam ^ q * ε * ((1 - 1 / 2 ^ q) / 2) ≤
        ∫ x, (disp S T c z x : ℝ) ^ q ∂μ +
          lam ^ q * ε * ((3 * τ) ^ q * ((S.card + 1) * C₀) + (2 * R) ^ q * τ) := by
  have hT := hsys.gen'
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hm0 : (0 : ℝ) < S.card + 1 := by positivity
  obtain ⟨w, hw, hw1, hw2, hw3, hw4⟩ := exists_pulled_section (S := S) (c := c) hT hδ hz ho
    (l := l) (R := R * (8 * l)) (by nlinarith)
  have hRlam : ((R * (8 * l) : ℕ) : ℝ) = R * lam := by
    rw [hlam]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  -- the sets
  let u : X → ℝ := fun x => wordDist T (o x) (z x)
  have hu : Measurable u := ho.measurable₂ hz fun a b => (wordDist T a b : ℝ)
  have hDz := measurable_disp_real S T hsys.levels hz
  have hDo := measurable_disp_real S T hsys.levels ho
  have hDw := measurable_disp_real S T hsys.levels hw
  let U : Set X := {x | lam / 16 < u x}
  let F : Set X := {x | R * lam < u x}
  let A : Set X := {x | τ * lam < disp S T c o x}
  let D : Set X := {x | lam < disp S T c z x}
  have hU : MeasurableSet U := measurableSet_lt measurable_const hu
  have hF : MeasurableSet F := measurableSet_lt measurable_const hu
  have hA : MeasurableSet A := measurableSet_lt measurable_const hDo
  have hD : MeasurableSet D := measurableSet_lt measurable_const hDz
  have hW := measurableSet_spread S hU
  have hF' := measurableSet_spread S hF
  let V : Set X := D \ (A ∪ spread S F)
  have hV : MeasurableSet V := hD.diff (hA.union hF')
  have hWμ : μ.real (spread S U) ≤ (S.card + 1) * C₀ * ε := by
    refine (measureReal_spread_le S μ hU).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hzo hm0.le
  have hF'μ : μ.real (spread S F) ≤ ε / 4 := by
    refine (measureReal_spread_le S μ hF).trans ((mul_le_mul_of_nonneg_left hfar hm0.le).trans ?_)
    refine le_of_eq ?_
    field_simp
  have hVμ : ε / 2 ≤ μ.real V := by
    have h1 : D ⊆ V ∪ (A ∪ spread S F) := fun x hx => by
      by_cases h : x ∈ A ∪ spread S F
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have h2 : μ.real D ≤ μ.real V + (μ.real A + μ.real (spread S F)) :=
      (measureReal_mono h1).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))
    have h3 : μ.real D = ε := hzε
    have h4 : μ.real A ≤ τ * ε := hoτ
    have h5 : τ * ε ≤ 1 / 4 * ε := mul_le_mul_of_nonneg_right hτ1 hε.le
    linarith
  -- pointwise facts
  have hq0' := hq0.le
  have hnn : ∀ v : X → H, ∀ x, (0 : ℝ) ≤ disp S T c v x := fun v x => Nat.cast_nonneg _
  have hy : 0 < lam ^ q := Real.rpow_pos_of_pos hlam0 q
  have hsame : ∀ {x}, x ∉ U → w x = z x := fun {x} hx => by
    refine hw1 x ?_
    have h1 : (wordDist T (o x) (z x) : ℝ) ≤ lam / 16 := not_lt.1 hx
    have h2 : (wordDist T (o x) (z x) : ℝ) ≤ l := by
      rw [hlam] at h1
      linarith
    exact_mod_cast h2
  have hall : ∀ x, (disp S T c w x : ℝ) ≤ disp S T c z x + 2 * R * lam := by
    intro x
    have h1 := disp_le_add_of_close (S := S) (c := c) (x := x) hT (hw2 x) fun s _ => hw2 (s • x)
    have h2 : (disp S T c w x : ℝ) ≤ disp S T c z x + 2 * (R * (8 * l) : ℕ) := by
      exact_mod_cast h1
    rw [hRlam] at h2
    linarith
  have hlittle : ∀ {x}, x ∉ A → (disp S T c w x : ℝ) ≤ disp S T c z x + 3 * τ * lam := by
    intro x hx
    have h1 : (disp S T c o x : ℝ) ≤ τ * lam := not_lt.1 hx
    have h2 : (disp S T c w x : ℝ) ≤ disp S T c z x + 2 * disp S T c o x + 4 * δ := by
      exact_mod_cast hw4 x
    linarith
  have hgood : ∀ {x}, x ∉ A → x ∉ spread S F → (disp S T c w x : ℝ) ≤ lam / 2 := by
    intro x hx hxF
    obtain ⟨h1, h2⟩ := notMem_spread hxF
    have h3 : ∀ {y}, y ∉ F → wordDist T (o y) (w y) ≤ l := fun {y} hy' => by
      refine hw3 y ?_
      have h4 : (wordDist T (o y) (z y) : ℝ) ≤ R * lam := not_lt.1 hy'
      rw [← hRlam] at h4
      exact_mod_cast h4
    have h4 := disp_le_add_of_close (S := S) (c := c) (x := x) hT (h3 h1) fun s hs => h3 (h2 s hs)
    have h5 : (disp S T c w x : ℝ) ≤ disp S T c o x + 2 * l := by exact_mod_cast h4
    have h6 : (disp S T c o x : ℝ) ≤ τ * lam := not_lt.1 hx
    have h7 : τ * lam ≤ 1 / 4 * lam := mul_le_mul_of_nonneg_right hτ1 hlam0.le
    have h8 : 2 * (l : ℝ) = lam / 4 := by rw [hlam]; ring
    linarith
  have hq1 : 0 < (2 : ℝ) ^ q := by positivity
  have hg1 : 0 ≤ 1 - 1 / (2 : ℝ) ^ q := by
    rw [sub_nonneg, div_le_one hq1]
    exact Real.one_le_rpow (by norm_num) hq0'
  have hpt : ∀ x, (disp S T c w x : ℝ) ^ q + lam ^ q * (1 - 1 / 2 ^ q) * ind V x ≤
      (disp S T c z x : ℝ) ^ q + (lam ^ q * (3 * τ) ^ q * ind (spread S U) x +
        lam ^ q * (2 * R) ^ q * ind A x) := by
    intro x
    have n1 : 0 ≤ lam ^ q * (3 * τ) ^ q * ind (spread S U) x :=
      mul_nonneg (mul_nonneg hy.le (Real.rpow_nonneg (by positivity) q)) (ind_nonneg _ _)
    have n2 : 0 ≤ lam ^ q * (2 * R) ^ q * ind A x :=
      mul_nonneg (mul_nonneg hy.le (Real.rpow_nonneg (by positivity) q)) (ind_nonneg _ _)
    by_cases hxA : x ∈ A
    · have hxV : x ∉ V := fun h => h.2 (Or.inl hxA)
      rw [ind_of_notMem hxV, mul_zero, add_zero]
      rw [ind_of_mem hxA, mul_one] at n2 ⊢
      have h1 : (disp S T c w x : ℝ) ^ q ≤ (disp S T c z x : ℝ) ^ q + (2 * R * lam) ^ q :=
        (Real.rpow_le_rpow (hnn w x) (hall x) hq0').trans
          (Real.rpow_add_le_add_rpow (hnn z x) (by positivity) hq0' hqle)
      rw [Real.mul_rpow (by positivity) hlam0.le, mul_comm ((2 * (R : ℝ)) ^ q)] at h1
      linarith
    by_cases hxV : x ∈ V
    · have hxF : x ∉ spread S F := fun h => hxV.2 (Or.inr h)
      rw [ind_of_mem hxV, mul_one]
      have h1 : (disp S T c w x : ℝ) ^ q ≤ (lam / 2) ^ q :=
        Real.rpow_le_rpow (hnn w x) (hgood hxA hxF) hq0'
      have h2 : lam ^ q ≤ (disp S T c z x : ℝ) ^ q :=
        Real.rpow_le_rpow hlam0.le (le_of_lt hxV.1) hq0'
      rw [Real.div_rpow hlam0.le (by norm_num)] at h1
      have h3 : lam ^ q * (1 - 1 / 2 ^ q) = lam ^ q - lam ^ q / 2 ^ q := by ring
      rw [h3]
      linarith
    · rw [ind_of_notMem hxV, mul_zero, add_zero]
      by_cases hxW : x ∈ spread S U
      · rw [ind_of_mem hxW, mul_one] at n1 ⊢
        have h1 : (disp S T c w x : ℝ) ^ q ≤ (disp S T c z x : ℝ) ^ q + (3 * τ * lam) ^ q :=
          (Real.rpow_le_rpow (hnn w x) (hlittle hxA) hq0').trans
            (Real.rpow_add_le_add_rpow (hnn z x) (by positivity) hq0' hqle)
        rw [Real.mul_rpow (by positivity) hlam0.le, mul_comm ((3 * τ) ^ q)] at h1
        linarith
      · obtain ⟨h1, h2⟩ := notMem_spread hxW
        have h3 : disp S T c w x = disp S T c z x :=
          disp_congr (hsame h1) fun s hs => hsame (h2 s hs)
        rw [h3]
        linarith
  -- integrability
  have hwi : Integrable (fun x => (disp S T c w x : ℝ) ^ q) μ := by
    refine (hzi.add ((IsBdd.const ((2 * R * lam) ^ q)).integrable μ)).mono'
      (hDw.pow_const q).aestronglyMeasurable (ae_of_all μ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn w x) q)]
    exact (Real.rpow_le_rpow (hnn w x) (hall x) hq0').trans
      (Real.rpow_add_le_add_rpow (hnn z x) (by positivity) hq0' hqle)
  have hdm : Measurable fun x => (wordDist T (z x) (w x) : ℝ) ^ q :=
    hz.measurable₂ hw fun a b => (wordDist T a b : ℝ) ^ q
  have hdle : ∀ x, (wordDist T (z x) (w x) : ℝ) ^ q ≤ (R * lam) ^ q * ind U x := by
    intro x
    by_cases hx : x ∈ U
    · rw [ind_of_mem hx, mul_one]
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hq0'
      rw [← hRlam]
      exact_mod_cast hw2 x
    · rw [ind_of_notMem hx, mul_zero, hsame hx, wordDist_self, Nat.cast_zero,
        Real.zero_rpow hq0.ne']
  have hdi : Integrable (fun x => (wordDist T (z x) (w x) : ℝ) ^ q) μ := by
    refine (((isBdd_ind hU).const_mul ((R * lam) ^ q)).integrable μ).mono'
      hdm.aestronglyMeasurable (ae_of_all μ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q)]
    exact hdle x
  refine ⟨w, hw, hwi, hdi, ?_, ?_⟩
  · have h1 := integral_mono hdi (((isBdd_ind hU).const_mul ((R * lam) ^ q)).integrable μ) hdle
    rw [integral_const_mul, integral_ind hU, Real.mul_rpow (by positivity) hlam0.le] at h1
    refine h1.trans ?_
    calc (R : ℝ) ^ q * lam ^ q * μ.real U ≤ (R : ℝ) ^ q * lam ^ q * (C₀ * ε) :=
          mul_le_mul_of_nonneg_left hzo (by positivity)
      _ = _ := by ring
  · have b1 := (isBdd_ind hV).const_mul (lam ^ q * (1 - 1 / 2 ^ q))
    have b2 := (isBdd_ind hW).const_mul (lam ^ q * (3 * τ) ^ q)
    have b3 := (isBdd_ind hA).const_mul (lam ^ q * (2 * R) ^ q)
    have h1 : ∫ x, ((disp S T c w x : ℝ) ^ q + lam ^ q * (1 - 1 / 2 ^ q) * ind V x) ∂μ ≤
        ∫ x, ((disp S T c z x : ℝ) ^ q + (lam ^ q * (3 * τ) ^ q * ind (spread S U) x +
          lam ^ q * (2 * R) ^ q * ind A x)) ∂μ :=
      integral_mono (hwi.add (b1.integrable μ)) (hzi.add ((b2.add b3).integrable μ)) hpt
    rw [integral_add hwi (b1.integrable μ), integral_add hzi ((b2.add b3).integrable μ),
      integral_add (b2.integrable μ) (b3.integrable μ), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_ind hV, integral_ind hW, integral_ind hA] at h1
    have h2 : lam ^ q * (1 - 1 / 2 ^ q) * (ε / 2) ≤ lam ^ q * (1 - 1 / 2 ^ q) * μ.real V :=
      mul_le_mul_of_nonneg_left hVμ (mul_nonneg hy.le hg1)
    have h3 : lam ^ q * (3 * τ) ^ q * μ.real (spread S U) ≤
        lam ^ q * (3 * τ) ^ q * ((S.card + 1) * C₀ * ε) :=
      mul_le_mul_of_nonneg_left hWμ (by positivity)
    have h4 : lam ^ q * (2 * R) ^ q * μ.real A ≤ lam ^ q * (2 * R) ^ q * (τ * ε) :=
      mul_le_mul_of_nonneg_left hoτ (by positivity)
    have h5 : lam ^ q * ε * ((1 - 1 / 2 ^ q) / 2) = lam ^ q * (1 - 1 / 2 ^ q) * (ε / 2) := by ring
    have h6 : lam ^ q * ε * ((3 * τ) ^ q * ((S.card + 1) * C₀) + (2 * R) ^ q * τ) =
        lam ^ q * (3 * τ) ^ q * ((S.card + 1) * C₀ * ε) + lam ^ q * (2 * R) ^ q * (τ * ε) := by
      ring
    rw [h5, h6]
    linarith only [h1, h2, h3, h4]

/-- **No large scale is tame** for a section that cannot be improved. The number `δ₀` does not
depend on the section. -/
theorem exists_not_tame (hsys : IsSystem S T c) (hδ : IsFourPointHyperbolic T δ) {K : ℝ}
    (hK : 0 ≤ K) (hgap : HasGap μ S K) (hn : IsNearlyFixed μ S T c r) (hr : 0 ≤ r) {a : ℝ}
    (ha : 1 ≤ a) (hab : a < 2 ^ r) (hq0 : 0 < q) (hqle : q ≤ 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z : X → H, HasLevels z →
      Integrable (fun x => (disp S T c z x : ℝ) ^ q) μ → IsMinimal μ S T c q δ₀ z →
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ¬ IsTame (scale μ S T c z) a (2 ^ q) k := by
  have hd1 : 1 < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq0
  have hd2 : (2 : ℝ) ^ q ≤ 2 := by
    calc (2 : ℝ) ^ q ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hqle
      _ = 2 := Real.rpow_one 2
  -- the constants
  obtain ⟨C₀', hC₀'⟩ := hn (2 + 2 ^ r * (1 / (1 - a / 2 ^ r)))
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = max C₀' 0 := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; exact le_max_right _ _
  have hC₀le : C₀' ≤ C₀ := by rw [hC₀]; exact le_max_left _ _
  obtain ⟨R, τ₁, η, hR1, hτ₁0, _, hη0, hradius⟩ :=
    exists_radius (μ := μ) hsys hK hgap hC₀0 hd1 hd2
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 1 / 2 ^ q := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg, sub_pos, div_lt_one (by linarith)]
    exact hd1
  have hg8 : 0 < g / 8 := by linarith
  obtain ⟨v, hv0, _, hv⟩ := exists_small_factor (A := (S.card + 1) * C₀) (by positivity) hg8
  obtain ⟨τ₂, hτ₂0, _, hτ₂⟩ := exists_small_factor (A := (2 * (R : ℝ)) ^ q)
    (Real.rpow_nonneg (by positivity) q) hg8
  have hvq : 0 < v ^ q⁻¹ := Real.rpow_pos_of_pos hv0 _
  obtain ⟨τ, hτ0, hττ₁, hτ4, hτv, hττ₂⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₁ ∧ τ ≤ 1 / 4 ∧
      3 * τ ≤ v ^ q⁻¹ ∧ τ ≤ τ₂ := by
    refine ⟨min (min τ₁ (1 / 4)) (min (v ^ q⁻¹ / 3) τ₂), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hτ₁0 (by norm_num)) (lt_min (by linarith) hτ₂0)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have h1 : min (min τ₁ (1 / 4)) (min (v ^ q⁻¹ / 3) τ₂) ≤ v ^ q⁻¹ / 3 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hτvq : (3 * τ) ^ q ≤ v := by
    calc (3 * τ) ^ q ≤ (v ^ q⁻¹) ^ q := Real.rpow_le_rpow (by positivity) hτv hq0.le
      _ = v := Real.rpow_inv_rpow hv0.le hq0.ne'
  obtain ⟨κ, hκ0, hκ⟩ := hC₀' τ hτ0
  obtain ⟨δ₀, hδ₀0, _, hδ₀⟩ := exists_small_factor (A := (R : ℝ) ^ q * C₀)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R) q) hC₀0) hg8
  refine ⟨δ₀, hδ₀0, fun z hz hzi hmin => ?_⟩
  -- the scale from which on everything is small
  by_cases ht0 : scale μ S T c z 0 ≤ 0
  · refine ⟨0, fun k _ htame => ?_⟩
    have h1 := htame.pos
    have h2 := scale_antitone (μ := μ) (S := S) (T := T) (c := c) z (Nat.zero_le k)
    linarith
  rw [not_le] at ht0
  have hpow : ∀ k : ℕ, (k : ℝ) ≤ 2 ^ k := fun k => by exact_mod_cast Nat.lt_two_pow_self.le
  obtain ⟨N₁, hN₁⟩ := exists_measureReal_lt_le (μ := μ) (measurable_disp S T hsys.levels hz)
    (lt_min hκ0 hη0)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge κ⁻¹
  have hv1 : a / 2 ^ r < 1 := (div_lt_one (by positivity)).2 hab
  have hv0' : 0 ≤ a / 2 ^ r := by positivity
  obtain ⟨N₃, hN₃⟩ := exists_pow_lt_of_lt_one (mul_pos ht0 (lt_min hκ0 one_pos)) hv1
  obtain ⟨N₄, hN₄⟩ := exists_nat_ge (4 * δ / τ)
  refine ⟨N₁ + N₂ + N₃ + N₄ + 3, fun k hk htame => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = 2 ^ (k - 3) := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by rw [hl]; exact Nat.one_le_two_pow
  have hlam : (2 : ℝ) ^ k = 8 * l := by
    have h1 : k = (k - 3) + 3 := by omega
    calc (2 : ℝ) ^ k = 2 ^ ((k - 3) + 3) := by rw [← h1]
      _ = 8 * 2 ^ (k - 3) := by ring
      _ = 8 * (l : ℝ) := by rw [hl, Nat.cast_pow, Nat.cast_ofNat]
  have hlam0 : (0 : ℝ) < 2 ^ k := by positivity
  have hk1 : (N₁ : ℝ) ≤ 2 ^ k := le_trans (by exact_mod_cast (by omega : N₁ ≤ k)) (hpow k)
  have hk2 : κ⁻¹ ≤ (2 : ℝ) ^ k :=
    hN₂.trans (le_trans (by exact_mod_cast (by omega : N₂ ≤ k)) (hpow k))
  have hk4 : 4 * δ ≤ τ * (2 : ℝ) ^ k := by
    have h1 : 4 * δ / τ ≤ (2 : ℝ) ^ k :=
      hN₄.trans (le_trans (by exact_mod_cast (by omega : N₄ ≤ k)) (hpow k))
    rw [div_le_iff₀ hτ0] at h1
    linarith
  have hk3 : (a / 2 ^ r) ^ k ≤ scale μ S T c z 0 * min κ 1 :=
    (pow_le_pow_of_le_one hv0' hv1.le (by omega : N₃ ≤ k)).trans hN₃.le
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = scale μ S T c z k := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact htame.pos
  have hεle : ε ≤ min κ η := by
    rw [hε]
    refine (measureReal_mono fun x hx => ?_).trans hN₁
    have h1 : (2 : ℝ) ^ k < disp S T c z x := hx
    have h2 : (N₁ : ℝ) < disp S T c z x := lt_of_le_of_lt hk1 h1
    exact Nat.cast_lt.1 h2
  -- the nearly fixed section
  obtain ⟨h1, h2⟩ := integral_le_of_tame hsys hr ha hab hz htame hk3
  rw [← hε] at h1 h2
  have h3 : ((2 ^ k : ℝ) ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ κ * ε := by
    calc _ ≤ ((2 ^ k : ℝ) ^ r)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
      _ ≤ min κ 1 * ε := by rw [mul_one]; exact h1
      _ ≤ κ * ε := mul_le_mul_of_nonneg_right (min_le_left _ _) hε0.le
  obtain ⟨o, ho, ho1, ho2⟩ := hκ z (2 ^ k) ε hz hlam0 hε0 (hεle.trans (min_le_left _ _))
    (inv_le_of_inv_le₀ hκ0 hk2) h2 h3
  have ho2' : μ.real {x | (2 : ℝ) ^ k / 16 < wordDist T (o x) (z x)} ≤ C₀ * ε := by
    have h5 : {x | (2 : ℝ) ^ k / 16 < wordDist T (o x) (z x)} =
        {x | (2 : ℝ) ^ k / 16 < wordDist T (z x) (o x)} := by
      ext x
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, wordDist_comm hsys.gen']
    rw [h5]
    exact ho2.trans (mul_le_mul_of_nonneg_right hC₀le hε0.le)
  have hfar := hradius z o (2 ^ k) ε hz ho hlam0 hε0 (hεle.trans (min_le_right _ _))
    (fun i => by
      have h4 := htame.above i
      rw [← hε] at h4
      refine le_trans (le_of_eq ?_) h4
      rw [scale, pow_add, mul_comm])
    (by
      refine (measureReal_mono fun x hx => ?_).trans
        (ho1.trans (mul_le_mul_of_nonneg_right hττ₁ hε0.le))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hττ₁ hlam0.le) hx)
    ho2'
  obtain ⟨w, hw, hwi, hdi, hcost, hgain⟩ := exists_better hsys hδ hq0 hqle hz ho hzi hl1 hR1 hlam
    hτ0 hτ4 hε0 hk4 (by rw [hε]; rfl) ho1 ho2' hfar
  have h4 := hmin w hw hwi hdi
  have hy : 0 < ((2 : ℝ) ^ k) ^ q * ε := by positivity
  have h5 : δ₀ * ∫ x, (wordDist T (z x) (w x) : ℝ) ^ q ∂μ ≤ ((2 : ℝ) ^ k) ^ q * ε * (g / 8) := by
    calc _ ≤ δ₀ * (((2 : ℝ) ^ k) ^ q * ε * (R ^ q * C₀)) :=
          mul_le_mul_of_nonneg_left hcost hδ₀0.le
      _ = ((2 : ℝ) ^ k) ^ q * ε * (R ^ q * C₀ * δ₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hδ₀ δ₀ hδ₀0.le le_rfl) hy.le
  have h6 : ((2 : ℝ) ^ k) ^ q * ε * ((3 * τ) ^ q * ((S.card + 1) * C₀) + (2 * R) ^ q * τ) ≤
      ((2 : ℝ) ^ k) ^ q * ε * (g / 8 + g / 8) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hτ₂ τ hτ0.le hττ₂)) hy.le
    rw [mul_comm]
    exact hv _ (Real.rpow_nonneg (by positivity) q) hτvq
  rw [← hg] at hgain
  have h7 : 0 < ((2 : ℝ) ^ k) ^ q * ε * (g / 8) := mul_pos hy hg8
  have h8 : ((2 : ℝ) ^ k) ^ q * ε * (g / 2) = 4 * (((2 : ℝ) ^ k) ^ q * ε * (g / 8)) := by ring
  have h9 : ((2 : ℝ) ^ k) ^ q * ε * (g / 8 + g / 8) =
      2 * (((2 : ℝ) ^ k) ^ q * ε * (g / 8)) := by ring
  linarith

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
