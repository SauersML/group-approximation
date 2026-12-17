/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Big
public import EverySpectralRadius.Cert
public import EverySpectralRadius.Second
public import EverySpectralRadius.Words
public import Mathlib

/-!
# How much the return series grows with `I`

* `coarse`: numbers `k` with many digits change the return series very little.
* `add_sum_le_gf`: every number `k` adds at least the weight of one word of length `4 * len k + 4`.
* `fine`: one number `k` adds at most a constant times `ϑ ^ (4 * len k)`, where `ϑ` is `16 / 7` times
  the weight of one letter.

There are more than `32 ^ n` numbers with `n + 1` digits, and `(16 / 7) ^ 4 < 32`. So for large `k`
all numbers with one digit more than `k` together add more than `k` alone (`exchange`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology
open scoped ENNReal

namespace EverySpectralRadius

/-! ### Words and their weights -/

/-- The weight of a word whose letters have weight `θ`. -/
noncomputable def pw (θ : ℝ) (s : List J) : ℝ≥0∞ := ENNReal.ofReal θ ^ s.length

theorem pw_append (θ : ℝ) (s t : List J) : pw θ (s ++ t) = pw θ s * pw θ t := by
  unfold pw; rw [List.length_append, pow_add]

theorem lw_eq_pw {G : Type*} [Group G] (g : J → G) (h : ∀ _ : J, (0 : ℝ) < 1 / 65)
    (hs : ∑ _s : J, (1 / 65 : ℝ) = 1) {w : ℝ} (hw : 0 ≤ w) (s : List J) :
    lw (Law.mk J (fun _ => 1 / 65) g h hs) w s = pw (w / 65) s := by
  have h1 : (s.map fun _ => (1 / 65 : ℝ)).prod = (1 / 65) ^ s.length := by
    rw [List.map_const', List.prod_replicate]
  show ENNReal.ofReal (w ^ s.length * (s.map fun _ => (1 / 65 : ℝ)).prod) =
    ENNReal.ofReal (w / 65) ^ s.length
  rw [h1, ← mul_pow, ENNReal.ofReal_pow (mul_nonneg hw (by norm_num)), mul_one_div]

open Classical in
theorem tsum_ev (I : Set ℕ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    ∑' s : List J, (if ev I s = 1 then pw (w / 65) s else 0) = ENNReal.ofReal (gf (AI I) w) := by
  rw [← tsum_words_one (AI I) h0 h1]
  refine tsum_congr fun s => ?_
  have h2 : lw (AI I) w s = pw (w / 65) s := lw_eq_pw (gen I) _ _ h0 s
  rw [h2]
  rfl

theorem norm_bt_le (s : List J) : (bt s).norm ≤ s.length := by
  induction s with
  | nil => rw [bt_nil, FreeGroup.norm_one]; exact Nat.zero_le _
  | cons j s ih =>
    have h1 : (bl j).norm ≤ 1 := by
      cases j with
      | none => exact (FreeGroup.norm_one).le.trans (Nat.zero_le _)
      | some p => exact FreeGroup.norm_mk_le
    have h2 := FreeGroup.norm_mul_le (bl j) (bt s)
    rw [bt_cons, List.length_cons]
    omega

theorem norm_le_of_split {h : FF} {s : List J} (hs : s ∈ Split h) : h.norm ≤ s.length := by
  obtain ⟨s0, s1, s2, s3, s4, h1, h2, -, -, -⟩ := hs
  have h3 := norm_bt_le s1
  rw [h2] at h3
  rw [h1]
  simp only [List.length_append]
  omega

/-! ### Monotonicity and the coarse bound -/

theorem gf_mono {I I' : Set ℕ} (hI : I ⊆ I') {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    gf (AI I) w ≤ gf (AI I') w :=
  (summable_of_lt_one (AI I) h0 h1).tsum_le_tsum
    (fun m => mul_le_mul_of_nonneg_right
      (prob_mono (g := gen I) (g' := gen I') _ _ m fun _ _ h => ev_mono hI h) (pow_nonneg h0 m))
    (summable_of_lt_one (AI I') h0 h1)

/-- Numbers with at least `n` digits change the return series by at most `2 * (1 / 2) ^ n`. -/
theorem coarse {I I' : Set ℕ} (hI : I ⊆ I') {n : ℕ} (hn : ∀ k ∈ I' \ I, n ≤ len k) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1 / 32) : gf (AI I') w ≤ gf (AI I) w + 2 * (1 / 2) ^ n := by
  have hw : w < 1 := by linarith
  have s2 := summable_of_lt_one (AI I) h0 hw
  have s3 : Summable fun m : ℕ => (1 / 2 : ℝ) ^ n * (1 / 16) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have key : ∀ m, (AI I').prob m 1 * w ^ m ≤
      (AI I).prob m 1 * w ^ m + (1 / 2) ^ n * (1 / 16) ^ m := by
    intro m
    rcases lt_or_ge m n with hm | hm
    · have h2 : (AI I').prob m 1 ≤ (AI I).prob m 1 :=
        prob_mono (g := gen I') (g' := gen I) _ _ m fun s hs h => by
          by_contra h3
          obtain ⟨k, hk, h4⟩ := exists_split hI h h3
          have h5 : len k ≤ s.length := by
            rcases h4 with h4 | h4
            · rw [← norm_gk]; exact norm_le_of_split h4
            · rw [← norm_gk, ← FreeGroup.norm_inv_eq]; exact norm_le_of_split h4
          have h6 := hn k hk
          omega
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 m)
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ n * (1 / 16) ^ m := by positivity
      linarith
    · have h2 : (AI I').prob m 1 * w ^ m ≤ w ^ m :=
        mul_le_of_le_one_left (pow_nonneg h0 m) ((AI I').prob_le_one m 1)
      have h3 : w ^ m ≤ (1 / 2) ^ m * (1 / 16) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ h0 (by linarith) m
      have h4 : (1 / 2 : ℝ) ^ m * (1 / 16) ^ m ≤ (1 / 2) ^ n * (1 / 16) ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
          (by positivity)
      have h5 := mul_nonneg ((AI I).prob_nonneg m 1) (pow_nonneg h0 m)
      linarith
  calc gf (AI I') w ≤ ∑' m, ((AI I).prob m 1 * w ^ m + (1 / 2) ^ n * (1 / 16) ^ m) :=
        (summable_of_lt_one (AI I') h0 hw).tsum_le_tsum key (s2.add s3)
    _ = gf (AI I) w + (1 / 2) ^ n * (1 - 1 / 16)⁻¹ := by
        rw [s2.tsum_add s3, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        rfl
    _ ≤ gf (AI I) w + 2 * (1 / 2) ^ n := by
        have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        have h3 : (1 - 1 / 16 : ℝ)⁻¹ ≤ 2 := by norm_num
        have h4 := mul_le_mul_of_nonneg_left h3 h2
        linarith

/-! ### The bound from below -/

/-- Each new number adds the weight of one word. -/
theorem add_sum_le_gf {I I' : Set ℕ} (hI : I ⊆ I') (S : Finset ℕ) (hS : ∀ j ∈ S, j ∈ I' ∧ j ∉ I)
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    gf (AI I) w + ∑ j ∈ S, (w / 65) ^ (4 * len j + 4) ≤ gf (AI I') w := by
  classical
  have hθ : 0 ≤ w / 65 := div_nonneg h0 (by norm_num)
  have hg : ∀ I : Set ℕ, 0 ≤ gf (AI I) w := fun I =>
    zero_le_one.trans (one_le_gf _ h0 (summable_of_lt_one _ h0 h1))
  have hcw : ∀ j k, cw j = cw k → j = k := by
    intro j k h
    have h2 : ev {k} (cw j) = 1 := by rw [h]; exact (ev_cw {k} k).2 rfl
    exact (ev_cw {k} j).1 h2
  have h2 : ∑' s : List J, (if s ∈ S.image cw then pw (w / 65) s else 0) =
      ENNReal.ofReal (∑ j ∈ S, (w / 65) ^ (4 * len j + 4)) := by
    rw [tsum_eq_sum (s := S.image cw) fun s hs => ite_eq_right hs,
      sum_image fun a _ b _ h => hcw a b h,
      ENNReal.ofReal_sum_of_nonneg fun j _ => pow_nonneg hθ _]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_image_of_mem cw hj), pw, cw_length, ENNReal.ofReal_pow hθ]
  rw [← ENNReal.ofReal_le_ofReal_iff (hg I'),
    ENNReal.ofReal_add (hg I) (sum_nonneg fun j _ => pow_nonneg hθ _), ← h2, ← tsum_ev I h0 h1,
    ← tsum_ev I' h0 h1, ← tsum_add]
  refine tsum_le_tsum fun s => ?_
  by_cases h3 : ev I s = 1
  · have h4 : s ∉ S.image cw := by
      intro h5
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h5
      exact (hS j hj).2 ((ev_cw I j).1 h3)
    rw [ite_eq_left h3, ite_eq_right h4, add_zero, ite_eq_left (ev_mono hI h3)]
  · rw [ite_eq_right h3, zero_add]
    by_cases h4 : s ∈ S.image cw
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h4
      rw [ite_eq_left h4, ite_eq_left ((ev_cw I' j).2 (hS j hj).1)]
    · rw [ite_eq_right h4]; exact zero_le

/-! ### The Green function of the free group -/

open Classical in
/-- The sum of the weights of the words with shift `x`. -/
noncomputable def GG (θ : ℝ) (x : FF) : ℝ≥0∞ := ∑' s : List J, if bt s = x then pw θ s else 0

theorem pw_mono {θ θ' : ℝ} (h : θ ≤ θ') (s : List J) : pw θ s ≤ pw θ' s :=
  pow_le_pow_left (ENNReal.ofReal_le_ofReal h) _

theorem GG_mono {θ θ' : ℝ} (h : θ ≤ θ') (x : FF) : GG θ x ≤ GG θ' x := by
  classical
  refine tsum_le_tsum fun s => ?_
  split_ifs
  · exact pw_mono h s
  · exact le_rfl

theorem norm_mk_mul {c p : Fin 32 × Bool} {l : List (Fin 32 × Bool)} {x : FF}
    (hx : x.toWord = p :: l) (h : ¬ (c.1 = p.1 ∧ c.2 = !p.2)) :
    (FreeGroup.mk [c] * x).norm = x.norm + 1 := by
  have h1 : FreeGroup.mk [c] * x = FreeGroup.mk (c :: x.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x), FreeGroup.mul_mk]
    rfl
  have h2 : FreeGroup.reduce x.toWord = x.toWord := FreeGroup.isReduced_toWord.reduce_eq
  rw [h1, FreeGroup.norm, FreeGroup.toWord_mk, FreeGroup.reduce.cons, h2, FreeGroup.norm, hx]
  show (if c.1 = p.1 ∧ c.2 = !p.2 then l else c :: p :: l).length = (p :: l).length + 1
  rw [ite_eq_right h]; rfl

/-- At most one letter brings the walk closer to `1`. -/
theorem exists_letter (x : FF) : ∃ j0 : J, ∀ j, j ≠ j0 → x.norm ≤ ((bl j)⁻¹ * x).norm := by
  cases hx : x.toWord with
  | nil =>
    refine ⟨none, fun j _ => ?_⟩
    rw [FreeGroup.norm, hx]; exact Nat.zero_le _
  | cons p l =>
    refine ⟨some p, fun j hj => ?_⟩
    cases j with
    | none =>
      have h1 : (bl none)⁻¹ * x = x := by
        show (1 : FF)⁻¹ * x = x
        rw [inv_one, one_mul]
      rw [h1]
    | some a =>
      have h1 : (bl (some a))⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
        show (FreeGroup.mk [a])⁻¹ = _
        rw [FreeGroup.inv_mk]; rfl
      rw [h1, norm_mk_mul hx]
      · exact Nat.le_succ _
      · rintro ⟨h2, h3⟩
        exact hj (congrArg some (Prod.ext h2 (by simpa only [Bool.not_not] using congrArg Bool.not h3)))

/-- The walk on the free group alone. -/
noncomputable def LF : Law FF := Law.mk J (fun _ => 1 / 65) bl (fun _ => by norm_num) AI_w_sum

theorem LF_super {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ ≤ 1) (x : FF) :
    LF.T (fun y => ϑ ^ y.norm) x ≤ (ϑ⁻¹ + 65) / 65 * ϑ ^ x.norm := by
  classical
  obtain ⟨j0, hj0⟩ := exists_letter x
  have hpos : 0 < ϑ ^ x.norm := pow_pos h0 _
  have hinv : 0 < ϑ⁻¹ := inv_pos.2 h0
  have key : ∀ j : J, ϑ ^ ((bl j)⁻¹ * x).norm ≤
      ϑ ^ x.norm + if j = j0 then ϑ⁻¹ * ϑ ^ x.norm else 0 := by
    intro j
    by_cases hj : j = j0
    · rw [ite_eq_left hj]
      have h2 : x.norm ≤ ((bl j)⁻¹ * x).norm + 1 := by
        have h3 := FreeGroup.norm_mul_le (bl j) ((bl j)⁻¹ * x)
        have h4 := norm_bt_le [j]
        rw [mul_inv_cancel_left] at h3
        rw [bt_cons, bt_nil, mul_one, List.length_singleton] at h4
        omega
      have h3 : ϑ ^ (((bl j)⁻¹ * x).norm + 1) ≤ ϑ ^ x.norm := pow_le_pow_of_le_one h0.le h1 h2
      have h4 : ϑ ^ ((bl j)⁻¹ * x).norm = ϑ⁻¹ * ϑ ^ (((bl j)⁻¹ * x).norm + 1) := by
        rw [pow_succ', inv_mul_cancel_left₀ h0.ne']
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h3 hinv.le
      linarith
    · rw [ite_eq_right hj, add_zero]
      exact pow_le_pow_of_le_one h0.le h1 (hj0 j hj)
  have h2 : LF.T (fun y => ϑ ^ y.norm) x = ∑ j : J, 1 / 65 * ϑ ^ ((bl j)⁻¹ * x).norm := rfl
  rw [h2, ← mul_sum]
  have h3 := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => key j
  rw [sum_add_distrib, sum_const, card_univ, card_J, sum_ite_eq' univ j0, ite_eq_left (mem_univ j0),
    nsmul_eq_mul] at h3
  push_cast at h3
  have h4 : (ϑ⁻¹ + 65) / 65 * ϑ ^ x.norm = 1 / 65 * (65 * ϑ ^ x.norm + ϑ⁻¹ * ϑ ^ x.norm) := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left h3 (by norm_num)

theorem GG_le {θ ϑ q : ℝ} (hθ : 0 ≤ θ) (h0 : 0 < ϑ) (h1 : ϑ ≤ 1) (hq : q < 1)
    (h : θ * (ϑ⁻¹ + 65) ≤ q) (x : FF) : GG θ x ≤ ENNReal.ofReal (ϑ ^ x.norm * (1 - q)⁻¹) := by
  classical
  have hinv : 0 < ϑ⁻¹ := inv_pos.2 h0
  have hq0 : 0 ≤ q := (mul_nonneg hθ (by linarith)).trans h
  have hz : 0 ≤ 65 * θ := by linarith
  have hpos : 0 < ϑ ^ x.norm := pow_pos h0 _
  have h2 : GG θ x = ∑' n, ENNReal.ofReal ((65 * θ) ^ n * LF.prob n x) := by
    rw [← tsum_words LF hz x]
    refine tsum_congr fun s => ?_
    have h3 : lw LF (65 * θ) s = pw θ s := by
      have h4 : lw LF (65 * θ) s = pw (65 * θ / 65) s := lw_eq_pw bl _ _ hz s
      rw [h4, mul_div_cancel_left₀ _ (by norm_num : (65 : ℝ) ≠ 0)]
    rw [h3]
    by_cases hx : bt s = x
    · exact (ite_eq_left hx).trans (ite_eq_left hx).symm
    · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  have h5 : Summable fun n : ℕ => ϑ ^ x.norm * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq).mul_left _
  rw [h2, ← tsum_geometric_of_lt_one hq0 hq, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hpos.le (pow_nonneg hq0 n)) h5]
  refine tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  have h6 := prob_le_of_super LF (lam := (ϑ⁻¹ + 65) / 65) (div_nonneg (by linarith) (by norm_num))
    (fun y => (pow_pos h0 y.norm).le) (by rw [FreeGroup.norm_one, pow_zero]) (LF_super h0 h1) n x
  calc (65 * θ) ^ n * LF.prob n x ≤ (65 * θ) ^ n * (((ϑ⁻¹ + 65) / 65) ^ n * ϑ ^ x.norm) :=
        mul_le_mul_of_nonneg_left h6 (pow_nonneg hz n)
    _ = ϑ ^ x.norm * (θ * (ϑ⁻¹ + 65)) ^ n := by
        rw [← mul_assoc, ← mul_pow, mul_comm]
        congr 2
        ring
    _ ≤ ϑ ^ x.norm * q ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hθ (by linarith)) h n) hpos.le

/-! ### The words that one number adds -/

theorem tsum_le_of_cover {α β : Type*} {F : β → ℝ≥0∞} {K : α → ℝ≥0∞} (f : α → β)
    (h : ∀ b, F b ≠ 0 → ∃ a, f a = b ∧ F b ≤ K a) : ∑' b, F b ≤ ∑' a, K a := by
  have h' : ∀ b : Function.support F, ∃ a, f a = b ∧ F b ≤ K a := fun b => h b b.2
  choose c hc using h'
  have hinj : Function.Injective c := fun x y hxy =>
    Subtype.ext ((hc x).1.symm.trans ((congrArg f hxy).trans (hc y).1))
  calc ∑' b, F b = ∑' b : Function.support F, F b := (tsum_subtype_support F).symm
    _ ≤ ∑' b : Function.support F, K (c b) := tsum_le_tsum fun b => (hc b).2
    _ ≤ ∑' a, K a := tsum_comp_le_tsum_of_injective hinj K

theorem tsum_mul_tsum' {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    ∑' p : α × β, f p.1 * g p.2 = (∑' a, f a) * ∑' b, g b := by
  rw [tsum_prod (f := fun a b => f a * g b), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => ENNReal.tsum_mul_left

open Classical in
/-- A word together with one of the places where it can be cut. -/
theorem tsum_cut_le {θ : ℝ} (x : FF) :
    ∑' p : List J × ℕ, (if p.2 ≤ p.1.length then (if bt p.1 = x then pw θ p.1 else 0) else 0) ≤
      GG (2 * θ) x := by
  rw [tsum_prod (f := fun (t : List J) (i : ℕ) =>
    if i ≤ t.length then (if bt t = x then pw θ t else 0) else 0)]
  refine tsum_le_tsum fun t => ?_
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = if bt t = x then pw θ t else 0 := ⟨_, rfl⟩
  have h0 : ∀ i ∈ range (t.length + 1), (if i ≤ t.length then c else 0) = c := fun i hi =>
    ite_eq_left (Nat.le_of_lt_succ (mem_range.1 hi))
  have h3 : ∑' i : ℕ, (if i ≤ t.length then c else 0) = ((t.length + 1 : ℕ) : ℝ≥0∞) * c := by
    rw [tsum_eq_sum (s := range (t.length + 1)) fun i hi => ite_eq_right fun h =>
      hi (mem_range.2 (Nat.lt_succ_of_le h)), sum_congr rfl h0, sum_const, card_range,
      nsmul_eq_mul]
  rw [← hc, h3, hc]
  split_ifs
  · have h1 : pw (2 * θ) t = 2 ^ t.length * pw θ t := by
      unfold pw
      rw [ENNReal.ofReal_mul zero_le_two, mul_pow, ENNReal.ofReal_ofNat]
    rw [h1]
    refine mul_le_mul' ?_ le_rfl
    have h2 : t.length + 1 ≤ 2 ^ t.length := Nat.lt_two_pow_self
    calc ((t.length + 1 : ℕ) : ℝ≥0∞) ≤ ((2 ^ t.length : ℕ) : ℝ≥0∞) := Nat.cast_le.2 h2
      _ = 2 ^ t.length := by push_cast; rfl
  · rw [mul_zero]

open Classical in
theorem tsum_split_le {θ : ℝ} (x : FF) :
    ∑' s : List J, (if s ∈ Split x then pw θ s else 0) ≤
      GG (2 * θ) x⁻¹ * (GG θ x * (GG θ x⁻¹ * GG θ x)) := by
  calc ∑' s : List J, (if s ∈ Split x then pw θ s else 0)
      ≤ ∑' p : (List J × ℕ) × (List J × (List J × List J)),
        (if p.1.2 ≤ p.1.1.length then (if bt p.1.1 = x⁻¹ then pw θ p.1.1 else 0) else 0) *
          ((if bt p.2.1 = x then pw θ p.2.1 else 0) *
            ((if bt p.2.2.1 = x⁻¹ then pw θ p.2.2.1 else 0) *
              (if bt p.2.2.2 = x then pw θ p.2.2.2 else 0))) := by
        refine tsum_le_of_cover
          (fun p => p.1.1.drop p.1.2 ++ p.2.1 ++ p.2.2.1 ++ p.2.2.2 ++ p.1.1.take p.1.2)
          fun s hs => ?_
        have hs' : s ∈ Split x := by
          by_contra h
          exact hs (ite_eq_right h)
        rw [ite_eq_left hs']
        obtain ⟨s0, s1, s2, s3, s4, h1, h2, h3, h4, h5⟩ := hs'
        refine ⟨((s4 ++ s0, s4.length), (s1, (s2, s3))), ?_, ?_⟩
        · show (s4 ++ s0).drop s4.length ++ s1 ++ s2 ++ s3 ++ (s4 ++ s0).take s4.length = s
          rw [List.drop_left, List.take_left, h1]
        · show pw θ s ≤ (if s4.length ≤ (s4 ++ s0).length then
              (if bt (s4 ++ s0) = x⁻¹ then pw θ (s4 ++ s0) else 0) else 0) *
            ((if bt s1 = x then pw θ s1 else 0) * ((if bt s2 = x⁻¹ then pw θ s2 else 0) *
              (if bt s3 = x then pw θ s3 else 0)))
          have h6 : s4.length ≤ (s4 ++ s0).length := by
            rw [List.length_append]; exact Nat.le_add_right _ _
          rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, h1]
          simp only [pw_append]
          refine le_of_eq ?_
          ring
    _ = (∑' p : List J × ℕ, if p.2 ≤ p.1.length then (if bt p.1 = x⁻¹ then pw θ p.1 else 0)
          else 0) * (GG θ x * (GG θ x⁻¹ * GG θ x)) := by
        rw [GG, GG, ← tsum_mul_tsum', ← tsum_mul_tsum', ← tsum_mul_tsum']
    _ ≤ GG (2 * θ) x⁻¹ * (GG θ x * (GG θ x⁻¹ * GG θ x)) := mul_le_mul' (tsum_cut_le _) le_rfl

/-- One new number `k` adds at most a constant times `(16 / 7 * (w / 65)) ^ (4 * len k)`. -/
theorem fine {I I' : Set ℕ} (hI : I ⊆ I') {k : ℕ} (hk : ∀ j ∈ I' \ I, j = k) {w : ℝ} (h0 : 0 < w)
    (h1 : w ≤ 1 / 32) :
    gf (AI I') w ≤ gf (AI I) w + 2 * ((16 / 7 * (w / 65)) ^ len k * 16) ^ 4 := by
  classical
  have hw : w < 1 := by linarith
  have hθ : 0 < w / 65 := div_pos h0 (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D, D = (16 / 7 * (w / 65)) ^ len k * 16 := ⟨_, rfl⟩
  have hϑ : 0 < 16 / 7 * (w / 65) := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hG : ∀ x : FF, x.norm = len k → GG (2 * (w / 65)) x ≤ ENNReal.ofReal D := by
    intro x hx
    have h3 : 2 * (w / 65) * (16 / 7 * (w / 65))⁻¹ = 7 / 8 := by
      rw [mul_inv, mul_comm (16 / 7 : ℝ)⁻¹, ← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hθ.ne']
      norm_num
    have h4 : 2 * (w / 65) * ((16 / 7 * (w / 65))⁻¹ + 65) ≤ 15 / 16 := by
      rw [mul_add, h3]
      linarith
    have h2 := GG_le (by linarith) hϑ (by linarith) (by norm_num) h4 x
    have h5 : (1 - 15 / 16 : ℝ)⁻¹ = 16 := by norm_num
    rwa [h5, hx, ← hD] at h2
  have hG' : ∀ x : FF, x.norm = len k → GG (w / 65) x ≤ ENNReal.ofReal D := fun x hx =>
    (GG_mono (by linarith) x).trans (hG x hx)
  have hS : ∀ x : FF, x.norm = len k →
      ∑' s : List J, (if s ∈ Split x then pw (w / 65) s else 0) ≤ ENNReal.ofReal (D ^ 4) := by
    intro x hx
    have hx' : x⁻¹.norm = len k := by rw [FreeGroup.norm_inv_eq, hx]
    refine (tsum_split_le x).trans ((mul_le_mul' (hG _ hx') (mul_le_mul' (hG' _ hx)
      (mul_le_mul' (hG' _ hx') (hG' _ hx)))).trans_eq ?_)
    rw [ENNReal.ofReal_pow hD0]
    ring
  have hg : ∀ I : Set ℕ, 0 ≤ gf (AI I) w := fun I =>
    zero_le_one.trans (one_le_gf _ h0.le (summable_of_lt_one _ h0.le hw))
  have hD4 : 0 ≤ D ^ 4 := pow_nonneg hD0 4
  have h2 : gf (AI I) w + 2 * D ^ 4 = gf (AI I) w + (D ^ 4 + D ^ 4) := by ring
  rw [← hD, h2, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg (hg I) (add_nonneg hD4 hD4)),
    ENNReal.ofReal_add (hg I) (add_nonneg hD4 hD4), ENNReal.ofReal_add hD4 hD4]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (hS (gk k) (norm_gk k))
    (hS (gk k)⁻¹ (by rw [FreeGroup.norm_inv_eq, norm_gk]))))
  rw [← tsum_ev I h0.le hw, ← tsum_ev I' h0.le hw, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun s => ?_
  by_cases h3 : ev I' s = 1
  · rw [ite_eq_left h3]
    by_cases h4 : ev I s = 1
    · rw [ite_eq_left h4]; exact le_self_add
    · obtain ⟨j, hj, h5⟩ := exists_split hI h3 h4
      rw [hk j hj] at h5
      rcases h5 with h5 | h5
      · rw [ite_eq_left h5]; exact le_self_add.trans le_add_self
      · rw [ite_eq_left h5]; exact le_add_self.trans le_add_self
  · rw [ite_eq_right h3]; exact zero_le

/-! ### The exchange -/

/-- For large `k` the numbers above `k` together add more than `k` alone. -/
theorem exchange : ∃ n0 : ℕ, ∀ k, n0 ≤ len k → ∀ I I2 : Set ℕ, I ⊆ I2 → (∀ i ∈ I, i < k) →
    (∀ j, k < j → j ∈ I2) → ∀ w : ℝ, 1 / 256 ≤ w → w ≤ 1 / 32 →
      gf (AI (insert k I)) w ≤ gf (AI I2) w := by
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (1 / 256 / 65) ^ 8 / 2 ^ 17 by positivity) (show (2048 / 2401 : ℝ) < 1 by norm_num)
  refine ⟨n0, fun k hk I I2 hI hIk hI2 w h0 h1 => ?_⟩
  have hw0 : 0 < w := by linarith
  have hw : w < 1 := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = w / 65 := ⟨_, rfl⟩
  have hθ0 : 1 / 256 / 65 ≤ θ := by rw [hθ]; linarith
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ0
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  obtain ⟨n, hn⟩ : ∃ n, n = len k := ⟨_, rfl⟩
  rw [← hn] at hk
  have hk1 : k + 1 < 32 ^ n := by
    rw [hn]; exact Nat.lt_base_pow_length_digits (by norm_num)
  -- the numbers with one digit more
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = Ico (32 ^ n - 1) (32 ^ (n + 1) - 1) := ⟨_, rfl⟩
  have hp : 0 < 32 ^ n := pow_pos (by norm_num) n
  have hp1 : 32 ^ (n + 1) = 32 * 32 ^ n := pow_succ' 32 n
  have hSj : ∀ j ∈ S, k < j ∧ len j ≤ n + 1 := by
    intro j hj
    rw [hS, mem_Ico] at hj
    refine ⟨by omega, (Nat.digits_length_le_iff (by norm_num) _).2 (by omega)⟩
  have hcard : 32 ^ n ≤ #S := by
    rw [hS, Nat.card_Ico]; omega
  have low : gf (AI I) w + 32 ^ n * θ ^ (4 * n + 8) ≤ gf (AI I2) w := by
    refine le_trans ?_ (add_sum_le_gf hI S (fun j hj => ⟨hI2 j (hSj j hj).1, fun h =>
      absurd (hIk j h) (not_lt.2 (hSj j hj).1.le)⟩) hw0.le hw)
    have h2 : ∑ _j ∈ S, θ ^ (4 * n + 8) ≤ ∑ j ∈ S, (w / 65) ^ (4 * len j + 4) := by
      refine sum_le_sum fun j hj => ?_
      rw [← hθ]
      have h3 := (hSj j hj).2
      exact pow_le_pow_of_le_one hθpos.le hθ1 (by omega)
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : ((32 : ℝ) ^ n) ≤ (#S : ℝ) := by exact_mod_cast hcard
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hθpos.le (4 * n + 8))
    linarith
  have up := fine (I := I) (I' := insert k I) (Set.subset_insert k I) (k := k)
    (fun j hj => (Set.mem_insert_iff.1 hj.1).resolve_right hj.2) hw0 h1
  rw [← hθ, ← hn] at up
  -- the arithmetic
  have e1 : 2 * ((16 / 7 * θ) ^ n * 16) ^ 4 = 2 ^ 17 * ((2048 / 2401) ^ n * (32 ^ n * θ ^ (4 * n))) := by
    have e2 : ((16 / 7 * θ) ^ n) ^ 4 = (2048 / 2401) ^ n * (32 ^ n * θ ^ (4 * n)) := by
      rw [← pow_mul, mul_comm n 4, pow_mul, pow_mul θ 4 n, ← mul_pow, ← mul_pow]
      congr 1; ring
    rw [mul_pow, e2]; ring
  have e3 : (2048 / 2401 : ℝ) ^ n * 2 ^ 17 ≤ θ ^ 8 := by
    have e4 : (2048 / 2401 : ℝ) ^ n ≤ (1 / 256 / 65) ^ 8 / 2 ^ 17 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hn0.le
    rw [le_div_iff₀ (by positivity)] at e4
    exact e4.trans (pow_le_pow_left₀ (by norm_num) hθ0 8)
  have e5 : 2 * ((16 / 7 * θ) ^ n * 16) ^ 4 ≤ 32 ^ n * θ ^ (4 * n + 8) := by
    have e6 : 0 ≤ 32 ^ n * θ ^ (4 * n) := by positivity
    have e7 := mul_le_mul_of_nonneg_right e3 e6
    rw [e1, pow_add θ (4 * n) 8]
    linarith
  linarith

end EverySpectralRadius
