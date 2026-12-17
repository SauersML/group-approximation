/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Generating
public import EverySpectralRadius.Big
public import EverySpectralRadius.Cert
public import Mathlib

/-!
# The second factor, and the comparison of two members of the family

`BB` is the walk on the free product of two cyclic groups of order 21 which chooses one of the two
factors with probability one half and then a uniformly distributed element of it. Its radius is at
most `3 / 4`, and its return series at `v > 1` is at most `1 / (v - 1)` where it converges.

`HI I` is the walk on the free product of `LL` and the group of `BB` which makes a step of `AI I`
with probability `1 / 256` and a step of `BB` otherwise. For every `I` the radius of `HI I` is
below `5 / 6`. If the return series of `AI I'` exceeds that of `AI I` by at most `e` on the interval
from `1 / 256` to `1 / 32`, then a bound `r` for `HI I` gives the bound `(1 + e) * r` for `HI I'`
(`transfer`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology Monoid EverySpectralRadius.FreeProduct

namespace EverySpectralRadius

section General

variable {G : Type*} [Group G] {L : Law G}

theorem Bdd.mono {r r' : ℝ} (h : Bdd L r) (h0 : 0 ≤ r) (hr : r ≤ r') : Bdd L r' := fun n =>
  (h n).trans (pow_le_pow_left₀ h0 hr n)

/-- The bounds form a closed set. -/
theorem bdd_of_tendsto {x : ℕ → ℝ} {r : ℝ} (hx : Tendsto x atTop (𝓝 r)) (h : ∀ j, Bdd L (x j)) :
    Bdd L r := fun n => ge_of_tendsto' (hx.pow n) fun j => h j n

theorem Bdd.summable {r w : ℝ} (h : Bdd L r) (h0 : 0 ≤ r) (hw : 0 ≤ w) (hrw : r * w < 1) :
    Summable fun k => L.prob k 1 * w ^ k :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (L.prob_nonneg k 1) (pow_nonneg hw k))
    (fun k => by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (h k) (pow_nonneg hw k))
    (summable_geometric_of_lt_one (mul_nonneg h0 hw) hrw)

theorem Bdd.gf_le {r w : ℝ} (h : Bdd L r) (h0 : 0 ≤ r) (hw : 0 ≤ w) (hrw : r * w < 1) :
    gf L w ≤ (1 - r * w)⁻¹ := by
  rw [← tsum_geometric_of_lt_one (mul_nonneg h0 hw) hrw]
  exact (h.summable h0 hw hrw).tsum_le_tsum
    (fun k => by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (h k) (pow_nonneg hw k))
    (summable_geometric_of_lt_one (mul_nonneg h0 hw) hrw)

theorem bdd_one (L : Law G) : Bdd L 1 := fun n => by rw [one_pow]; exact L.prob_le_one n 1

theorem summable_of_lt_one (L : Law G) {w : ℝ} (hw : 0 ≤ w) (h1 : w < 1) :
    Summable fun k => L.prob k 1 * w ^ k :=
  (bdd_one L).summable zero_le_one hw (by rwa [one_mul])

theorem gf_le_of_lt_one (L : Law G) {w : ℝ} (hw : 0 ≤ w) (h1 : w < 1) : gf L w ≤ (1 - w)⁻¹ := by
  have h := (bdd_one L).gf_le zero_le_one hw (by rwa [one_mul])
  rwa [one_mul] at h

end General

/-! ### The uniform walk on a cyclic group -/

/-- The cyclic group of order 21. -/
abbrev Cy := Multiplicative (ZMod 21)

/-- One step leads to a uniformly distributed element. -/
noncomputable def unif : Law Cy where
  ι := Cy
  w _ := 1 / 21
  g s := s
  w_pos _ := by norm_num
  w_sum := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_multiplicative, ZMod.card]; norm_num

theorem unif_prob (n : ℕ) (x : Cy) : unif.prob (n + 1) x = 1 / 21 := by
  induction n generalizing x with
  | zero =>
    rw [unif.prob_succ, unif.prob_zero]
    show ∑ s : Cy, (1 / 21 : ℝ) * dirac (s⁻¹ * x) = 1 / 21
    rw [Finset.sum_eq_single x]
    · rw [inv_mul_cancel, dirac_one, mul_one]
    · intro s _ hs
      rw [dirac_of_ne fun h => hs (inv_mul_eq_one.1 h), mul_zero]
    · intro h; exact absurd (mem_univ x) h
  | succ n ih =>
    rw [unif.prob_succ]
    calc unif.T (unif.prob (n + 1)) x = ∑ s, unif.w s * (1 / 21) :=
          sum_congr rfl fun s _ => by rw [ih]
      _ = 1 / 21 := by rw [← sum_mul, unif.w_sum, one_mul]

theorem unif_symm : unif.Symm := ⟨Equiv.inv Cy, fun _ => ⟨rfl, rfl⟩⟩

theorem unif_gf {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : gf unif w = 1 + w / 21 * (1 - w)⁻¹ := by
  have h2 := (summable_of_lt_one unif h0 h1).tsum_eq_zero_add
  have h3 : ∑' k, unif.prob (k + 1) 1 * w ^ (k + 1) = w / 21 * (1 - w)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 h1, ← tsum_mul_left]
    exact tsum_congr fun k => by rw [unif_prob]; ring
  rw [h3, unif.prob_zero, dirac_one, pow_zero, one_mul] at h2
  exact h2

theorem lt_one_of_summable {w : ℝ} (h : Summable fun k => unif.prob k 1 * w ^ k) : w < 1 := by
  by_contra! h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.tendsto_atTop_zero.eventually_lt_const
    (show (0 : ℝ) < 1 / 21 by norm_num))
  have h2 := hN (N + 1) (Nat.le_succ N)
  rw [unif_prob] at h2
  linarith [one_le_pow₀ (n := N + 1) h1]

/-! ### The free product of two such groups -/

/-- The second factor of the construction. -/
noncomputable def BB : Law (CoprodI fun _ : Bool => Cy) :=
  mix (fun _ => unif) (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

theorem BB_symm : BB.Symm := mix_symm _ _ fun _ => unif_symm

theorem BB_ratl : Ratl BB := by
  rintro ⟨i, s⟩
  refine ⟨1 / 2 * (1 / 21), ?_⟩
  show (1 / 2 : ℝ) * (1 / 21) = _
  norm_num

theorem BB_bdd : Bdd BB (3 / 4) := by
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  have h0 : (0 : ℝ) < 3 / 4 := by norm_num
  refine cert _ _ (fun _ => unif) (w := fun _ => 3 / 4) (fun _ => h0)
    (fun _ x => summable_at unif_symm h0 (summable_of_lt_one unif h0.le h1) x) fun _ => ?_
  show (1 / 2 : ℝ) / (3 / 4) + 1 / 2 * ((1 - 1 / gf unif (3 / 4)) / (3 / 4)) ≤ 3 / 4
  rw [unif_gf h0.le h1]
  norm_num

theorem BB_gf_le {v : ℝ} (h1 : 1 < v) (h : Summable fun k => BB.prob k 1 * v ^ k) :
    gf BB v * (v - 1) ≤ 1 := by
  have h0 : 0 < v := one_pos.trans h1
  obtain ⟨w, h2, h3, h4, h5⟩ := converse (fun _ : Bool => unif) (fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num) h0 h
  have h6 : ∀ i, 1 / 2 * (v * gf BB v) ≤ gf unif (w i) := by
    intro i
    have h7 : 0 ≤ w i := (mul_pos (by norm_num) h0).le.trans (h2 i)
    have h8 : 1 ≤ gf unif (w i) := one_le_gf unif h7 (h3 i)
    have h9 := mul_le_mul_of_nonneg_right (lt_one_of_summable (h3 i)).le (zero_le_one.trans h8)
    rw [one_mul] at h9
    exact (h4 i).symm.le.trans h9
  have h7 : gf BB v = gf unif (w false) + gf unif (w true) - 1 := h5
  linarith [h6 false, h6 true]

/-! ### The free products `HI I` -/

/-- The two factors. -/
def MM : Bool → Type
  | false => LL
  | true => CoprodI fun _ : Bool => Cy

noncomputable instance MMgroup : ∀ i, Group (MM i)
  | false => inferInstanceAs (Group LL)
  | true => inferInstanceAs (Group (CoprodI fun _ : Bool => Cy))

/-- The walks on the two factors. -/
noncomputable def LM (I : Set ℕ) : ∀ i, Law (MM i)
  | false => AI I
  | true => BB

/-- The probabilities of the two factors. -/
noncomputable def αα (i : Bool) : ℝ := cond i (255 / 256) (1 / 256)

theorem αα_pos (i : Bool) : 0 < αα i := by
  cases i
  · show (0 : ℝ) < 1 / 256; norm_num
  · show (0 : ℝ) < 255 / 256; norm_num

theorem αα_sum : αα false + αα true = 1 := by
  show (1 / 256 : ℝ) + 255 / 256 = 1; norm_num

theorem LM_symm (I : Set ℕ) (i : Bool) : (LM I i).Symm := by
  cases i
  · exact AI_symm I
  · exact BB_symm

/-- The walk on the free product that belongs to `I`. -/
noncomputable def HI (I : Set ℕ) : Law (CoprodI MM) := mix (LM I) αα αα_pos αα_sum

theorem HI_symm (I : Set ℕ) : (HI I).Symm := mix_symm _ _ (LM_symm I)

theorem HI_ratl (I : Set ℕ) : Ratl (HI I) := by
  rintro ⟨i, s⟩
  cases i with
  | false =>
    obtain ⟨q, hq⟩ := AI_ratl I s
    refine ⟨1 / 256 * q, ?_⟩
    show (1 / 256 : ℝ) * (AI I).w s = _
    rw [hq]; push_cast; ring
  | true =>
    obtain ⟨q, hq⟩ := BB_ratl s
    refine ⟨255 / 256 * q, ?_⟩
    show (255 / 256 : ℝ) * BB.w s = _
    rw [hq]; push_cast; ring

theorem HI_bdd (I : Set ℕ) : Bdd (HI I) (205 / 256) := by
  have hw : ∀ i : Bool, (0 : ℝ) < cond i (5 / 4) (4 / 51) := by
    intro i; cases i
    · show (0 : ℝ) < 4 / 51; norm_num
    · show (0 : ℝ) < 5 / 4; norm_num
  have hA : Summable fun k => (AI I).prob k 1 * (4 / 51 : ℝ) ^ k :=
    summable_of_lt_one _ (by norm_num) (by norm_num)
  have hB : Summable fun k => BB.prob k 1 * (5 / 4 : ℝ) ^ k :=
    BB_bdd.summable (by norm_num) (by norm_num) (by norm_num)
  refine cert αα_pos αα_sum (LM I) (w := fun i => cond i (5 / 4) (4 / 51)) hw
    (fun i x => summable_at (LM_symm I i) (hw i) ?_ x) fun i => ?_
  · cases i
    · exact hA
    · exact hB
  · cases i with
    | false =>
      show (1 / 256 : ℝ) / (4 / 51) + 255 / 256 * ((1 - 1 / gf BB (5 / 4)) / (5 / 4)) ≤ 205 / 256
      have h1 : gf BB (5 / 4) ≤ 16 :=
        (BB_bdd.gf_le (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
      have h2 : 1 / 16 ≤ 1 / gf BB (5 / 4) :=
        one_div_le_one_div_of_le (one_pos.trans_le (one_le_gf BB (by norm_num) hB)) h1
      linarith
    | true =>
      show (255 / 256 : ℝ) / (5 / 4) + 1 / 256 * ((1 - 1 / gf (AI I) (4 / 51)) / (4 / 51)) ≤
        205 / 256
      have h1 := gf_le_of_lt_one (AI I) (w := 4 / 51) (by norm_num) (by norm_num)
      have h2 : 1 - 4 / 51 ≤ 1 / gf (AI I) (4 / 51) := by
        have h3 := one_div_le_one_div_of_le
          (one_pos.trans_le (one_le_gf (AI I) (by norm_num) hA)) h1
        rwa [one_div ((1 - 4 / 51 : ℝ)⁻¹), inv_inv] at h3
      linarith

/-- For `z ≥ 6 / 5` the point of the first factor lies between `1 / 256` and `1 / 32`. -/
theorem window {z w v Y : ℝ} (hz : 6 / 5 ≤ z) (hv : αα true * z ≤ v)
    (h : Summable fun k => BB.prob k 1 * v ^ k) (hY : 1 ≤ Y)
    (he : w * Y = αα false * (z * (Y + gf BB v - 1))) : w ≤ 1 / 32 := by
  have h1 : αα true = 255 / 256 := rfl
  have h2 : αα false = 1 / 256 := rfl
  rw [h1] at hv
  rw [h2] at he
  have hv1 : 1 < v := by linarith
  have h3 := BB_gf_le hv1 h
  have h4 : 1 ≤ gf BB v := one_le_gf BB (one_pos.trans hv1).le h
  have h5 : gf BB v * (255 / 256 * z - 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans h4)).trans h3
  have h6 : Y + gf BB v - 1 ≤ Y * gf BB v := by
    nlinarith [mul_nonneg (sub_nonneg.2 hY) (sub_nonneg.2 h4)]
  have h7 : z * gf BB v ≤ 8 := by
    have h8 : 1 / 8 * z ≤ 255 / 256 * z - 1 := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (zero_le_one.trans h4)
    linarith
  have hz0 : 0 ≤ z := by linarith
  have h10 : w * Y ≤ 1 / 32 * Y := by
    have h11 := mul_le_mul_of_nonneg_left h6 hz0
    have h12 := mul_le_mul_of_nonneg_right h7 (zero_le_one.trans hY)
    rw [he]
    linarith
  exact le_of_mul_le_mul_right h10 (one_pos.trans_le hY)

/-- The comparison at one `z`. -/
theorem compare_HI {I I' : Set ℕ} {z e : ℝ} (hz : 6 / 5 ≤ z) (he : 0 ≤ e)
    (hP : Summable fun n => (HI I).prob n 1 * z ^ n)
    (hU : ∀ w : ℝ, 1 / 256 ≤ w → w ≤ 1 / 32 → gf (AI I') w ≤ gf (AI I) w + e) :
    Bdd (HI I') ((1 + e) / z) := by
  have hz0 : 0 < z := by linarith
  refine compare αα_pos αα_sum (L := LM I) (L' := LM I') (hi := 1 / 32) (LM_symm I') rfl hz0 he
    (by norm_num) hP (fun _ _ _ hv h h1 h2 => window hz hv h h2 h1) fun w hw hw' => hU w ?_ hw'
  have h2 : αα false = 1 / 256 := rfl
  rw [h2] at hw
  linarith

/-- **Comparison of two members of the family.** -/
theorem transfer {I I' : Set ℕ} {r e : ℝ} (hr : 0 < r) (h : Bdd (HI I) r) (he : 0 ≤ e)
    (hU : ∀ w : ℝ, 1 / 256 ≤ w → w ≤ 1 / 32 → gf (AI I') w ≤ gf (AI I) w + e) :
    Bdd (HI I') ((1 + e) * r) := by
  rcases le_or_gt (5 / 6) r with h1 | h1
  · refine (HI_bdd I').mono (by norm_num) ?_
    have h2 := mul_nonneg he hr.le
    linarith
  · have hx : Tendsto (fun j : ℕ => r + (5 / 6 - r) * (1 / ((j : ℝ) + 1))) atTop
        (𝓝 (r + (5 / 6 - r) * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
    rw [mul_zero, add_zero] at hx
    refine bdd_of_tendsto (hx.const_mul (1 + e)) fun j => ?_
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := one_div_pos.2 (Nat.cast_add_one_pos j)
    have hj' : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (Nat.cast_add_one_pos j)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨q, hq⟩ : ∃ q, q = r + (5 / 6 - r) * (1 / ((j : ℝ) + 1)) := ⟨_, rfl⟩
    have hq1 : r < q := by
      have := mul_pos (sub_pos.2 h1) hj
      linarith
    have hq2 : q ≤ 5 / 6 := by
      have := mul_le_mul_of_nonneg_left hj' (sub_pos.2 h1).le
      linarith
    have hq0 : 0 < q := hr.trans hq1
    rw [← hq]
    have h3 : (1 + e) * q = (1 + e) / (1 / q) := by rw [div_div_eq_mul_div, div_one]
    rw [h3]
    refine compare_HI ?_ he (h.summable hr.le (one_div_pos.2 hq0).le ?_) hU
    · rw [le_div_iff₀ hq0]; linarith
    · rw [mul_one_div, div_lt_one hq0]; exact hq1

end EverySpectralRadius
