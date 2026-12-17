/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Gain
public import EverySpectralRadius.IntervalLemma
public import EverySpectralRadius.Second
public import Mathlib

/-!
# The radii of the family fill an interval

The interval lemma is applied to the function `rad I`, the radius of the walk `HI I`. By `transfer` it
can be compared for two sets `I` through the return series of the walks `AI I`:

* it is monotone;
* late numbers change it by as little as we like (`coarse`);
* a late number adds at most as much as all larger ones together (`exchange`).

It remains to see that the interval is not empty: a single number `k` makes `rad` strictly larger
(`not_bdd_of_isRad`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace EverySpectralRadius

theorem exists_large (n : ℕ) : ∃ K, ∀ k, K ≤ k → n ≤ len k := by
  refine ⟨32 ^ n, fun k hk => ?_⟩
  by_contra! h
  have h1 : k + 1 < 32 ^ len k := Nat.lt_base_pow_length_digits (by norm_num)
  have h2 : 32 ^ len k ≤ 32 ^ n := Nat.pow_le_pow_right (by norm_num) h.le
  omega

/-- The radius of the walk `HI I`. -/
noncomputable def rad (I : Set ℕ) : ℝ := (exists_isRad (HI I)).choose

theorem rad_le_one (I : Set ℕ) : rad I ≤ 1 := (exists_isRad (HI I)).choose_spec.1

theorem isRad_rad (I : Set ℕ) : IsRad (HI I) (rad I) := (exists_isRad (HI I)).choose_spec.2

/-- The comparison of two members of the family, for their radii. -/
theorem rad_le {I I' : Set ℕ} {e : ℝ} (he : 0 ≤ e)
    (hU : ∀ w : ℝ, 1 / 256 ≤ w → w ≤ 1 / 32 → gf (AI I') w ≤ gf (AI I) w + e) :
    rad I' ≤ rad I + e := by
  have h0 := (isRad_rad I).nonneg
  have he1 : 0 < 1 + e := by linarith
  have h1 : rad I' ≤ (1 + e) * rad I := by
    rw [mul_comm, ← div_le_iff₀ he1]
    refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
    have hq0 : 0 < q := h0.trans_lt hq
    rw [div_le_iff₀ he1, mul_comm]
    exact (isRad_rad I').le _ (mul_nonneg he1.le hq0.le)
      (transfer hq0 ((isRad_rad I).bdd.mono h0 hq.le) he hU)
  have h2 := mul_le_mul_of_nonneg_left (rad_le_one I) he
  linarith

theorem rad_mono : Monotone rad := fun I I' hI => by
  have h1 := rad_le (I := I') (I' := I) le_rfl fun w h0 h1 => by
    rw [add_zero]
    exact gf_mono hI (by linarith) (by linarith)
  rwa [add_zero] at h1

/-- Late numbers change the radius by as little as we like. -/
theorem rad_late (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ I J : Set ℕ, (∀ j ∈ J, K ≤ j) → rad (I ∪ J) ≤ rad I + ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨K, hK⟩ := exists_large n
  refine ⟨K, fun I J hJ => ?_⟩
  have h1 := rad_le (I := I) (I' := I ∪ J) (e := 2 * (1 / 2) ^ n) (by positivity) fun w h0 h1 =>
    coarse Set.subset_union_left (fun k hk => hK k (hJ k (Or.resolve_left hk.1 hk.2))) (by linarith) h1
  linarith

/-! ### The strict inequality -/

/-- On the interval that we use the return series has slope at most `2`. -/
theorem gf_lip {G : Type*} [Group G] (L : Law G) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 / 16) : gf L y ≤ gf L x + 2 * (y - x) := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hy1 : y < 1 := by linarith
  have hx1 : x < 1 := by linarith
  have s1 := summable_of_lt_one L hx hx1
  have s2 := summable_geometric_of_lt_one hy0 hy1
  have s3 := summable_geometric_of_lt_one hx hx1
  have h1 : gf L y ≤ ∑' n, (L.prob n 1 * x ^ n + (y ^ n - x ^ n)) := by
    refine (summable_of_lt_one L hy0 hy1).tsum_le_tsum (fun n => ?_) (s1.add (s2.sub s3))
    have h2 := mul_le_mul_of_nonneg_right (L.prob_le_one n 1)
      (sub_nonneg.2 (pow_le_pow_left₀ hx hxy n))
    linarith
  rw [s1.tsum_add (s2.sub s3), s2.tsum_sub s3, tsum_geometric_of_lt_one hy0 hy1,
    tsum_geometric_of_lt_one hx hx1] at h1
  have h2 : (1 - y)⁻¹ ≤ (1 - x)⁻¹ + 2 * (y - x) := by
    obtain ⟨a, ha⟩ : ∃ a, a = (1 - x)⁻¹ := ⟨_, rfl⟩
    have h3 : a * (1 - x) = 1 := by rw [ha]; exact inv_mul_cancel₀ (by linarith)
    have ha0 : 0 ≤ a := by rw [ha]; exact inv_nonneg.2 (by linarith)
    have h4 : a * (15 / 16) ≤ 1 := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left (by linarith) ha0
    have h5 : a * (y - x) ≤ 16 / 15 * (y - x) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hxy)
    have h6 : y * (y - x) ≤ 1 / 16 * (y - x) := mul_le_mul_of_nonneg_right hy (sub_nonneg.2 hxy)
    rw [← ha, ← one_div, div_le_iff₀ (by linarith)]
    linarith
  have h7 : gf L x = ∑' n, L.prob n 1 * x ^ n := rfl
  linarith

/-- If the return series of `AI C` is larger by `e` than that of `AI ∅`, then the bound for `HI ∅`
is better by `e / 2048`. -/
theorem gap {C : Set ℕ} {z e : ℝ} (hz : 6 / 5 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 8)
    (hP : Summable fun n => (HI C).prob n 1 * z ^ n)
    (hU : ∀ w : ℝ, 1 / 256 ≤ w → w ≤ 1 / 32 → gf (AI ∅) w + e ≤ gf (AI C) w) :
    Bdd (HI ∅) (1 / z - e / 2048) := by
  have hz0 : 0 < z := by linarith
  obtain ⟨p, h1, h2, h3, h4, i1, i2⟩ := converse_weights αα_pos αα_sum (LM C) hz0 hP
  obtain ⟨x, hx⟩ : ∃ x, x = p false := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = p true := ⟨_, rfl⟩
  have hB : Summable fun k => BB.prob k 1 * v ^ k := by rw [hv]; exact h2 true
  obtain ⟨X, hX⟩ : ∃ X, X = gf (AI C) x := ⟨_, rfl⟩
  have e1 : gf (LM C false) (p false) = X := by rw [hX, hx]; rfl
  have e2 : gf (LM C true) (p true) = gf BB v := by rw [hv]; rfl
  have a1 : αα false = 1 / 256 := rfl
  have a2 : αα true = 255 / 256 := rfl
  have hx0 : 1 / 256 ≤ x := by
    have := h1 false
    rw [a1, ← hx] at this
    linarith
  have hv0 : 0 < v := by
    have := h1 true
    rw [a2, ← hv] at this
    linarith
  have hX1 : 1 ≤ X := by rw [← e1]; exact h3 false
  have hx1 : x ≤ 1 / 32 := by
    refine window hz (h1 true) (h2 true) (h3 false) ?_
    rw [← hx] at h4 ⊢
    exact h4
  rw [e2, a1, a2, ← hx, ← hv] at i1
  rw [e1, a1, a2, ← hx, ← hv] at i2
  have hX2 : X ≤ 2 := by
    have h5 := gf_le_of_lt_one (AI C) (w := x) (by linarith) (by linarith)
    rw [← hX] at h5
    refine h5.trans ?_
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  -- the new point
  obtain ⟨x', hx'⟩ : ∃ x', x' = x + e / 4 := ⟨_, rfl⟩
  have hx'0 : 0 < x' := by linarith
  have hx'1 : x' ≤ 1 / 16 := by linarith
  obtain ⟨U, hUU⟩ : ∃ U, U = gf (AI ∅) x' := ⟨_, rfl⟩
  have hsA := summable_of_lt_one (AI ∅) hx'0.le (by linarith)
  have hU1 : 1 ≤ U := by rw [hUU]; exact one_le_gf _ hx'0.le hsA
  have hUX : U ≤ X - e / 2 := by
    have h5 := gf_lip (AI ∅) (x := x) (y := x') (by linarith) (by linarith) hx'1
    have h6 := hU x hx0 hx1
    rw [← hUU] at h5
    rw [← hX] at h6
    linarith
  have hxpos : 0 < x := by linarith
  -- the first inequality
  have j1 : 1 / x' ≤ 1 / x - e / 8 := by
    obtain ⟨t, ht⟩ : ∃ t, t = 1 / x' := ⟨_, rfl⟩
    have h5 : t * x' = 1 := by rw [ht]; exact one_div_mul_cancel hx'0.ne'
    have h6 : 1 ≤ t := by rw [ht, le_div_iff₀ hx'0]; linarith
    have h7 := mul_le_mul_of_nonneg_right h6 he.le
    have h8 := mul_le_mul_of_nonneg_left (show x ≤ 1 by linarith) he.le
    rw [hx'] at h5
    rw [← ht, le_sub_iff_add_le, le_div_iff₀ hxpos]
    linarith
  -- the second inequality
  have j2 : (1 - 1 / U) / x' ≤ (1 - 1 / X) / x - e / 8 := by
    have hUpos : 0 < U := one_pos.trans_le hU1
    have hXpos : 0 < X := one_pos.trans_le hX1
    have k1 : 1 / X + e / 8 ≤ 1 / U := by
      obtain ⟨s, hs⟩ : ∃ s, s = 1 / X := ⟨_, rfl⟩
      have h5 : s * X = 1 := by rw [hs]; exact one_div_mul_cancel hXpos.ne'
      have h6 : 1 / 2 ≤ s := by rw [hs, le_div_iff₀ hXpos]; linarith
      have h7 : s * U ≤ s * (X - e / 2) := mul_le_mul_of_nonneg_left hUX (by linarith)
      have h8 := mul_le_mul_of_nonneg_right h6 he.le
      have h9 := mul_le_mul_of_nonneg_left (show U ≤ 2 by linarith) he.le
      rw [← hs, le_div_iff₀ hUpos]
      linarith
    have k2 : 0 ≤ 1 - 1 / U := by
      rw [sub_nonneg, div_le_one hUpos]; exact hU1
    have k3 : 1 ≤ 1 / x := by rw [le_div_iff₀ hxpos]; linarith
    calc (1 - 1 / U) / x' ≤ (1 - 1 / U) / x :=
          div_le_div_of_nonneg_left k2 hxpos (by linarith)
      _ ≤ (1 - 1 / X - e / 8) / x := div_le_div_of_nonneg_right (by linarith) hxpos.le
      _ = (1 - 1 / X) / x - e / 8 * (1 / x) := by ring
      _ ≤ (1 - 1 / X) / x - e / 8 := by
          have := mul_le_mul_of_nonneg_left k3 (show 0 ≤ e / 8 by linarith)
          linarith
  have hw : ∀ i : Bool, 0 < cond i v x' := by
    intro i; cases i
    · exact hx'0
    · exact hv0
  refine cert αα_pos αα_sum (LM ∅) (w := fun i => cond i v x') hw
    (fun i y => summable_at (LM_symm ∅ i) (hw i) ?_ y) fun i => ?_
  · cases i
    · exact hsA
    · exact hB
  · cases i with
    | false =>
      show (1 / 256 : ℝ) / x' + 255 / 256 * ((1 - 1 / gf BB v) / v) ≤ 1 / z - e / 2048
      have h5 : (1 / 256 : ℝ) / x' = 1 / 256 * (1 / x') := by ring
      have h6 : (1 / 256 : ℝ) / x = 1 / 256 * (1 / x) := by ring
      rw [h6] at i1
      rw [h5]
      linarith
    | true =>
      show (255 / 256 : ℝ) / v + 1 / 256 * ((1 - 1 / gf (AI ∅) x') / x') ≤ 1 / z - e / 2048
      rw [← hUU]
      linarith

theorem not_bdd_of_isRad {C : Set ℕ} {k : ℕ} (hk : k ∈ C) {a : ℝ} (ha : IsRad (HI ∅) a) :
    ¬ Bdd (HI C) a := by
  intro hC
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (1 / 256 / 65) ^ (4 * len k + 4) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 / 8 := by
    rw [he]
    exact (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)).trans (by norm_num)
  have ha0 := ha.nonneg
  have ha1 : a ≤ 205 / 256 := ha.le _ (by norm_num) (HI_bdd ∅)
  have hb : 0 < a + e / 4096 := by linarith
  have h1 := gap (C := C) (z := 1 / (a + e / 4096)) (e := e)
    (by rw [le_div_iff₀ hb]; linarith) he0 he1
    (hC.summable ha0 (one_div_pos.2 hb).le (by rw [mul_one_div, div_lt_one hb]; linarith))
    fun w h2 h3 => by
      have h4 := add_sum_le_gf (I := ∅) (I' := C) (Set.empty_subset C) {k}
        (fun j hj => by rw [mem_singleton.1 hj]; exact ⟨hk, Set.notMem_empty k⟩)
        (w := w) (by linarith) (by linarith)
      rw [sum_singleton] at h4
      have h5 : e ≤ (w / 65) ^ (4 * len k + 4) := by
        rw [he]; exact pow_le_pow_left₀ (by norm_num) (by linarith) _
      linarith
  rw [one_div_one_div] at h1
  have h2 : 0 ≤ a + e / 4096 - e / 2048 := by
    have h3 := h1 1
    rw [pow_one] at h3
    exact ((HI ∅).prob_nonneg 1 1).trans h3
  have h3 := ha.le _ h2 h1
  linarith

/-- **The radii of the walks `HI I` fill an interval.** -/
theorem exists_interval : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b < 1 ∧
    ∀ r, a < r → r < b → ∃ I : Set ℕ, IsRad (HI I) r := by
  obtain ⟨n0, hex⟩ := exchange
  obtain ⟨k0, hk0⟩ := exists_large n0
  have hb := isRad_rad (Set.Ici k0)
  refine ⟨rad ∅, rad (Set.Ici k0), (isRad_rad ∅).nonneg, ?_,
    (hb.le _ (by norm_num) (HI_bdd _)).trans_lt (by norm_num), fun r h1 h2 => ?_⟩
  · by_contra! h1
    exact not_bdd_of_isRad (Set.mem_Ici.2 (le_refl k0)) (isRad_rad ∅) (hb.bdd.mono hb.nonneg h1)
  · obtain ⟨I, rfl⟩ := exists_eq_of_exchange rad_mono rad_late
      (fun k hk I hI => by
        have h3 := rad_le (I := I ∪ Set.Ioi k) (I' := insert k I) le_rfl fun w h3 h4 => by
          rw [add_zero]
          exact hex k (hk0 k hk) I (I ∪ Set.Ioi k) Set.subset_union_left hI
            (fun j hj => Set.mem_union_right _ (Set.mem_Ioi.2 hj)) w h3 h4
        rwa [add_zero] at h3) h1.le h2
    exact ⟨I, isRad_rad I⟩

end EverySpectralRadius
