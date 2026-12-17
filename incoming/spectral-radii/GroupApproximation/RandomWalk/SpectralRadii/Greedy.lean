import GroupApproximation.RandomWalk.SpectralRadii.Gain
import GroupApproximation.RandomWalk.SpectralRadii.Second
import Mathlib

/-!
# The radii of the family fill an interval

Let `r` be a bound for `HI ∅` which is not a bound for `HI C`, where `C` contains all large numbers.
Go through the large numbers one after the other and put `k` into the set if `r` is still a bound
afterwards. The set `UU` that arises satisfies `IsRad (HI UU) r` (`greedy`):

* `r` is a bound for the finite parts and hence for the whole set;
* if infinitely many numbers were left out and a smaller number were a bound, then a late number
  that was left out could have been taken;
* if only finitely many were left out, then the last of them could have been taken, since it adds
  less than all the larger ones together (`exchange`).
-/

open Finset Filter Topology RatioLimit

namespace SpectralRadii

theorem bound_mono {I I' : Set ℕ} (hI : I ⊆ I') {r : ℝ} (hr : 0 < r) (h : Bdd (HI I') r) :
    Bdd (HI I) r := by
  have h1 := transfer (I := I') (I' := I) hr h le_rfl fun w h0 h1 => by
    rw [add_zero]; exact gf_mono hI (by linarith) (by linarith)
  rwa [add_zero, one_mul] at h1

theorem exists_large (n : ℕ) : ∃ K, ∀ k, K ≤ k → n ≤ len k := by
  refine ⟨32 ^ n, fun k hk => ?_⟩
  by_contra! h
  have h1 : k + 1 < 32 ^ len k := Nat.lt_base_pow_length_digits (by norm_num)
  have h2 : 32 ^ len k ≤ 32 ^ n := Nat.pow_le_pow_right (by norm_num) h.le
  omega

/-! ### The choice -/

open Classical in
/-- The numbers below `k` that have been taken. -/
noncomputable def SS (k0 : ℕ) (r : ℝ) : ℕ → Set ℕ
  | 0 => ∅
  | k + 1 => if k0 ≤ k ∧ Bdd (HI (insert k (SS k0 r k))) r then insert k (SS k0 r k)
    else SS k0 r k

/-- All numbers that are taken. -/
def UU (k0 : ℕ) (r : ℝ) : Set ℕ := {k | k ∈ SS k0 r (k + 1)}

section Choice

variable {k0 : ℕ} {r : ℝ}

open Classical in
theorem SS_succ (k : ℕ) : SS k0 r (k + 1) =
    if k0 ≤ k ∧ Bdd (HI (insert k (SS k0 r k))) r then insert k (SS k0 r k) else SS k0 r k := rfl

theorem SS_lt (k : ℕ) : ∀ i ∈ SS k0 r k, i < k := by
  induction k with
  | zero => intro i hi; exact absurd hi (Set.notMem_empty i)
  | succ k ih =>
    intro i hi
    rw [SS_succ] at hi
    split_ifs at hi
    · rcases Set.mem_insert_iff.1 hi with h | h
      · rw [h]; exact Nat.lt_succ_self k
      · exact (ih i h).trans (Nat.lt_succ_self k)
    · exact (ih i hi).trans (Nat.lt_succ_self k)

theorem SS_bdd (h : Bdd (HI ∅) r) (k : ℕ) : Bdd (HI (SS k0 r k)) r := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [SS_succ]
    split_ifs with h1
    · exact h1.2
    · exact ih

theorem mem_SS_succ_of_lt {i k : ℕ} (h : i < k) : i ∈ SS k0 r (k + 1) ↔ i ∈ SS k0 r k := by
  rw [SS_succ]
  split_ifs
  · exact ⟨fun h1 => (Set.mem_insert_iff.1 h1).resolve_left h.ne, fun h1 => Set.mem_insert_of_mem k h1⟩
  · exact Iff.rfl

theorem mem_UU_iff {i k : ℕ} (h : i < k) : i ∈ UU k0 r ↔ i ∈ SS k0 r k := by
  induction k with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ k ih =>
    rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h1 | h1
    · rw [mem_SS_succ_of_lt h1]; exact ih h1
    · rw [h1]; exact Iff.rfl

theorem SS_subset (k : ℕ) : SS k0 r k ⊆ UU k0 r := fun i hi => (mem_UU_iff (SS_lt k i hi)).2 hi

theorem mem_UU {k : ℕ} (hk : k0 ≤ k) (h : Bdd (HI (insert k (SS k0 r k))) r) : k ∈ UU k0 r := by
  show k ∈ SS k0 r (k + 1)
  rw [SS_succ, if_pos ⟨hk, h⟩]
  exact Set.mem_insert k _

end Choice

/-- **The greedy choice.** -/
theorem greedy {n0 k0 : ℕ}
    (hex : ∀ k, n0 ≤ len k → ∀ I I2 : Set ℕ, I ⊆ I2 → (∀ i ∈ I, i < k) →
      (∀ j, k < j → j ∈ I2) → ∀ w : ℝ, 1 / 256 ≤ w → w ≤ 1 / 32 →
        gf (AI (insert k I)) w ≤ gf (AI I2) w)
    (hk0 : ∀ k, k0 ≤ k → n0 ≤ len k) {r : ℝ} (hr : 0 < r) (h0 : Bdd (HI ∅) r)
    (h1 : ¬ Bdd (HI (Set.Ici k0)) r) : IsRad (HI (UU k0 r)) r := by
  have hlim : Tendsto (fun n : ℕ => (1 + 2 * (1 / 2 : ℝ) ^ n) * r) atTop (𝓝 ((1 + 2 * 0) * r)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2).const_add
      1).mul_const r
  rw [mul_zero, add_zero, one_mul] at hlim
  have hpos : ∀ n : ℕ, (0 : ℝ) ≤ 2 * (1 / 2) ^ n := fun n => by positivity
  have hU : Bdd (HI (UU k0 r)) r := by
    refine bdd_of_tendsto hlim fun n => ?_
    obtain ⟨K, hK⟩ := exists_large n
    refine transfer hr (SS_bdd (k0 := k0) h0 K) (hpos n) fun w h2 h3 =>
      coarse (SS_subset K) (fun k hk => hK k ?_) (by linarith) h3
    by_contra! h4
    exact hk.2 ((mem_UU_iff h4).1 hk.1)
  refine ⟨hr.le, hU, fun q hq hqU => ?_⟩
  by_contra! hqr
  obtain ⟨q', hq'⟩ : ∃ q', q' = (q + r) / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q' := by linarith
  have hqr' : q' < r := by linarith
  have hqU' : Bdd (HI (UU k0 r)) q' := hqU.mono hq (by linarith)
  by_cases hinf : ∀ K, ∃ k, K ≤ k ∧ k ∉ UU k0 r
  · -- infinitely many numbers are missing
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < (r - q') / (2 * q') from div_pos (by linarith) (by linarith))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ (by linarith)] at hn
    obtain ⟨K, hK⟩ := exists_large n
    obtain ⟨k, hk, hkU⟩ := hinf (max K k0)
    have h2 : Bdd (HI (insert k (UU k0 r))) ((1 + 2 * (1 / 2) ^ n) * q') :=
      transfer hq0 hqU' (hpos n) fun w h2 h3 =>
        coarse (Set.subset_insert k _) (fun j hj => by
          rw [(Set.mem_insert_iff.1 hj.1).resolve_right hj.2]
          exact hK k ((le_max_left _ _).trans hk)) (by linarith) h3
    have h3 : Bdd (HI (insert k (UU k0 r))) r :=
      h2.mono (mul_nonneg (add_nonneg zero_le_one (hpos n)) hq0.le) (by linarith)
    exact hkU (mem_UU ((le_max_right _ _).trans hk)
      (bound_mono (Set.insert_subset_insert (SS_subset k)) hr h3))
  · -- all large numbers are taken
    push Not at hinf
    by_cases hall : ∀ k, k0 ≤ k → k ∈ UU k0 r
    · exact h1 (bound_mono (fun k hk => hall k hk) hr hU)
    · push Not at hall
      obtain ⟨k1, hk1, hk1U⟩ := hall
      classical
      obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hinf := ⟨_, rfl⟩
      have hm1 : ∀ j, m ≤ j → j ∈ UU k0 r := by rw [hm]; exact Nat.find_spec hinf
      have hkm : k1 < m := by
        by_contra! h2
        exact hk1U (hm1 k1 h2)
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hkU : k ∉ UU k0 r := by
        intro h2
        refine Nat.find_min hinf (m := k) (by omega) fun j hj => ?_
        rcases hj.eq_or_lt with h3 | h3
        · rw [← h3]; exact h2
        · exact hm1 j h3
      have hk : k0 ≤ k := by omega
      have h2 := transfer (I := UU k0 r) (I' := insert k (SS k0 r k)) hr hU le_rfl
        fun w h3 h4 => by
          rw [add_zero]
          exact hex k (hk0 k hk) _ _ (SS_subset k) (SS_lt k) (fun j hj => hm1 j hj) w h3 h4
      rw [add_zero, one_mul] at h2
      exact hkU (mem_UU hk h2)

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
  obtain ⟨a, -, ha⟩ := exists_isRad (HI ∅)
  obtain ⟨b, -, hb⟩ := exists_isRad (HI (Set.Ici k0))
  refine ⟨a, b, ha.nonneg, ?_, (hb.le _ (by norm_num) (HI_bdd _)).trans_lt (by norm_num),
    fun r h1 h2 => ⟨UU k0 r, greedy hex hk0 (ha.nonneg.trans_lt h1) (ha.bdd.mono ha.nonneg h1.le)
      fun h3 => absurd (hb.le r (ha.nonneg.trans h1.le) h3) (not_le.2 h2)⟩⟩
  by_contra! h1
  exact not_bdd_of_isRad (Set.mem_Ici.2 (le_refl k0)) ha (hb.bdd.mono hb.nonneg h1)

end SpectralRadii
