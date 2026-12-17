/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Punctured
public import LochNessFiniteQuotients.SurfaceGroup.SurfaceLines

/-!
# The circles and the bridges go to the end of the surface

`circle_escapes`, `bridge_escapes`: for a compact set `K` of the surface, the `n`-th circle and
the `n`-th bridge are disjoint from `K` for all large `n`. Here `K` may contain the point
`(0, 0)`.

The proof. The first coordinate of the point of the surface under `z` does not change under the
letters. A point of the line can be moved along its track into `piece` (`exists_mem_piece`),
where the covering map is given by a formula. There a compact set gives bounds for the position
and for the height, from above and from below (`exists_bounds`). The pieces of the axis of the
`n`-th circle are one large half circle and `2 n` small ones, and the small ones that are not
far to the left or to the right are very small (`axis_far`, `small_far`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

open PingPong Set Filter

/-! ### Along the track into `piece` -/

/-- A point of the half circle of a letter lies in `piece`. -/
theorem mem_piece_of_side_eq {i : Letter} {z : Plane} (h : side i.lo i.hi z = 0) : z ∈ piece := by
  intro j
  by_contra hj
  have hj' := not_le.1 hj
  have e : i = j := letter_eq_of_mem h.le hj'.le
  subst e
  exact hj'.ne h

/-- If a letter carries `y` into `piece` and into its own region, then `y` was in `piece` before. -/
theorem mem_piece_of_letter {i : Letter} {y : Plane} (h : letterMap i y ∈ piece)
    (h' : side i.lo i.hi (letterMap i y) ≤ 0) : y ∈ piece := by
  have h1 : side i.lo i.hi (letterMap i y) = 0 := le_antisymm h' (h i)
  have e : i.inv.inv = i := letters.inv_inv i
  have h2 := side_letter_eq (i := i.inv) (z := letterMap i y) (by rw [e]; exact h1)
  rw [letterMap_inv_apply] at h2
  exact mem_piece_of_side_eq h2

/-- Every point of a track can be moved along the track into `piece`. -/
theorem exists_mem_piece (S : Track letters) {x : Plane} (hx : x ∈ S.A) :
    ∃ k, (S.c k)⁻¹ • x ∈ piece := by
  have step : ∀ {i : Letter} {γ : Plane ≃ₜ Plane}, PingPong.Red letters i γ → γ • x ∈ piece →
      (∃ k, (S.c k)⁻¹ • x ∈ piece) ∨ side i.lo i.hi (γ • x) ≤ 0 := by
    intro i γ h hp
    rcases S.red_step h 0 with ⟨k, hk⟩ | h1
    · rw [S.zero, inv_one, mul_one] at hk
      exact Or.inl ⟨k, by rw [← hk]; exact hp⟩
    · have h2 := h1 x hx
      rw [S.zero, inv_one, mul_one] at h2
      exact Or.inr h2
  have key : ∀ {i : Letter} {γ : Plane ≃ₜ Plane}, PingPong.Red letters i γ → γ • x ∈ piece →
      ∃ k, (S.c k)⁻¹ • x ∈ piece := by
    intro i γ h
    induction h with
    | one i =>
      intro hp
      rcases step (PingPong.Red.one i) hp with h1 | h1
      · exact h1
      · refine ⟨0, ?_⟩
        rw [S.zero, inv_one, one_smul]
        exact mem_piece_of_letter (i := i) (y := x) hp h1
    | cons i j γ hγ hij ih =>
      intro hp
      rcases step (PingPong.Red.cons i j γ hγ hij) hp with h1 | h1
      · exact h1
      · rw [mul_smul] at hp h1
        exact ih (mem_piece_of_letter (i := i) (y := γ • x) hp h1)
  obtain ⟨n, γ, hγ, hz⟩ := exists_word_mem_piece x
  rcases eq_one_or_red letters hγ.mem_closure with h | ⟨i, h⟩
  · refine ⟨0, ?_⟩
    rw [h] at hz
    rw [S.zero, inv_one, one_smul]
    exact hz
  · exact key h hz

/-! ### The first coordinate -/

/-- The first coordinate of the point of the surface under `z`. -/
def zUnder (z : Plane) : ℂ := (puncturedCover z).1.1.1

theorem zUnder_letter (i : Letter) (z : Plane) : zUnder (letterMap i z) = zUnder z := by
  have h := isPiece.extend_map (pairOf (word_letter letters i)) z
  rw [onSurface_letter] at h
  have h1 := congrArg (fun x : PuncturedSurface => x.1.1.1) h
  have h2 : ∀ x : PuncturedSurface, (sw x).1.1.1 = x.1.1.1 := fun _ => rfl
  exact h1.trans (h2 _)

theorem zUnder_track (S : Track letters) (x : Plane) (k : ℤ) :
    zUnder ((S.c k)⁻¹ • x) = zUnder x := by
  have key : ∀ k, zUnder ((S.c k)⁻¹ • x) = zUnder ((S.c (k + 1))⁻¹ • x) := by
    intro k
    rw [S.inv_eq k, mul_smul]
    exact zUnder_letter (S.e k) _
  induction k using Int.induction_on with
  | zero => rw [S.zero, inv_one, one_smul]
  | succ k ih => exact (key _).symm.trans ih
  | pred k ih =>
    have h := key (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.trans ih

theorem zUnder_piece {z : Plane} (hz : z ∈ piece) : zUnder z = foldZ (lift z) :=
  congrArg (fun x : PuncturedSurface => x.1.1.1) (isPiece.extend_of_mem ⟨z, hz⟩)

/-- Over a compact set the points of `piece` are bounded, and their heights are bounded below. -/
theorem exists_bounds {K : Set ℂ} (hK : IsCompact K) : ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ piece,
    zUnder z ∈ K → |z.1.1| ≤ R ∧ (lift z).im ≤ R ∧ 1 ≤ R * (lift z).im := by
  have hA := isCompact_foldZ hK
  obtain ⟨a, ha⟩ := hA.exists_bound_of_continuousOn UpperHalfPlane.continuous_re.continuousOn
  obtain ⟨b, hb⟩ := hA.exists_bound_of_continuousOn UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨c, hc⟩ := hA.exists_bound_of_continuousOn
    (UpperHalfPlane.continuous_im.inv₀ fun w => w.im_pos.ne').continuousOn
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have c0 := abs_nonneg c
  refine ⟨|a| + |b| + |c| + 1, by linarith, fun z hz hzK => ?_⟩
  have h1 : lift z ∈ {w | w ∈ Dom ∧ foldZ w ∈ K} :=
    ⟨lift_mem_dom hz, by rw [← zUnder_piece hz]; exact hzK⟩
  have h2 : |(lift z).re| ≤ a := ha _ h1
  have h3 : |(lift z).im| ≤ b := hb _ h1
  have h4 : |(lift z).im⁻¹| ≤ c := hc _ h1
  have p := (lift z).im_pos
  rw [lift_re, abs_le] at h2
  rw [abs_of_pos p] at h3
  rw [abs_of_pos (inv_pos.2 p)] at h4
  have a1 := le_abs_self a
  have b1 := le_abs_self b
  have c1 := le_abs_self c
  refine ⟨abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith, ?_⟩
  have h5 := mul_le_mul_of_nonneg_right (by linarith : (lift z).im⁻¹ ≤ |a| + |b| + |c| + 1) p.le
  rwa [inv_mul_cancel₀ p.ne'] at h5

/-! ### The estimate -/

/-- The large half circle of the `n`-th circle is high or far to the left or to the right. -/
theorem axis_far {n : ℕ} (hn : 1 ≤ n) {z : Plane} (hz : z ∈ PingPong.arc n 0) {R : ℝ} (hR : 1 ≤ R)
    (hnR : 4 * R ^ 2 + R + 1 ≤ n) (h1 : |z.1.1| ≤ R) (h2 : (lift z).im ≤ R) : False := by
  obtain ⟨b1, b2, b3, b4⟩ := axis_bounds hn
  have hz' : (z.1.1 - lft n 0) * (z.1.1 - rgt n 0) + z.1.2 ^ 2 = 0 := hz
  obtain ⟨u1, u2⟩ := abs_le.1 h1
  have R2 : R ≤ R ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (by linarith) hR
  have p1 : 2 * R ≤ lft n 0 - z.1.1 := by linarith
  have p2 : 2 * R ≤ z.1.1 - rgt n 0 := by linarith
  have p3 := mul_le_mul p1 p2 (by linarith) (by linarith)
  have p4 := pow_le_pow_left₀ (lift z).im_pos.le h2 2
  rw [lift_im_sq] at p4
  have p5 := extra_nonneg z.1.1
  have p6 : z.1.2 ^ 2 = (lft n 0 - z.1.1) * (z.1.1 - rgt n 0) := by linear_combination hz'
  have p7 : 2 * R * (2 * R) = 4 * R ^ 2 := by ring
  linarith

/-- The small half circles of the `n`-th circle are very low or far to the left or to the right. -/
theorem small_far {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (i1 : 1 ≤ i) (i2 : i ≤ 2 * n) {z : Plane}
    (hz : z ∈ PingPong.arc n i) {R : ℝ} (hR : 1 ≤ R) (hnR : 4 * R ^ 2 + R + 1 ≤ n)
    (h1 : |z.1.1| ≤ R) (h3 : 1 ≤ R * (lift z).im) : False := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  obtain ⟨b1, b2, b3, b4⟩ := piece_bounds hn i1 i2
  have hz0 : side (lft n i) (rgt n i) z = 0 := hz
  have hz' : (z.1.1 - lft n i) * (z.1.1 - rgt n i) + z.1.2 ^ 2 = 0 := hz
  obtain ⟨s1, s2⟩ := side_bounds (by linarith) hz0.le
  obtain ⟨u1, u2⟩ := abs_le.1 h1
  have R2 : R ≤ R ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (by linarith) hR
  have R8 : 0 < 8 * R ^ 2 := by linarith
  -- half of the width of the half circle is less than `B`
  obtain ⟨B, hB, B0⟩ : ∃ B : ℝ, B * (8 * R ^ 2) = 1 ∧ 0 < B :=
    ⟨(8 * R ^ 2)⁻¹, inv_mul_cancel₀ R8.ne', inv_pos.2 R8⟩
  have B1 : 8 * B ≤ 1 := by
    have h4 := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ 8 * R ^ 2) B0.le
    linarith
  have l1 := lev_ge n i
  have l2 := lev_le_add n i
  have w1 : 8 * R ^ 2 < lev n i - shift n := by linarith
  have w2 : 8 * R ^ 2 < 4 * n + 4 - shift n - lev n i := by linarith
  have c1 := mul_lt_mul_of_pos_left w1 B0
  have c2 := mul_lt_mul_of_pos_left w2 B0
  rw [hB] at c1 c2
  have l := (lft_bounds (n := n) (i := i) (B := B) (by linarith) c1).1
  have r := (rgt_bounds (n := n) (i := i) (B := B) (by linarith) c2).2
  have v1 : z.1.2 ^ 2 = (z.1.1 - lft n i) * (rgt n i - z.1.1) := by linear_combination hz'
  have v2 := mul_le_mul (by linarith : z.1.1 - lft n i ≤ 2 * B)
    (by linarith : rgt n i - z.1.1 ≤ 2 * B) (by linarith) (by linarith)
  -- the point is near a half integer
  have x1 : 1 / 2 - B ≤ |z.1.1| := by
    rcases le_or_gt i (n : ℤ) with h | h
    · have h4 : (i : ℝ) ≤ n := by exact_mod_cast h
      have h5 := neg_le_abs z.1.1
      linarith
    · have h4 : (n : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : (n : ℤ) + 1 ≤ i)
      have h5 := le_abs_self z.1.1
      linarith
  have x2 : extra z.1.1 ≤ B / 2 := max_le (by linarith) (by linarith)
  have v3 := mul_le_mul_of_nonneg_right B1 B0.le
  have v4 : (lift z).im ^ 2 ≤ B := by
    rw [lift_im_sq]
    linarith
  have v5 : 1 ≤ (R * (lift z).im) ^ 2 := one_le_pow₀ h3
  rw [mul_pow] at v5
  have v6 := mul_le_mul_of_nonneg_left v4 (sq_nonneg R)
  linarith

/-- **The circles leave every compact set.** -/
theorem circle_escapes {K : Set Surface} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ PingPong.arc n 0, (puncturedCover z).1 ∉ K := by
  obtain ⟨R, hR, hb⟩ := exists_bounds (hK.image (continuous_fst.comp continuous_subtypeVal))
  filter_upwards [eventually_ge_atTop (max 1 ⌈4 * R ^ 2 + R + 1⌉₊)] with n hn z hz hzK
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnR : 4 * R ^ 2 + R + 1 ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  obtain ⟨k, hk⟩ := exists_mem_piece (axisTrack n hn1) hz
  obtain ⟨a, b, c⟩ := hb _ hk (by rw [zUnder_track]; exact ⟨_, hzK, rfl⟩)
  have key : ∀ i : ℤ, 0 ≤ i → i ≤ 2 * n →
      ((axisTrack n hn1).c k)⁻¹ • z ∈ PingPong.arc n i → False := by
    intro i i0 i1 h1
    rcases i0.eq_or_lt with h | h
    · subst h
      exact axis_far hn1 h1 hR hnR a b
    · exact small_far hn1 (by omega) i1 h1 hR hnR a c
  exact key _ (Int.emod_nonneg k (period_pos n).ne')
    (Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n))) (prods_smul_mem hn1 hz k)

/-- **The bridges leave every compact set.** -/
theorem bridge_escapes {K : Set Surface} (hK : IsCompact K) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ bridgeArc m, (puncturedCover z).1 ∉ K := by
  obtain ⟨R, -, hb⟩ := exists_bounds (hK.image (continuous_fst.comp continuous_subtypeVal))
  filter_upwards [eventually_ge_atTop (max 1 ⌈R + 1⌉₊)] with m hm z hz hzK
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmR : R + 1 ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm))
  obtain ⟨k, hk⟩ := exists_mem_piece (bridgeTrack m hm1) hz
  have h1 : side (brL m) (brR m) (((bridgeTrack m hm1).c k)⁻¹ • z) = 0 :=
    bridgeProd_smul_mem hm1 hz k
  obtain ⟨a, -, -⟩ := hb _ hk (by rw [zUnder_track]; exact ⟨_, hzK, rfl⟩)
  have h2 := (side_bounds (brL_lt_brR m).le h1.le).1
  have h3 := (abs_le.1 a).2
  have h4 := rad_bounds.2
  unfold brL at h2
  linarith

end LochNessFiniteQuotients.HalfPlane

end
