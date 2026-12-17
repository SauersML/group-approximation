/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Glue
public import LochNessFiniteQuotients.Covering.Sheet
public import LochNessFiniteQuotients.SurfaceGroup.FreeAction

/-!
# The surface without the point `(0, 0)` as a quotient of the half-plane

The letters of `SurfaceGroup/Moebius.lean` are the half turns around `j + i / 2` for `j ≠ 0`, a
parabolic map that fixes the cusp `0`, and its inverse. The products of an even number of letters
form `surfaceGroup`. Here we show that the half-plane modulo `surfaceGroup` is the surface
`w ^ 2 = sin (π z)` without the point `(0, 0)`.

`piece` is the part of the half-plane outside all half-discs of the letters. The map `lift` moves
the points over `[-1/2, 1/2]` up, so that the two small half circles over `[-1/2, 0]` and `[0, 1/2]`
go to the half circle over `[-1/2, 1/2]` without its top, and shifts by `1/2`. After it we apply the
folding map `base` of the surface with the point. `Covering/Glue.lean` extends the result to the
whole half-plane.

* `isQuotientCoveringMap_punctured`: the covering map, for the free action of `surfaceGroup`.
* `exists_lift_punctured`: homeomorphisms of the surface that fix the point lift to the half-plane.
* `exists_lift_commute_punctured`: if such a homeomorphism is isotopic to the identity by an isotopy
  that fixes the point, then it has a lift that commutes with `surfaceGroup`.
-/

@[expose] public section

set_option autoImplicit false

open Topology unitInterval
open scoped UpperHalfPlane

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

open PingPong

/-! ### The letters and their half circles -/

theorem continuous_side (x y : ℝ) : Continuous (side x y) := by
  have h1 : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
  have h2 : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
  change Continuous fun z : Plane => (z.1.1 - x) * (z.1.1 - y) + z.1.2 ^ 2
  exact ((h1.sub continuous_const).mul (h1.sub continuous_const)).add (h2.pow 2)

theorem side_letter (i : Letter) (z : Plane) :
    side i.lo i.hi (letterMap i z) < 0 ↔ 0 < side i.inv.lo i.inv.hi z := by
  cases i with
  | turn j h =>
    have h1 := side_halfTurn j z
    rw [side_comm (j + 1 / 2)] at h1
    exact h1
  | par =>
    have h1 := side_parabolic z
    rw [side_comm 0 (-1 / 2)] at h1
    exact h1
  | parInv =>
    have h1 := side_parabolic' z
    rw [side_comm 0 (-1 / 2)] at h1
    exact h1

theorem letterMap_inv_apply (i : Letter) (z : Plane) : letterMap i.inv (letterMap i z) = z := by
  have h1 : letterMap i.inv = (letterMap i)⁻¹ := letters.g_inv i
  rw [h1, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]

theorem side_letter' (i : Letter) (z : Plane) :
    0 < side i.lo i.hi (letterMap i z) ↔ side i.inv.lo i.inv.hi z < 0 := by
  have h1 := side_letter i.inv (letterMap i z)
  have h2 : i.inv.inv = i := letters.inv_inv i
  rw [letterMap_inv_apply, h2] at h1
  exact h1.symm

theorem side_letter_eq {i : Letter} {z : Plane} (h : side i.inv.lo i.inv.hi z = 0) :
    side i.lo i.hi (letterMap i z) = 0 := by
  apply le_antisymm
  · by_contra h1
    have h2 := (side_letter' i z).1 (not_le.1 h1)
    rw [h] at h2
    exact lt_irrefl _ h2
  · by_contra h1
    have h2 := (side_letter i z).1 (not_le.1 h1)
    rw [h] at h2
    exact lt_irrefl _ h2

/-- The number of a letter. The parabolic letters have the number `0`. -/
def cen : Letter → ℤ
  | .turn j _ => j
  | .par => 0
  | .parInv => 0

theorem isMob_halfTurn (j : ℝ) :
    IsMob (halfTurn j) (2 * j) (-2 * j ^ 2 - 1 / 2) 2 (-2 * j) := isMob_mob _

theorem isMob_parabolic : IsMob parabolic 1 0 (-4) 1 := isMob_mob _

theorem isMob_parabolic_inv : IsMob parabolic⁻¹ 1 0 4 1 :=
  (isMob_inv _ : IsMob parabolic⁻¹ _ _ _ _).congr rfl neg_zero (neg_neg 4) rfl

/-- How a letter changes the height. -/
theorem exists_height (i : Letter) (z : Plane) : ∃ κ : ℝ, 0 < κ ∧
    (letterMap i z).1.2 * (κ * side i.inv.lo i.inv.hi z + 1) = z.1.2 := by
  cases i with
  | turn j h =>
    refine ⟨4, by norm_num, ?_⟩
    have h1 := (isMob_halfTurn j).im z
    change (halfTurn j z).1.2 *
      (4 * ((z.1.1 - ((j : ℝ) - 1 / 2)) * (z.1.1 - (j + 1 / 2)) + z.1.2 ^ 2) + 1) = z.1.2
    linear_combination h1
  | par =>
    refine ⟨16, by norm_num, ?_⟩
    have h1 := isMob_parabolic.im z
    change (parabolic z).1.2 * (16 * ((z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2) + 1) = z.1.2
    linear_combination h1
  | parInv =>
    refine ⟨16, by norm_num, ?_⟩
    have h1 := isMob_parabolic_inv.im z
    change (parabolic⁻¹ z).1.2 * (16 * ((z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2) + 1) = z.1.2
    linear_combination h1

/-- On the half circle of its inverse a letter is the reflection in the vertical line over its
number. -/
theorem letter_reflect {i : Letter} {z : Plane} (h : side i.inv.lo i.inv.hi z = 0) :
    (letterMap i z).1.1 = 2 * cen i - z.1.1 ∧ (letterMap i z).1.2 = z.1.2 := by
  constructor
  · cases i with
    | turn j hj =>
      have h1 := (isMob_halfTurn j).re z
      change (z.1.1 - ((j : ℝ) - 1 / 2)) * (z.1.1 - (j + 1 / 2)) + z.1.2 ^ 2 = 0 at h
      change (halfTurn j z).1.1 = 2 * (j : ℝ) - z.1.1
      have hM : (2 * z.1.1 + -2 * (j : ℝ)) ^ 2 + (2 * z.1.2) ^ 2 = 1 := by linear_combination 4 * h
      rw [hM, mul_one] at h1
      linear_combination h1 + 4 * (j : ℝ) * h
    | par =>
      have h1 := isMob_parabolic.re z
      change (z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2 = 0 at h
      change (parabolic z).1.1 = 2 * ((0 : ℤ) : ℝ) - z.1.1
      have hM : (-4 * z.1.1 + 1) ^ 2 + (-4 * z.1.2) ^ 2 = 1 := by linear_combination 16 * h
      rw [hM, mul_one] at h1
      rw [Int.cast_zero]
      linear_combination h1 - 4 * h
    | parInv =>
      have h1 := isMob_parabolic_inv.re z
      change (z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2 = 0 at h
      change (parabolic⁻¹ z).1.1 = 2 * ((0 : ℤ) : ℝ) - z.1.1
      have hM : (4 * z.1.1 + 1) ^ 2 + (4 * z.1.2) ^ 2 = 1 := by linear_combination 16 * h
      rw [hM, mul_one] at h1
      rw [Int.cast_zero]
      linear_combination h1 + 4 * h
  · obtain ⟨κ, -, h1⟩ := exists_height i z
    rwa [h, mul_zero, zero_add, mul_one] at h1

/-! ### The piece outside all half-discs -/

/-- The part of the half-plane outside the open half-discs of all letters. -/
def piece : Set Plane := {z | ∀ i : Letter, 0 ≤ side i.lo i.hi z}

theorem isClosed_piece : IsClosed piece := by
  have h1 : piece = ⋂ i : Letter, {z | 0 ≤ side i.lo i.hi z} := by
    ext z
    simp only [piece, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h1]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_side _ _)

/-- Ping-pong: a reduced word carries `piece` into the half-disc of its first letter, and into its
interior if the word has more than one letter. -/
theorem redLen_side {i : Letter} {m : ℕ} {γ : Plane ≃ₜ Plane} (h : RedLen letters i m γ) :
    (∀ d ∈ piece, side i.lo i.hi (γ d) ≤ 0) ∧
      ((m = 1 ∧ γ = letterMap i) ∨ ∀ d ∈ piece, side i.lo i.hi (γ d) < 0) := by
  induction h with
  | one i =>
    refine ⟨fun d hd => not_lt.1 fun h1 => ?_, Or.inl ⟨rfl, rfl⟩⟩
    exact absurd ((side_letter' i d).1 h1) (not_lt.2 (hd _))
  | cons i j n γ _ hij ih =>
    have h1 : ∀ d ∈ piece, side i.lo i.hi (letterMap i (γ d)) < 0 := fun d hd =>
      (side_letter i (γ d)).2 (not_le.1 fun h2 => hij (letter_eq_of_mem (ih.1 d hd) h2))
    exact ⟨fun d hd => (h1 d hd).le, Or.inr h1⟩

/-- A word that carries a point of `piece` to a point of `piece` acts on it like `1`, and then the
number of letters is even, or like one letter `i`, and then the point lies on the half circle of
`i.inv` and the number is odd. -/
theorem word_cases {n : ℕ} {γ : Plane ≃ₜ Plane} (h : Word letters n γ) {d d' : Plane}
    (hd : d ∈ piece) (hd' : d' ∈ piece) (e : γ d = d') :
    (d' = d ∧ Even n) ∨
      ∃ i : Letter, side i.inv.lo i.inv.hi d = 0 ∧ d' = letterMap i d ∧ ¬Even n := by
  rcases h.red with ⟨h1, hn⟩ | ⟨i, m, hm, hn⟩
  · left
    rw [h1, Homeomorph.one_apply] at e
    exact ⟨e.symm, hn⟩
  · right
    obtain ⟨h1, h2⟩ := redLen_side hm
    rcases h2 with ⟨h2, h3⟩ | h2
    · rw [h3] at e h1
      have h4 : side i.lo i.hi (letterMap i d) = 0 :=
        le_antisymm (h1 d hd) (by rw [e]; exact hd' i)
      have h5 : side i.inv.lo i.inv.hi d ≤ 0 := by
        by_contra h6
        have h7 := (side_letter i d).2 (not_le.1 h6)
        rw [h4] at h7
        exact lt_irrefl _ h7
      refine ⟨i, le_antisymm h5 (hd _), e.symm, fun h6 => ?_⟩
      obtain ⟨r, hr⟩ := hn
      obtain ⟨s, hs⟩ := h6
      omega
    · have h3 := h2 d hd
      rw [e] at h3
      exact absurd (hd' i) (not_le.2 h3)

/-! ### Every point is the image of a point of `piece` -/

/-- The shift by `1 / 2` into Mathlib's upper half-plane. -/
def shift' (z : Plane) : ℍ := ⟨⟨z.1.1 + 1 / 2, z.1.2⟩, z.2⟩

theorem shift'_re (z : Plane) : (shift' z).re = z.1.1 + 1 / 2 := rfl

theorem shift'_im (z : Plane) : (shift' z).im = z.1.2 := rfl

theorem normSq_row (c d : ℤ) (z : Plane) : Complex.normSq ((c : ℂ) * (shift' z : ℂ) + d) =
    (c * z.1.1 + (d + c / 2)) ^ 2 + (c * z.1.2) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, shift'_re, shift'_im]
  ring

/-- Some word carries `z` into `piece`: take a word that makes the height maximal. -/
theorem exists_word_mem_piece (z : Plane) :
    ∃ n, ∃ γ : Plane ≃ₜ Plane, Word letters n γ ∧ γ z ∈ piece := by
  let A : Set (Fin 2 → ℤ) := {q | ∃ n, ∃ γ : Plane ≃ₜ Plane, ∃ a b : ℤ, Word letters n γ ∧
    IsMob γ (a - q 0 / 2) (b + (a - q 1) / 2 - q 0 / 4) (q 0) (q 1 + q 0 / 2)}
  have hA : ∀ {n : ℕ} {γ : Plane ≃ₜ Plane}, Word letters n γ → ∃ q ∈ A,
      (γ z).1.2 * Complex.normSq ((q 0 : ℂ) * (shift' z : ℂ) + q 1) = z.1.2 := by
    intro n γ h
    obtain ⟨a, b, c, d, hm⟩ := isIntegral_of_word h
    refine ⟨![c, d], ⟨n, γ, a, b, h, hm⟩, ?_⟩
    change (γ z).1.2 * Complex.normSq ((c : ℂ) * (shift' z : ℂ) + d) = z.1.2
    rw [normSq_row]
    exact hm.im z
  obtain ⟨q₁, hq₁, -⟩ := hA Word.nil
  obtain ⟨q, ⟨n, γ, a, b, hγ, hm⟩, hq⟩ := Filter.Tendsto.exists_within_forall_le ⟨q₁, hq₁⟩
    (ModularGroup.tendsto_normSq_coprime_pair (shift' z))
  have h1 : (γ z).1.2 * Complex.normSq ((q 0 : ℂ) * (shift' z : ℂ) + q 1) = z.1.2 := by
    rw [normSq_row]
    exact hm.im z
  have hmax : ∀ {n' : ℕ} {γ' : Plane ≃ₜ Plane}, Word letters n' γ' → (γ' z).1.2 ≤ (γ z).1.2 := by
    intro n' γ' h
    obtain ⟨q', hq', h2⟩ := hA h
    have h3 : Complex.normSq ((q 0 : ℂ) * (shift' z : ℂ) + q 1) ≤
        Complex.normSq ((q' 0 : ℂ) * (shift' z : ℂ) + q' 1) := hq q' hq'
    have h4 : 0 < Complex.normSq ((q' 0 : ℂ) * (shift' z : ℂ) + q' 1) := by
      by_contra h5
      have h6 := mul_nonpos_of_nonneg_of_nonpos (γ' z).2.le (not_lt.1 h5)
      rw [h2] at h6
      exact absurd z.2 (not_lt.2 h6)
    by_contra h5
    have h6 := mul_lt_mul_of_pos_right (not_le.1 h5) h4
    have h7 := mul_le_mul_of_nonneg_left h3 (γ z).2.le
    linarith
  refine ⟨n, γ, hγ, fun i => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : Letter, l.inv = i := ⟨i.inv, letters.inv_inv i⟩
  obtain ⟨κ, hκ, h2⟩ := exists_height l (γ z)
  have h3' := hmax (Word.cons l n γ hγ)
  have h3 : (letterMap l (γ z)).1.2 ≤ (γ z).1.2 := h3'
  by_contra h4
  have h5 := mul_neg_of_pos_of_neg (letterMap l (γ z)).2
    (mul_neg_of_pos_of_neg hκ (not_le.1 h4))
  rw [mul_add, mul_one] at h2
  linarith

/-! ### Neighbourhoods -/

theorem continuous_shift' : Continuous shift' := by
  have h1 : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
  have h2 : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have h : UpperHalfPlane.coe ∘ shift' =
      fun z : Plane => ((z.1.1 + 1 / 2 : ℝ) : ℂ) + (z.1.2 : ℂ) * Complex.I :=
    funext fun z => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp (h1.add continuous_const)).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

theorem nsq_shift' (n : ℤ) (z : Plane) : nsq n (shift' z) = (z.1.1 - n) ^ 2 + z.1.2 ^ 2 := by
  rw [nsq, shift'_re, shift'_im]
  ring

/-- Near every point at most one half-disc is close. -/
theorem exists_letter_near (d : Plane) :
    ∃ i : Letter, ∀ᶠ z in 𝓝 d, ∀ k : Letter, k ≠ i → 0 < side k.lo k.hi z := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊(shift' d).re⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ (shift' d).re := hn ▸ Int.floor_le (shift' d).re
  have a2 : (shift' d).re < n + 1 := hn ▸ Int.lt_floor_add_one (shift' d).re
  have e : ∀ᶠ z in 𝓝 d, ∀ k : ℤ, k ≠ n → 1 / 4 < nsq k (shift' z) :=
    (continuous_shift'.tendsto d).eventually (eventually_lt_nsq a1 a2)
  have ht : ∀ (z : Plane) (j : ℤ) (hj : j ≠ 0), 1 / 4 < nsq j (shift' z) →
      0 < side (Letter.turn j hj).lo (Letter.turn j hj).hi z := by
    intro z j hj h1
    rw [nsq_shift'] at h1
    change 0 < (z.1.1 - ((j : ℝ) - 1 / 2)) * (z.1.1 - (j + 1 / 2)) + z.1.2 ^ 2
    linarith
  by_cases h0 : n = 0
  · subst h0
    by_cases h1 : 0 < side Letter.par.lo Letter.par.hi d
    · refine ⟨.parInv, ?_⟩
      filter_upwards [e, ((continuous_side _ _).tendsto d).eventually_const_lt h1] with z h2 h3 k hk
      cases k with
      | turn j hj => exact ht z j hj (h2 j hj)
      | par => exact h3
      | parInv => exact absurd rfl hk
    · have h2 : 0 < side Letter.parInv.lo Letter.parInv.hi d := by
        by_contra h3
        have h4 := letter_eq_of_mem (i := .par) (j := .parInv) (not_lt.1 h1) (not_lt.1 h3)
        cases h4
      refine ⟨.par, ?_⟩
      filter_upwards [e, ((continuous_side _ _).tendsto d).eventually_const_lt h2] with z h3 h4 k hk
      cases k with
      | turn j hj => exact ht z j hj (h3 j hj)
      | par => exact absurd rfl hk
      | parInv => exact h4
  · refine ⟨.turn n h0, ?_⟩
    filter_upwards [e] with z h1 k hk
    have h2 := h1 0 (Ne.symm h0)
    have hv : 0 < z.1.2 ^ 2 := pow_pos z.2 2
    rw [nsq_shift', Int.cast_zero, sub_zero] at h2
    cases k with
    | turn j hj =>
      refine ht z j hj (h1 j fun h3 => hk ?_)
      subst h3
      rfl
    | par =>
      change 0 < (z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2
      rcases le_total (-(1 / 2)) z.1.1 with h3 | h3
      · linarith
      · nlinarith [mul_nonneg (by linarith : 0 ≤ -(1 / 2) - z.1.1) (by linarith : 0 ≤ -z.1.1)]
    | parInv =>
      change 0 < (z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2
      rcases le_total z.1.1 (1 / 2) with h3 | h3
      · linarith
      · nlinarith [mul_nonneg (by linarith : 0 ≤ z.1.1 - 1 / 2) (by linarith : 0 ≤ z.1.1)]

/-- A point of `piece` has a neighbourhood that is covered by `piece` and one of its images. -/
theorem piece_union_mem_nhds {d : Plane} (hd : d ∈ piece) :
    piece ∈ 𝓝 d ∨ ∃ l : Letter, piece ∪ letterMap l ⁻¹' piece ∈ 𝓝 d := by
  obtain ⟨i, hi⟩ := exists_letter_near d
  obtain ⟨l, rfl⟩ : ∃ l : Letter, l.inv = i := ⟨i.inv, letters.inv_inv i⟩
  rcases (hd l.inv).lt_or_eq with h | h
  · left
    filter_upwards [hi, ((continuous_side _ _).tendsto d).eventually_const_lt h] with z h1 h2
    intro k
    by_cases hk : k = l.inv
    · rw [hk]
      exact h2.le
    · exact (h1 k hk).le
  · right
    refine ⟨l, ?_⟩
    obtain ⟨i', hi'⟩ := exists_letter_near (letterMap l d)
    have h1 : i' = l := by
      by_contra hne
      have h2 := hi'.self_of_nhds l (Ne.symm hne)
      rw [side_letter_eq h.symm] at h2
      exact lt_irrefl _ h2
    subst h1
    filter_upwards [hi, ((letterMap i').continuous.tendsto d).eventually hi'] with z h2 h3
    by_cases hz : 0 ≤ side i'.inv.lo i'.inv.hi z
    · left
      intro k
      by_cases hk : k = i'.inv
      · rw [hk]
        exact hz
      · exact (h2 k hk).le
    · right
      intro k
      by_cases hk : k = i'
      · rw [hk]
        exact ((side_letter' i' z).2 (not_le.1 hz)).le
      · exact (h3 k hk).le

/-! ### Moving the two small half circles up to the large one -/

/-- What is added to the square of the height. -/
def extra (u : ℝ) : ℝ := max 0 ((1 - 2 * |u|) / 4)

theorem extra_nonneg (u : ℝ) : 0 ≤ extra u := le_max_left _ _

theorem extra_ge (u : ℝ) : (1 - 2 * |u|) / 4 ≤ extra u := le_max_right _ _

theorem extra_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : extra u = 0 := max_eq_left (by linarith)

theorem extra_of_ge {u : ℝ} (h : |u| ≤ 1 / 2) : extra u = (1 - 2 * |u|) / 4 :=
  max_eq_right (by linarith)

theorem extra_neg (u : ℝ) : extra (-u) = extra u := by rw [extra, extra, abs_neg]

theorem continuous_extra : Continuous extra := by
  change Continuous fun u : ℝ => max 0 ((1 - 2 * |u|) / 4)
  exact continuous_const.max
    ((continuous_const.sub (continuous_const.mul continuous_abs)).div_const 4)

/-- The map that carries `piece` into `Dom`, defined on the whole half-plane. -/
def lift (z : Plane) : ℍ :=
  ⟨⟨z.1.1 + 1 / 2, √(z.1.2 ^ 2 + extra z.1.1)⟩,
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos z.2 2) (extra_nonneg _))⟩

theorem lift_re (z : Plane) : (lift z).re = z.1.1 + 1 / 2 := rfl

theorem lift_im (z : Plane) : (lift z).im = √(z.1.2 ^ 2 + extra z.1.1) := rfl

theorem lift_im_sq (z : Plane) : (lift z).im ^ 2 = z.1.2 ^ 2 + extra z.1.1 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (extra_nonneg _))

theorem nsq_lift (n : ℤ) (z : Plane) :
    nsq n (lift z) = (z.1.1 - n) ^ 2 + z.1.2 ^ 2 + extra z.1.1 := by
  rw [nsq, lift_im_sq, lift_re]
  ring

theorem continuous_lift : Continuous lift := by
  have h1 : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
  have h2 : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have h : UpperHalfPlane.coe ∘ lift = fun z : Plane => ((z.1.1 + 1 / 2 : ℝ) : ℂ) +
      ((√(z.1.2 ^ 2 + extra z.1.1) : ℝ) : ℂ) * Complex.I :=
    funext fun z => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp (h1.add continuous_const)).add
    ((Complex.continuous_ofReal.comp
      ((h2.pow 2).add (continuous_extra.comp h1)).sqrt).mul continuous_const)

theorem lift_injective : Function.Injective lift := by
  intro z z' h
  have h1 : z.1.1 = z'.1.1 := by
    have h2 := congrArg UpperHalfPlane.re h
    rw [lift_re, lift_re] at h2
    linarith
  have h2 : z.1.2 ^ 2 = z'.1.2 ^ 2 := by
    have h3 := congrArg (fun w : ℍ => w.im ^ 2) h
    simp only [lift_im_sq] at h3
    rw [h1] at h3
    linarith
  have h3 := (sq_eq_sq_iff_abs_eq_abs _ _).mp h2
  rw [abs_of_pos z.2, abs_of_pos z'.2] at h3
  exact Subtype.ext (Prod.ext h1 h3)

theorem half_le_abs {j : ℤ} (hj : j ≠ 0) {u : ℝ} (h1 : (j : ℝ) - 1 / 2 < u) (h2 : u < j + 1 / 2) :
    1 / 2 ≤ |u| := by
  rw [le_abs]
  rcases lt_or_gt_of_ne hj with h | h
  · right
    have h3 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    linarith
  · left
    have h3 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    linarith

/-- `lift` carries the points of `piece` to points of `Dom`. The converse is `mem_piece_of_lift`. -/
theorem lift_mem_dom {z : Plane} (hz : z ∈ piece) : lift z ∈ Dom := by
  intro n
  rw [nsq_lift]
  by_cases hn : n = 0
  · subst hn
    have h1 := extra_ge z.1.1
    have h2 : 0 ≤ (z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2 := hz .par
    have h3 : 0 ≤ (z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2 := hz .parInv
    rw [Int.cast_zero, sub_zero]
    rcases abs_cases z.1.1 with ⟨h4, -⟩ | ⟨h4, -⟩
    · rw [h4] at h1
      linarith
    · rw [h4] at h1
      linarith
  · have h1 : 0 ≤ (z.1.1 - ((n : ℝ) - 1 / 2)) * (z.1.1 - (n + 1 / 2)) + z.1.2 ^ 2 := hz (.turn n hn)
    have h2 := extra_nonneg z.1.1
    linarith

theorem mem_piece_of_lift {z : Plane} (hz : lift z ∈ Dom) : z ∈ piece := by
  have hv := sq_nonneg z.1.2
  have h0 := hz 0
  rw [nsq_lift, Int.cast_zero, sub_zero] at h0
  intro i
  cases i with
  | turn n hn =>
    change 0 ≤ (z.1.1 - ((n : ℝ) - 1 / 2)) * (z.1.1 - (n + 1 / 2)) + z.1.2 ^ 2
    rcases le_total (1 / 2) |z.1.1| with h | h
    · have h1 := hz n
      rw [nsq_lift, extra_of_le h] at h1
      linarith
    · by_contra h1
      have h2 : side (Letter.turn n hn).lo (Letter.turn n hn).hi z ≤ 0 := (not_le.1 h1).le
      obtain ⟨h3, h4⟩ := side_bounds (Letter.turn n hn).lo_le_hi h2
      have h5 : |z.1.1| = 1 / 2 := le_antisymm h (half_le_abs hn h3 h4)
      have h6 := hz n
      rw [nsq_lift, extra_of_le h5.ge] at h6
      exact h1 (by linarith)
  | par =>
    change 0 ≤ (z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2
    rcases le_total (1 / 2) |z.1.1| with h | h
    · rcases abs_cases z.1.1 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at h <;> nlinarith
    · rw [extra_of_ge h] at h0
      have := neg_abs_le z.1.1
      linarith
  | parInv =>
    change 0 ≤ (z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2
    rcases le_total (1 / 2) |z.1.1| with h | h
    · rcases abs_cases z.1.1 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at h <;> nlinarith
    · rw [extra_of_ge h] at h0
      have := le_abs_self z.1.1
      linarith

/-- On the half circle of its inverse a letter becomes, after `lift`, the half turn with the same
number. -/
theorem lift_letter {i : Letter} {z : Plane} (h : side i.inv.lo i.inv.hi z = 0) :
    nsq (cen i) (lift z) = 1 / 4 ∧ lift (letterMap i z) = turn (cen i) • lift z := by
  obtain ⟨b1, b2⟩ := side_bounds i.inv.lo_le_hi h.le
  have key : nsq (cen i) (lift z) = 1 / 4 ∧ extra (2 * cen i - z.1.1) = extra z.1.1 := by
    rw [nsq_lift]
    cases i with
    | turn j hj =>
      change (z.1.1 - ((j : ℝ) - 1 / 2)) * (z.1.1 - (j + 1 / 2)) + z.1.2 ^ 2 = 0 at h
      change (j : ℝ) - 1 / 2 < z.1.1 at b1
      change z.1.1 < (j : ℝ) + 1 / 2 at b2
      change (z.1.1 - (j : ℝ)) ^ 2 + z.1.2 ^ 2 + extra z.1.1 = 1 / 4 ∧
        extra (2 * (j : ℝ) - z.1.1) = extra z.1.1
      rw [extra_of_le (half_le_abs hj b1 b2),
        extra_of_le (half_le_abs hj (u := 2 * (j : ℝ) - z.1.1) (by linarith) (by linarith))]
      exact ⟨by linarith, rfl⟩
    | par =>
      change (z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2 = 0 at h
      change (0 : ℝ) < z.1.1 at b1
      change z.1.1 < 1 / 2 at b2
      change (z.1.1 - ((0 : ℤ) : ℝ)) ^ 2 + z.1.2 ^ 2 + extra z.1.1 = 1 / 4 ∧
        extra (2 * ((0 : ℤ) : ℝ) - z.1.1) = extra z.1.1
      rw [Int.cast_zero, mul_zero, zero_sub, extra_neg]
      have h1 : |z.1.1| = z.1.1 := abs_of_pos b1
      rw [extra_of_ge (u := z.1.1) (by rw [h1]; exact b2.le), h1]
      exact ⟨by linarith, rfl⟩
    | parInv =>
      change (z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2 = 0 at h
      change -1 / 2 < z.1.1 at b1
      change z.1.1 < (0 : ℝ) at b2
      change (z.1.1 - ((0 : ℤ) : ℝ)) ^ 2 + z.1.2 ^ 2 + extra z.1.1 = 1 / 4 ∧
        extra (2 * ((0 : ℤ) : ℝ) - z.1.1) = extra z.1.1
      rw [Int.cast_zero, mul_zero, zero_sub, extra_neg]
      have h1 : |z.1.1| = -z.1.1 := abs_of_neg b2
      rw [extra_of_ge (u := z.1.1) (by rw [h1]; linarith), h1]
      exact ⟨by linarith, rfl⟩
  obtain ⟨k1, k2⟩ := key
  obtain ⟨r1, r2⟩ := letter_reflect h
  obtain ⟨t1, t2⟩ := turn_of_nsq_eq k1
  refine ⟨k1, UpperHalfPlane.ext_re_im ?_ ?_⟩
  · rw [t1, lift_re, lift_re, r1]
    ring
  · rw [t2, lift_im, lift_im, r1, r2, k2]

/-- A point of `piece` that goes to the `n`-th half circle lies on a half circle of a letter with
the number `n`. -/
theorem exists_letter_of_nsq {z : Plane} (hz : z ∈ piece) {n : ℤ} (h : nsq n (lift z) = 1 / 4) :
    ∃ i : Letter, side i.inv.lo i.inv.hi z = 0 ∧ cen i = n := by
  rw [nsq_lift] at h
  by_cases hn : n = 0
  · subst hn
    have h1 := extra_ge z.1.1
    rw [Int.cast_zero, sub_zero] at h
    rcases abs_cases z.1.1 with ⟨h4, -⟩ | ⟨h4, -⟩
    · refine ⟨.par, le_antisymm ?_ (hz _), rfl⟩
      change (z.1.1 - 0) * (z.1.1 - 1 / 2) + z.1.2 ^ 2 ≤ 0
      rw [h4] at h1
      linarith
    · refine ⟨.parInv, le_antisymm ?_ (hz _), rfl⟩
      change (z.1.1 - -1 / 2) * (z.1.1 - 0) + z.1.2 ^ 2 ≤ 0
      rw [h4] at h1
      linarith
  · refine ⟨.turn n hn, le_antisymm ?_ (hz _), rfl⟩
    have h2 := extra_nonneg z.1.1
    change (z.1.1 - ((n : ℝ) - 1 / 2)) * (z.1.1 - (n + 1 / 2)) + z.1.2 ^ 2 ≤ 0
    linarith

/-! ### The surface without the point -/

/-- The surface without the point `(0, 0)`. -/
abbrev PuncturedSurface : Type := {x : Surface // x ≠ basePoint}

theorem swap_basePoint : swap basePoint = basePoint := Subtype.ext (Prod.ext rfl neg_zero)

/-- The exchange of the sheets as a homeomorphism. -/
def swapHomeo : Surface ≃ₜ Surface where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

/-- A homeomorphism that fixes the point, on the surface without the point. -/
def punctured (h : Surface ≃ₜ Surface) (hp : h basePoint = basePoint) :
    PuncturedSurface ≃ₜ PuncturedSurface :=
  h.subtype fun _ => not_congr
    ⟨fun e => (congrArg h e).trans hp, fun e => h.injective (e.trans hp.symm)⟩

/-- The exchange of the sheets on the surface without the point. -/
def sw : PuncturedSurface ≃ₜ PuncturedSurface := punctured swapHomeo swap_basePoint

theorem sw_mul_sw : sw * sw = 1 := Homeomorph.ext fun x => Subtype.ext (swap_swap x.1)

theorem sw_pow_even {n : ℕ} (h : Even n) : sw ^ n = 1 := by
  obtain ⟨r, rfl⟩ := h
  rw [pow_add, ← (Commute.refl sw).mul_pow, sw_mul_sw, one_pow]

theorem sw_pow_odd {n : ℕ} (h : ¬Even n) : sw ^ n = sw := by
  obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 h
  rw [pow_succ, sw_pow_even (even_two_mul r), one_mul]

theorem sw_ne_one : sw ≠ 1 := by
  intro h
  have h1 : (1 : ℂ) ^ 2 = Complex.sin (Real.pi * (1 / 2)) := by
    rw [mul_one_div, Complex.sin_pi_div_two, one_pow]
  let x : Surface := ⟨(1 / 2, 1), h1⟩
  have hx : x ≠ basePoint := by
    intro e
    have h2 : (1 : ℂ) = 0 := congrArg (fun q : Surface => q.1.2) e
    exact one_ne_zero h2
  have h3 : (sw ⟨x, hx⟩).1.1.2 = (1 : ℂ) := by
    rw [h]
    rfl
  have h4 : (-1 : ℂ) = 1 := h3
  norm_num at h4

/-- The pairs of a word and the power of `sw` with the same number of letters. -/
def pairs : Subgroup ((Plane ≃ₜ Plane) × (PuncturedSurface ≃ₜ PuncturedSurface)) where
  carrier := {q | ∃ n, Word letters n q.1 ∧ q.2 = sw ^ n}
  one_mem' := ⟨0, Word.nil, (pow_zero sw).symm⟩
  mul_mem' := by
    rintro q r ⟨m, hm, hm'⟩ ⟨n, hn, hn'⟩
    exact ⟨m + n, hm.mul hn, by rw [Prod.snd_mul, hm', hn', pow_add]⟩
  inv_mem' := by
    rintro q ⟨n, hn, hn'⟩
    refine ⟨n, hn.inv, ?_⟩
    rw [Prod.snd_inv, hn']
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← (Commute.refl sw).mul_pow, sw_mul_sw, one_pow]

/-- The action of the pairs on the half-plane. -/
def onPlane : pairs →* (Plane ≃ₜ Plane) := (MonoidHom.fst _ _).comp pairs.subtype

/-- The action of the pairs on the surface without the point. -/
def onSurface : pairs →* (PuncturedSurface ≃ₜ PuncturedSurface) :=
  (MonoidHom.snd _ _).comp pairs.subtype

/-- The pair of a word. -/
def pairOf {n : ℕ} {γ : Plane ≃ₜ Plane} (h : Word letters n γ) : pairs := ⟨(γ, sw ^ n), n, h, rfl⟩

theorem onSurface_letter (i : Letter) : onSurface (pairOf (word_letter letters i)) = sw :=
  pow_one sw

/-! ### The map on `piece` -/

/-- A point of `piece`, moved to `Dom`. -/
def toDom (d : piece) : Dom := ⟨lift d.1, lift_mem_dom d.2⟩

/-- Only the top of the half circle with the number `0` goes to the point. -/
theorem of_base_eq_basePoint {z : Dom} (h : base z = basePoint) :
    z.1.re = 1 / 2 ∧ z.1.im ^ 2 = 1 / 4 := by
  have hZ : foldZ z.1 = 0 := congrArg (fun x : Surface => x.1.1) h
  have hW : rootW z.1 = 0 := congrArg (fun x : Surface => x.1.2) h
  obtain ⟨n, h1, h2⟩ := exists_of_rootW_eq_zero z.2 hW
  have h3 := (turn_of_nsq_eq h1).1
  have h4 := foldRe_of_nsq_eq h1
  have h5 : foldRe z.1 - 1 / 2 = 0 := congrArg Complex.re hZ
  rw [h2] at h3
  have h6 : (n : ℝ) = 0 := by linarith
  have h7 : z.1.re = 1 / 2 := by linarith
  refine ⟨h7, ?_⟩
  rw [nsq, h6, h7] at h1
  linarith

theorem base_eq_basePoint {z : Dom} (h1 : z.1.re = 1 / 2) (h2 : z.1.im = 1 / 2) :
    base z = basePoint := by
  have h3 : nsq 0 z.1 = 1 / 4 := by
    rw [nsq, h1, h2, Int.cast_zero]
    norm_num
  have h4 : foldZ z.1 = 0 := by
    apply Complex.ext
    · change foldRe z.1 - 1 / 2 = 0
      rw [foldRe_of_nsq_eq h3, Int.cast_zero]
      ring
    · change foldIm z.1 = 0
      rw [foldIm, h2]
      norm_num
  have h5 : rootW z.1 = 0 := by
    have h6 := rootW_sq z.2
    rw [h4, mul_zero, Complex.sin_zero] at h6
    exact (pow_eq_zero_iff two_ne_zero).1 h6
  exact Subtype.ext (Prod.ext h4 h5)

theorem base_toDom_ne (d : piece) : base (toDom d) ≠ basePoint := by
  intro h
  obtain ⟨h1, h2⟩ := of_base_eq_basePoint h
  have h3 : (lift d.1).re = 1 / 2 := h1
  have h4 : (lift d.1).im ^ 2 = 1 / 4 := h2
  rw [lift_re] at h3
  have h5 : d.1.1.1 = 0 := by linarith
  have h6 := extra_ge d.1.1.1
  have hv : 0 < d.1.1.2 ^ 2 := pow_pos d.1.2 2
  rw [lift_im_sq] at h4
  rw [h5, abs_zero] at h6
  rw [h5] at h4
  linarith

/-- The map from `piece` to the surface without the point. -/
def pieceMap (d : piece) : PuncturedSurface := ⟨base (toDom d), base_toDom_ne d⟩

theorem continuous_pieceMap : Continuous pieceMap :=
  (continuous_base.comp ((continuous_lift.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _

theorem pieceMap_letter {i : Letter} {d d' : piece} (h : side i.inv.lo i.inv.hi d.1 = 0)
    (h' : d'.1 = letterMap i d.1) : pieceMap d' = sw (pieceMap d) := by
  obtain ⟨h1, h2⟩ := lift_letter h
  have h3 : lift d'.1 = turn (cen i) • lift d.1 := (congrArg lift h').trans h2
  exact Subtype.ext (base_turn (d := toDom d) (d' := toDom d') h1 h3)

/-- `piece` and `pieceMap` satisfy the conditions of `Covering/Glue.lean`. -/
theorem isPiece : Piece onPlane onSurface piece pieceMap where
  isClosed := isClosed_piece
  continuous := continuous_pieceMap
  exists_mem z := by
    obtain ⟨n, γ, h, hz⟩ := exists_word_mem_piece z
    exact ⟨pairOf h, hz⟩
  compat := by
    rintro ⟨⟨γ, s⟩, n, hw, hs⟩ d d' e
    change s = sw ^ n at hs
    change pieceMap d' = s (pieceMap d)
    rcases word_cases hw d.2 d'.2 e with ⟨h1, hn⟩ | ⟨i, h1, h2, hn⟩
    · rw [hs, sw_pow_even hn, Homeomorph.one_apply]
      exact congrArg pieceMap (Subtype.ext h1)
    · rw [hs, sw_pow_odd hn]
      exact pieceMap_letter h1 h2
  nhds d hd := by
    rcases piece_union_mem_nhds hd with h | ⟨l, h⟩
    · exact ⟨1, Filter.mem_of_superset h Set.subset_union_left⟩
    · exact ⟨pairOf (word_letter letters l), h⟩

/-- If two points of `piece` have the same image up to the exchange of the sheets, then some pair
carries one to the other. -/
theorem exists_pair_of_foldZ {d d' : piece} (h : foldZ (lift d.1) = foldZ (lift d'.1)) :
    ∃ k : pairs, onPlane k d.1 = d'.1 ∧ (onSurface k = 1 ∨ onSurface k = sw) := by
  rcases foldZ_inj (lift_mem_dom d.2) (lift_mem_dom d'.2) h with h1 | ⟨n, h1, h2⟩
  · refine ⟨1, ?_, Or.inl (map_one _)⟩
    rw [map_one, Homeomorph.one_apply]
    exact (lift_injective h1).symm
  · obtain ⟨i, h3, rfl⟩ := exists_letter_of_nsq d.2 h1
    refine ⟨pairOf (word_letter letters i), ?_, Or.inr (onSurface_letter i)⟩
    refine lift_injective (Eq.trans ?_ h2.symm)
    exact (lift_letter h3).2

/-- A point of `piece` over a branch point is fixed by a letter. -/
theorem exists_letter_fixed {d : piece} (h : sw (pieceMap d) = pieceMap d) :
    ∃ i : Letter, letterMap i d.1 = d.1 := by
  have h1 : -rootW (lift d.1) = rootW (lift d.1) :=
    congrArg (fun x : PuncturedSurface => x.1.1.2) h
  obtain ⟨n, h2, h3⟩ := exists_of_rootW_eq_zero (lift_mem_dom d.2) (self_eq_neg.mp h1.symm)
  obtain ⟨i, h4, rfl⟩ := exists_letter_of_nsq d.2 h2
  exact ⟨i, lift_injective ((lift_letter h4).2.trans h3)⟩

theorem onSurface_cases (g : pairs) : onSurface g = 1 ∨ onSurface g = sw := by
  obtain ⟨⟨γ, s⟩, n, hw, hs⟩ := g
  change s = sw ^ n at hs
  change s = 1 ∨ s = sw
  by_cases hn : Even n
  · exact Or.inl (hs.trans (sw_pow_even hn))
  · exact Or.inr (hs.trans (sw_pow_odd hn))

theorem pieceMap_fibre (g : pairs) (d d' : piece) (h : pieceMap d' = onSurface g (pieceMap d)) :
    ∃ k, onPlane k d.1 = d'.1 ∧ onSurface k = onSurface g := by
  have hZ : foldZ (lift d.1) = foldZ (lift d'.1) := by
    have h1 := congrArg (fun x : PuncturedSurface => x.1.1.1) h
    rcases onSurface_cases g with h2 | h2
    · rw [h2] at h1
      exact h1.symm
    · rw [h2] at h1
      exact h1.symm
  obtain ⟨k, hk, hk'⟩ := exists_pair_of_foldZ hZ
  by_cases he : onSurface k = onSurface g
  · exact ⟨k, hk, he⟩
  · -- the parity is wrong, so `d` lies over a branch point
    have h1 : pieceMap d' = onSurface k (pieceMap d) := isPiece.compat k d d' hk
    have h2 : sw (pieceMap d) = pieceMap d := by
      rcases onSurface_cases g with h3 | h3 <;> rcases hk' with h4 | h4
      · exact absurd (h4.trans h3.symm) he
      · rw [h4] at h1
        rw [h3, Homeomorph.one_apply] at h
        exact h1.symm.trans h
      · rw [h4, Homeomorph.one_apply] at h1
        rw [h3] at h
        exact h.symm.trans h1
      · exact absurd (h4.trans h3.symm) he
    obtain ⟨i, hi⟩ := exists_letter_fixed h2
    refine ⟨k * pairOf (word_letter letters i), ?_, ?_⟩
    · rw [map_mul_apply]
      change onPlane k (letterMap i d.1) = d'.1
      rw [hi, hk]
    · rw [map_mul, onSurface_letter]
      rcases onSurface_cases g with h3 | h3 <;> rcases hk' with h4 | h4
      · exact absurd (h4.trans h3.symm) he
      · rw [h3, h4, sw_mul_sw]
      · rw [h3, h4, one_mul]
      · exact absurd (h4.trans h3.symm) he

/-! ### The image of `piece`, and compact sets -/

/-- The inverse of `lift`, in coordinates. -/
def unlift (z : ℍ) : ℝ × ℝ := (z.re - 1 / 2, √(z.im ^ 2 - extra (z.re - 1 / 2)))

theorem continuous_unlift : Continuous unlift := by
  change Continuous fun z : ℍ =>
    ((z.re - 1 / 2, √(z.im ^ 2 - extra (z.re - 1 / 2))) : ℝ × ℝ)
  exact (UpperHalfPlane.continuous_re.sub continuous_const).prodMk
    ((UpperHalfPlane.continuous_im.pow 2).sub
      (continuous_extra.comp (UpperHalfPlane.continuous_re.sub continuous_const))).sqrt

theorem unlift_lift (z : Plane) : unlift (lift z) = z.1 := by
  have h1 : (lift z).re - 1 / 2 = z.1.1 := by
    rw [lift_re]
    ring
  rw [unlift, h1, lift_im_sq, add_sub_cancel_right, Real.sqrt_sq z.2.le]

/-- Every point of `Dom` except the top of the half circle with the number `0` comes from `piece`.
-/
theorem exists_lift_eq (z : Dom) (hz : base z ≠ basePoint) : ∃ d : piece, lift d.1 = z.1 := by
  have hy : 0 < z.1.im ^ 2 := pow_pos z.1.im_pos 2
  have h0 := z.2 0
  have hn : nsq 0 z.1 = (z.1.re - 1 / 2) ^ 2 + z.1.im ^ 2 := by
    rw [nsq, Int.cast_zero, zero_add]
  have h1 : extra (z.1.re - 1 / 2) < z.1.im ^ 2 := by
    by_contra h2
    rw [not_lt] at h2
    rw [hn] at h0
    rcases le_total (1 / 2) |z.1.re - 1 / 2| with h | h
    · rw [extra_of_le h] at h2
      linarith
    · rw [extra_of_ge h] at h2
      have h3 := abs_nonneg (z.1.re - 1 / 2)
      have h4 := sq_abs (z.1.re - 1 / 2)
      -- the height is at most `1 / 2` and the point is not below the half circle, so it is the top
      have h5 : |z.1.re - 1 / 2| = 0 := by
        rcases h3.eq_or_lt with h6 | h6
        · exact h6.symm
        · exfalso
          have h7 : |z.1.re - 1 / 2| < 1 / 2 := by linarith
          have h8 := mul_pos h6 (sub_pos.2 h7)
          linarith
      have h6 : z.1.re - 1 / 2 = 0 := abs_eq_zero.1 h5
      have h7 : z.1.im ^ 2 = 1 / 4 := by
        rw [h6] at h0
        rw [h5] at h2
        linarith
      have h8 : z.1.im = 1 / 2 := by
        have h9 : (z.1.im - 1 / 2) * (z.1.im + 1 / 2) = 0 := by linear_combination h7
        have h10 := z.1.im_pos
        rcases mul_eq_zero.1 h9 with h11 | h11 <;> linarith
      exact hz (base_eq_basePoint (by linarith) h8)
  let d : Plane := ⟨(z.1.re - 1 / 2, √(z.1.im ^ 2 - extra (z.1.re - 1 / 2))),
    Real.sqrt_pos.2 (sub_pos.2 h1)⟩
  have hd : lift d = z.1 := by
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · change z.1.re - 1 / 2 + 1 / 2 = z.1.re
      ring
    · change √(√(z.1.im ^ 2 - extra (z.1.re - 1 / 2)) ^ 2 + extra (z.1.re - 1 / 2)) = z.1.im
      rw [Real.sq_sqrt (sub_pos.2 h1).le, sub_add_cancel, Real.sqrt_sq z.1.im_pos.le]
  exact ⟨⟨d, mem_piece_of_lift (by rw [hd]; exact z.2)⟩, hd⟩

theorem exists_pieceMap (y : PuncturedSurface) : ∃ d, pieceMap d = y ∨ pieceMap d = sw y := by
  have key : ∀ (z : Dom) (x : PuncturedSurface), base z = x.1 → ∃ d, pieceMap d = x := by
    intro z x h
    obtain ⟨d, hd⟩ := exists_lift_eq z (by rw [h]; exact x.2)
    have h1 : toDom d = z := Subtype.ext hd
    exact ⟨d, Subtype.ext ((congrArg base h1).trans h)⟩
  obtain ⟨z, hz | hz⟩ := exists_base y.1
  · obtain ⟨d, hd⟩ := key z y hz
    exact ⟨d, Or.inl hd⟩
  · obtain ⟨d, hd⟩ := key z (sw y) hz
    exact ⟨d, Or.inr hd⟩

theorem isClosedMap_pieceMap : IsClosedMap pieceMap := by
  refine (isProperMap_iff_isCompact_preimage.mpr ⟨continuous_pieceMap, fun K hK => ?_⟩).isClosedMap
  have h1 : IsCompact (Subtype.val '' (base ⁻¹' (Subtype.val '' K))) :=
    (isProperMap_base.isCompact_preimage (hK.image continuous_subtypeVal)).image
      continuous_subtypeVal
  have h2 : IsEmbedding fun d : piece => d.1.1 := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  rw [h2.isCompact_iff]
  have h3 : (fun d : piece => d.1.1) '' (pieceMap ⁻¹' K) =
      unlift '' (Subtype.val '' (base ⁻¹' (Subtype.val '' K))) := by
    ext q
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨lift d.1, ⟨toDom d, ⟨pieceMap d, hd, rfl⟩, rfl⟩, unlift_lift d.1⟩
    · rintro ⟨_, ⟨z, ⟨x, hx, hxz⟩, rfl⟩, rfl⟩
      obtain ⟨d, hd⟩ := exists_lift_eq z (by rw [← hxz]; exact x.2)
      have h4 : toDom d = z := Subtype.ext hd
      refine ⟨d, ?_, ?_⟩
      · have h5 : pieceMap d = x := Subtype.ext ((congrArg base h4).trans hxz.symm)
        rw [Set.mem_preimage, h5]
        exact hx
      · change d.1.1 = unlift z.1
        rw [← hd, unlift_lift]
  rw [h3]
  exact h1.image continuous_unlift

/-! ### The covering map -/

/-- The covering map from the half-plane onto the surface without the point. -/
def puncturedCover : Plane → PuncturedSurface := isPiece.extend

theorem isQuotientMap_punctured : IsQuotientMap puncturedCover :=
  isPiece.isQuotientMap_extend (pairOf (word_letter letters .par))
    (fun y => by
      rw [onSurface_letter]
      exact exists_pieceMap y)
    isClosedMap_pieceMap

theorem puncturedCover_eq_iff {z z' : Plane} :
    puncturedCover z = puncturedCover z' ↔ z ∈ MulAction.orbit surfaceGroup z' := by
  rw [eq_comm]
  refine (isPiece.extend_eq_iff pieceMap_fibre).trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨γ, s⟩, n, hw, hs⟩, h1, h2⟩
    change s = sw ^ n at hs
    change s = 1 at h2
    have hn : Even n := by
      by_contra hn
      rw [h2, sw_pow_odd hn] at hs
      exact sw_ne_one hs.symm
    obtain ⟨r, rfl⟩ := hn
    exact ⟨⟨γ, r, hw⟩, h1⟩
  · rintro ⟨⟨γ, r, hw⟩, h1⟩
    exact ⟨pairOf hw, h1, sw_pow_even ⟨r, rfl⟩⟩

theorem isOpen_plane : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd

instance locallyCompactSpace_plane : LocallyCompactSpace Plane := isOpen_plane.locallyCompactSpace

instance locallyPathConnectedSpace_plane : LocallyPathConnectedSpace Plane :=
  isOpen_plane.locallyPathConnectedSpace

/-- The shift by `1 / 2` from the half-plane in real coordinates onto Mathlib's upper half-plane. -/
def planeHomeo : Plane ≃ₜ ℍ where
  toFun := shift'
  invFun w := ⟨(w.re - 1 / 2, w.im), w.im_pos⟩
  left_inv _ := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv _ := UpperHalfPlane.ext_re_im (sub_add_cancel _ _) rfl
  continuous_toFun := continuous_shift'
  continuous_invFun := ((UpperHalfPlane.continuous_re.sub continuous_const).prodMk
    UpperHalfPlane.continuous_im).subtype_mk _

instance contractibleSpace_plane : ContractibleSpace Plane := planeHomeo.contractibleSpace

instance isCancelSMul_surfaceGroup : IsCancelSMul surfaceGroup Plane where
  right_cancel' g g' z h := by
    have h1 : (g'⁻¹ * g) • z = z := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.mp (PingPong.eq_one_of_smul_eq h1)).symm

/-- **The surface `w ^ 2 = sin (π z)` without the point `(0, 0)` is the quotient of the half-plane
by the free, properly discontinuous action of `surfaceGroup`**, and `puncturedCover` is the covering
map. -/
theorem isQuotientCoveringMap_punctured : IsQuotientCoveringMap puncturedCover surfaceGroup :=
  isQuotientMap_punctured.isQuotientCoveringMap_of_properlyDiscontinuousSMul puncturedCover_eq_iff

/-! ### Homeomorphisms and isotopies that fix the point -/

/-- A homeomorphism of the surface that fixes the point lifts to the half-plane, and the lift
normalizes `surfaceGroup`. -/
theorem exists_lift_punctured (h : Surface ≃ₜ Surface) (hp : h basePoint = basePoint) :
    ∃ k : Plane ≃ₜ Plane, (∀ z, (puncturedCover (k z)).1 = h (puncturedCover z).1) ∧
      ∃ φ : surfaceGroup ≃* surfaceGroup, ∀ (g : surfaceGroup) z, k (g • z) = φ g • k z := by
  obtain ⟨k, hk⟩ := exists_lifts isQuotientCoveringMap_punctured (punctured h hp)
  exact ⟨k, fun z => congrArg Subtype.val (hk z),
    exists_mulEquiv_of_lifts isQuotientCoveringMap_punctured hk⟩

/-- If a homeomorphism is isotopic to the identity by an isotopy that fixes `P`, and `P` contains
the point `(0, 0)`, then it has a lift that commutes with `surfaceGroup`. The lift is isotopic to
the identity by an isotopy that fixes all points over `P`. -/
theorem exists_lift_commute_punctured {P : Set Surface} (hP : basePoint ∈ P)
    {h : Surface ≃ₜ Surface}
    (hh : h ∈ isotopic P) : ∃ k ∈ isotopic {z : Plane | (puncturedCover z).1 ∈ P},
      (∀ z, (puncturedCover (k z)).1 = h (puncturedCover z).1) ∧
        ∀ (g : surfaceGroup) z, k (g • z) = g • k z := by
  obtain ⟨H, hH, h0, h1, hfix⟩ := hh
  have hp : h basePoint = basePoint := by
    rw [← h1]
    exact hfix 1 _ hP
  have h2 : punctured h hp ∈ isotopic (Subtype.val ⁻¹' P : Set PuncturedSurface) := by
    refine ⟨fun t => punctured (H t) (hfix t _ hP), ?_, ?_, ?_, fun t x hx => ?_⟩
    · exact (hH.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    · refine Homeomorph.ext fun x => Subtype.ext ?_
      change H 0 x.1 = x.1
      rw [h0, Homeomorph.one_apply]
    · refine Homeomorph.ext fun x => Subtype.ext ?_
      change H 1 x.1 = h x.1
      rw [h1]
    · exact Subtype.ext (hfix t x.1 hx)
  obtain ⟨k, hk, hk', hc⟩ := exists_lift_commute isQuotientCoveringMap_punctured h2
  exact ⟨k, hk, fun z => congrArg Subtype.val (hk' z), hc⟩

end LochNessFiniteQuotients.HalfPlane

end
