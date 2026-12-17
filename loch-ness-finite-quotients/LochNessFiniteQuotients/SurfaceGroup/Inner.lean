/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.Axis
public import LochNessFiniteQuotients.SurfaceGroup.EvenHom

/-!
# The inner side of a circle

The letters with numbers `|j| ≤ n` are small. A product of small letters does not move the point
`mid 0 = (0, 1 / 2)` across any translate of the axis `arc n 0` (`small_same`), and every other
product of letters does (`small_of_same`). So the products of an even number of small letters are
the group of the part of the surface inside the `n`-th circle.

The proof uses one connected set, `core n`: the segment from `-n` to `n` at height `1 / 2`, and an
arc of a horocycle at `0`. It lies outside all regions and under the axis, it misses all pieces of
the axis, and it meets its image under every small letter.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set

/-! ### Pieces outside all regions -/

namespace Track

variable {G X ι : Type*} [Group G] [MulAction G X] {L : Letters G X ι} (S : Track L)

/-- A letter moves a piece to a neighbour, or the piece misses the region of the inverse letter. -/
theorem step' (i : ι) (k : ℤ) : (∃ k', L.g i * (S.c k)⁻¹ = (S.c k')⁻¹) ∨
    ∀ x ∈ S.A, (S.c k)⁻¹ • x ∉ L.H (L.inv i) := by
  by_cases h1 : L.inv i = S.e k
  · refine Or.inl ⟨k + 1, ?_⟩
    rw [S.inv_eq k, ← h1, L.g_inv, mul_inv_cancel_left]
  by_cases h2 : L.inv i = L.inv (S.e (k - 1))
  · refine Or.inl ⟨k - 1, ?_⟩
    rw [S.inv_eq' k, ← h2, L.g_inv, mul_inv_cancel_left]
  · exact Or.inr fun x hx => S.away k _ h1 h2 x hx

theorem red_step' {i : ι} {γ : G} (h : Red L i γ) (k : ℤ) :
    (∃ k', γ * (S.c k)⁻¹ = (S.c k')⁻¹) ∨
      ∀ x ∈ S.A, ∃ y, y ∉ L.H (L.inv i) ∧ (γ * (S.c k)⁻¹) • x = L.g i • y := by
  have key : ∀ (i : ι) (k : ℤ), (∃ k', L.g i * (S.c k)⁻¹ = (S.c k')⁻¹) ∨
      ∀ x ∈ S.A, ∃ y, y ∉ L.H (L.inv i) ∧ (L.g i * (S.c k)⁻¹) • x = L.g i • y := by
    intro i k
    rcases S.step' i k with h | h
    · exact Or.inl h
    · exact Or.inr fun x hx => ⟨_, h x hx, mul_smul _ _ _⟩
  induction h with
  | one i => exact key i k
  | cons i j γ _ hij ih =>
    rcases ih with ⟨k', hk'⟩ | ih
    · rw [mul_assoc, hk']
      exact key i k'
    · refine Or.inr fun x hx => ?_
      obtain ⟨y, hy, e⟩ := ih x hx
      refine ⟨L.g j • y, fun h => hij (L.disj _ _ _ (L.maps j y hy) h), ?_⟩
      rw [mul_assoc, mul_smul, e]

end Track

/-- A point outside all open half-discs. -/
def Outside (z : Plane) : Prop := ∀ i : Letter, 0 ≤ side i.lo i.hi z

theorem maps_strict (i : Letter) {z : Plane} (h : 0 < side i.inv.lo i.inv.hi z) :
    side i.lo i.hi (letterMap i z) < 0 := by
  cases i with
  | turn j hj =>
    have h1 := (side_halfTurn j z).2 h
    rw [side_comm] at h1
    exact h1
  | par =>
    have h1 := (side_parabolic z).2 h
    rw [side_comm] at h1
    exact h1
  | parInv =>
    have h2 : 0 < side (-1 / 2) 0 z := h
    rw [side_comm] at h2
    exact (side_parabolic' z).2 h2

/-- A translate with a point outside all regions is a piece. -/
theorem eq_inv_c_of_outside (S : Track letters) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) {x : Plane} (hx : x ∈ S.A)
    (h : Outside (γ • x)) : ∃ k, γ = (S.c k)⁻¹ := by
  rcases eq_one_or_red letters hγ with rfl | ⟨i, hi⟩
  · exact ⟨0, by rw [S.zero, inv_one]⟩
  · have h1 := S.red_step' hi 0
    rw [S.zero, inv_one, mul_one] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨y, hy, e⟩ := h1 x hx
      have h2 : side i.lo i.hi (letterMap i y) < 0 := maps_strict i (not_le.1 hy)
      have h3 := h i
      rw [e] at h3
      exact absurd h2 (not_lt.2 h3)

/-! ### The line at height one half -/

/-- The points at height `1 / 2`. -/
noncomputable def mid (u : ℝ) : Plane := ⟨(u, 1 / 2), one_half_pos⟩

theorem outside_mid (u : ℝ) : Outside (mid u) := by
  intro i
  change 0 ≤ (u - i.lo) * (u - i.hi) + (1 / 2) ^ 2
  cases i with
  | turn j h =>
    simp only [Letter.lo, Letter.hi]
    nlinarith [sq_nonneg (u - j)]
  | par =>
    simp only [Letter.lo, Letter.hi]
    nlinarith [sq_nonneg (u + 1 / 4)]
  | parInv =>
    simp only [Letter.lo, Letter.hi]
    nlinarith [sq_nonneg (u - 1 / 4)]

theorem inv_add_lt {a b : ℝ} (ha : 3 / 2 ≤ a) (hb : 3 / 2 ≤ b) (h : 7 ≤ a + b) :
    a⁻¹ + b⁻¹ < 1 := by
  rcases le_total (7 / 2) a with h1 | h1
  · have e1 := inv_lt_of_one_lt (w := a) (B := 3 / 10) (by linarith) (by linarith)
    have e2 := inv_lt_of_one_lt (w := b) (B := 69 / 100) (by linarith) (by linarith)
    linarith
  · have e1 := inv_lt_of_one_lt (w := a) (B := 69 / 100) (by linarith) (by linarith)
    have e2 := inv_lt_of_one_lt (w := b) (B := 3 / 10) (by linarith) (by linarith)
    linarith

/-- All pieces except the axis stay below height `1 / 2`. -/
theorem piece_height {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * n) {z : Plane}
    (hz : z ∈ arc n i) : z.1.2 < 1 / 2 := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have h4 := lev_ge n i
  have h5 := lev_le h2
  obtain ⟨-, b2, b3, -⟩ := piece_bounds hn h1 h2
  have e : (shift n - lev n i)⁻¹ = -(lev n i - shift n)⁻¹ := by rw [← inv_neg, neg_sub]
  have h6 := inv_add_lt (a := lev n i - shift n) (b := 4 * n + 4 - shift n - lev n i)
    (by linarith) (by linarith) (by linarith)
  have h7 : rgt n i - lft n i < 1 := by
    unfold rgt lft
    rw [e]
    linarith
  have h8 : 0 < rgt n i - lft n i := by linarith
  have h9 : (z.1.1 - lft n i) * (z.1.1 - rgt n i) + z.1.2 ^ 2 = 0 := hz
  have h10 : (rgt n i - lft n i) ^ 2 < 1 := by nlinarith
  by_contra h11
  have h12 : 1 / 2 ≤ z.1.2 := not_lt.1 h11
  nlinarith [sq_nonneg (2 * z.1.1 - lft n i - rgt n i),
    mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h12)]

/-- Only the axis itself, among its translates, meets the line at height `1 / 2`. -/
theorem mid_avoid {n : ℕ} (hn : 1 ≤ n) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) {x : Plane} (hx : x ∈ arc n 0) {u : ℝ}
    (h : γ x = mid u) : mid u ∈ arc n 0 ∧ ∃ t : ℤ, γ = axisElt n ^ t := by
  have h0 : Outside (γ • x) := by
    change Outside (γ x)
    rw [h]
    exact outside_mid u
  obtain ⟨k, hk⟩ := eq_inv_c_of_outside (axisTrack n hn) hγ hx h0
  have h1 : (prods n k)⁻¹ • x ∈ arc n (k % (2 * n + 1)) := prods_smul_mem hn hx k
  have h2 : (prods n k)⁻¹ • x = mid u := by
    have h3 : γ = (prods n k)⁻¹ := hk
    rw [← h3]
    exact h
  rw [h2] at h1
  have h3 := Int.emod_nonneg k (period_pos n).ne'
  have h4 := Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n))
  rcases h3.eq_or_lt with h5 | h5
  · rw [← h5] at h1
    exact ⟨h1, axis_stabilizer hn hγ hx h1 h⟩
  · have h6 := piece_height hn (by omega) h4 h1
    exact absurd h6 (lt_irrefl _)

/-! ### The core -/

/-- The points of the horocycle at `0` through `mid 0`. -/
noncomputable def horo (x : ℝ) : Plane :=
  ⟨(-x * (x ^ 2 + 4)⁻¹, 2 * (x ^ 2 + 4)⁻¹),
    mul_pos two_pos (inv_pos.2 (by linarith [sq_nonneg x]))⟩

theorem horo_spec (x : ℝ) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧ s * (x ^ 2 + 4) = 1 ∧
    (horo x).1.1 = -x * s ∧ (horo x).1.2 = 2 * s ∧ -1 / 4 ≤ -x * s ∧ -x * s ≤ 1 / 4 := by
  have h0 : 0 < x ^ 2 + 4 := by linarith [sq_nonneg x]
  have h1 : 0 < (x ^ 2 + 4)⁻¹ := inv_pos.2 h0
  have h2 : (x ^ 2 + 4)⁻¹ * (x ^ 2 + 4) = 1 := inv_mul_cancel₀ h0.ne'
  refine ⟨(x ^ 2 + 4)⁻¹, h1, ?_, h2, rfl, rfl, ?_, ?_⟩
  · nlinarith [mul_nonneg h1.le (sq_nonneg x)]
  · nlinarith [mul_nonneg h1.le (sq_nonneg (x - 2))]
  · nlinarith [mul_nonneg h1.le (sq_nonneg (x + 2))]

theorem outside_horo {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ 2) : Outside (horo x) := by
  obtain ⟨s, s0, s1, s2, e1, e2, a1, a2⟩ := horo_spec x
  intro i
  unfold side
  rw [e1, e2]
  have e3 : (-x * s) ^ 2 + (2 * s) ^ 2 = s := by linear_combination s * s2
  cases i with
  | turn j h =>
    simp only [Letter.lo, Letter.hi]
    rcases lt_or_gt_of_ne h with hj | hj
    · have hj' : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast (show j + 1 ≤ 0 by omega)
      have h3 : 3 / 4 ≤ -x * s - j := by linarith
      nlinarith [sq_nonneg (2 * s), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)]
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have h3 : 3 / 4 ≤ j - -x * s := by linarith
      nlinarith [sq_nonneg (2 * s), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)]
  | par =>
    simp only [Letter.lo, Letter.hi]
    nlinarith [mul_nonneg s0.le (by linarith : 0 ≤ 2 - x)]
  | parInv =>
    simp only [Letter.lo, Letter.hi]
    nlinarith [mul_nonneg s0.le (by linarith : 0 ≤ 2 + x)]

/-- The side of the axis: negative inside, positive outside. -/
noncomputable def axisSide (n : ℕ) (z : Plane) : ℝ := side (rgt n 0) (lft n 0) z

theorem axisSide_eq_zero_iff {n : ℕ} {z : Plane} : axisSide n z = 0 ↔ z ∈ arc n 0 :=
  mem_axis_iff.symm

theorem continuous_side (x y : ℝ) : Continuous (side x y) := by
  have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
  have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
  exact ((hu.sub continuous_const).mul (hu.sub continuous_const)).add (hv.pow 2)

theorem axisSide_mid_neg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (h1 : -(n : ℝ) ≤ u) (h2 : u ≤ n) :
    axisSide n (mid u) < 0 := by
  obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change (u - rgt n 0) * (u - lft n 0) + (1 / 2) ^ 2 < 0
  have p1 : 5 / 14 ≤ u - rgt n 0 := by linarith
  have p2 : 5 / 14 ≤ lft n 0 - u := by linarith
  rcases le_total 0 u with h | h
  · have p3 : 1 ≤ u - rgt n 0 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 p3) (sub_nonneg.2 p2)]
  · have p3 : 1 ≤ lft n 0 - u := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 p3)]

theorem axisSide_horo_neg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : axisSide n (horo x) < 0 := by
  obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, s0, s1, -, e1, e2, a1, a2⟩ := horo_spec x
  unfold axisSide side
  rw [e1, e2]
  have p1 : 1 ≤ -x * s - rgt n 0 := by linarith
  have p2 : 1 ≤ lft n 0 - -x * s := by linarith
  have p3 : (2 * s) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 p2)]

theorem horo_not_mem_piece {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * n) (x : ℝ) :
    horo x ∉ arc n i := by
  intro hz
  obtain ⟨s, -, -, -, e1, -, a1, a2⟩ := horo_spec x
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b1, b2, b3, b4⟩ := piece_bounds hn h1 h2
  have hz' : side (lft n i) (rgt n i) (horo x) = 0 := hz
  obtain ⟨u1, u2⟩ := side_bounds (by linarith) hz'.le
  rw [e1] at u1 u2
  rcases lt_trichotomy i (n : ℤ) with h | h | h
  · have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have h3 : (i : ℝ) = n := by exact_mod_cast h
    have h4 := lev_low (n := n) (i := i) h.le
    have r := rgt_bounds (n := n) (i := i) (B := 1 / 4) (by linarith) (by linarith)
    linarith [r.2]
  · rcases (Int.add_one_le_iff.2 h).eq_or_lt with h' | h'
    · have h3 : (n : ℝ) + 1 = i := by exact_mod_cast h'
      have h5 := lev_high (n := n) (i := i) h
      have l := lft_bounds (n := n) (i := i) (B := 1 / 4) (by linarith) (by linarith)
      linarith [l.1]
    · have h3 : (n : ℝ) + 1 + 1 ≤ i := by exact_mod_cast h'
      linarith

/-- The connected set in the middle. -/
noncomputable def core (n : ℕ) : Set Plane := mid '' Icc (-(n : ℝ)) n ∪ horo '' Icc (-2) 2

theorem mid_zero : horo 0 = mid 0 := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change -0 * ((0 : ℝ) ^ 2 + 4)⁻¹ = 0
    norm_num
  · change 2 * ((0 : ℝ) ^ 2 + 4)⁻¹ = 1 / 2
    norm_num

theorem mid_zero_mem (n : ℕ) : mid 0 ∈ core n := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact Or.inl ⟨0, ⟨by linarith, h⟩, rfl⟩

theorem isPreconnected_core (n : ℕ) : IsPreconnected (core n) := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Continuous mid := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have h2 : Continuous fun x : ℝ => (x ^ 2 + 4)⁻¹ :=
    ((continuous_id.pow 2).add continuous_const).inv₀ fun x =>
      (by linarith [sq_nonneg x] : (0 : ℝ) < x ^ 2 + 4).ne'
  have h3 : Continuous horo :=
    Continuous.subtype_mk ((continuous_id.neg.mul h2).prodMk (continuous_const.mul h2)) _
  exact (isPreconnected_Icc.image mid h1.continuousOn).union (mid 0)
    ⟨0, ⟨by linarith, h⟩, rfl⟩ ⟨0, ⟨by norm_num, by norm_num⟩, mid_zero⟩
    (isPreconnected_Icc.image horo h3.continuousOn)

theorem core_avoid {n : ℕ} (hn : 1 ≤ n) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) {x z : Plane} (hx : x ∈ arc n 0)
    (hz : z ∈ core n) : γ x ≠ z := by
  intro h
  have hin : axisSide n z < 0 := by
    rcases hz with ⟨u, hu, rfl⟩ | ⟨u, -, rfl⟩
    · exact axisSide_mid_neg hn hu.1 hu.2
    · exact axisSide_horo_neg hn u
  have hout : Outside z := by
    rcases hz with ⟨u, -, rfl⟩ | ⟨u, hu, rfl⟩
    · exact outside_mid u
    · exact outside_horo hu.1 hu.2
  have h0 : Outside (γ • x) := by
    change Outside (γ x)
    rw [h]
    exact hout
  obtain ⟨k, hk⟩ := eq_inv_c_of_outside (axisTrack n hn) hγ hx h0
  have h1 : (prods n k)⁻¹ • x ∈ arc n (k % (2 * n + 1)) := prods_smul_mem hn hx k
  have h2 : (prods n k)⁻¹ • x = z := by
    have h3 : γ = (prods n k)⁻¹ := hk
    rw [← h3]
    exact h
  rw [h2] at h1
  have h3 := Int.emod_nonneg k (period_pos n).ne'
  have h4 := Int.lt_add_one_iff.1 (Int.emod_lt_of_pos k (period_pos n))
  rcases h3.eq_or_lt with h5 | h5
  · rw [← h5] at h1
    exact hin.ne (axisSide_eq_zero_iff.2 h1)
  · rcases hz with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · exact absurd (piece_height hn (by omega) h4 h1) (lt_irrefl _)
    · exact horo_not_mem_piece hn (by omega) h4 u h1

/-! ### Small letters -/

/-- The letters with numbers between `-n` and `n`. -/
def Letter.Small (n : ℕ) : Letter → Prop
  | .turn j _ => -(n : ℤ) ≤ j ∧ j ≤ n
  | .par => True
  | .parInv => True

theorem small_inv {n : ℕ} {i : Letter} (h : i.Small n) : i.inv.Small n := by
  cases i with
  | turn j hj => exact h
  | par => exact True.intro
  | parInv => exact True.intro

theorem halfTurn_mid (j : ℝ) : halfTurn j (mid j) = mid j := by
  have e : (2 * j + -2 * j) ^ 2 + (2 * (1 / 2 : ℝ)) ^ 2 = 1 := by ring
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((2 * j * j + (-2 * j ^ 2 - 1 / 2)) * (2 * j + -2 * j) + 2 * j * 2 * (1 / 2) ^ 2) /
      ((2 * j + -2 * j) ^ 2 + (2 * (1 / 2)) ^ 2) = j
    rw [e, div_one]
    ring
  · change 1 / 2 / ((2 * j + -2 * j) ^ 2 + (2 * (1 / 2)) ^ 2) = (1 / 2 : ℝ)
    rw [e, div_one]

theorem parabolic_horo : parabolic (horo (-2)) = horo 2 := by
  have e1 : (horo (-2)).1 = (1 / 4, 1 / 4) := by
    refine Prod.ext ?_ ?_
    · change - -2 * ((-2 : ℝ) ^ 2 + 4)⁻¹ = 1 / 4
      norm_num
    · change 2 * ((-2 : ℝ) ^ 2 + 4)⁻¹ = 1 / 4
      norm_num
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((1 * (horo (-2)).1.1 + 0) * (-4 * (horo (-2)).1.1 + 1) +
        1 * -4 * (horo (-2)).1.2 ^ 2) /
      ((-4 * (horo (-2)).1.1 + 1) ^ 2 + (-4 * (horo (-2)).1.2) ^ 2) = -2 * ((2 : ℝ) ^ 2 + 4)⁻¹
    rw [e1]
    norm_num
  · change (horo (-2)).1.2 / ((-4 * (horo (-2)).1.1 + 1) ^ 2 + (-4 * (horo (-2)).1.2) ^ 2) =
      2 * ((2 : ℝ) ^ 2 + 4)⁻¹
    rw [e1]
    norm_num

/-- The core meets its image under every small letter. -/
theorem core_letter {n : ℕ} {i : Letter} (h : i.Small n) :
    ∃ z ∈ core n, letterMap i z ∈ core n := by
  have h1 : horo (-2) ∈ core n := Or.inr ⟨-2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have h2 : horo 2 ∈ core n := Or.inr ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
  cases i with
  | turn j hj =>
    obtain ⟨a, b⟩ := h
    have a' : -(n : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ n := by exact_mod_cast b
    have h3 : mid j ∈ core n := Or.inl ⟨j, ⟨a', b'⟩, rfl⟩
    refine ⟨mid j, h3, ?_⟩
    change halfTurn j (mid j) ∈ core n
    rw [halfTurn_mid]
    exact h3
  | par =>
    refine ⟨horo (-2), h1, ?_⟩
    change parabolic (horo (-2)) ∈ core n
    rw [parabolic_horo]
    exact h2
  | parInv =>
    refine ⟨horo 2, h2, ?_⟩
    have e : parabolic⁻¹ (horo 2) = horo (-2) := by
      rw [← parabolic_horo]
      exact parabolic.symm_apply_apply _
    change parabolic⁻¹ (horo 2) ∈ core n
    rw [e]
    exact h1

/-! ### Points that no translate of the axis separates -/

/-- No translate of the axis separates the two points. -/
def SameSide (n : ℕ) (z z' : Plane) : Prop :=
  ∀ γ ∈ Subgroup.closure (range letterMap), axisSide n (γ z) < 0 ↔ axisSide n (γ z') < 0

theorem SameSide.symm {n : ℕ} {z z' : Plane} (h : SameSide n z z') : SameSide n z' z :=
  fun γ hγ => (h γ hγ).symm

theorem SameSide.trans {n : ℕ} {z z' z'' : Plane} (h : SameSide n z z') (h' : SameSide n z' z'') :
    SameSide n z z'' := fun γ hγ => (h γ hγ).trans (h' γ hγ)

theorem SameSide.apply {n : ℕ} {z z' : Plane} (h : SameSide n z z') {δ : Plane ≃ₜ Plane}
    (hδ : δ ∈ Subgroup.closure (range letterMap)) : SameSide n (δ z) (δ z') :=
  fun γ hγ => h (γ * δ) (Subgroup.mul_mem _ hγ hδ)

/-- A connected set that misses a translate of the axis lies on one side of it. -/
theorem neg_iff_of_preconnected {n : ℕ} {C : Set Plane} (hC : IsPreconnected C) {γ : Plane ≃ₜ Plane}
    (h : ∀ z ∈ C, γ z ∉ arc n 0) {z z' : Plane} (hz : z ∈ C) (hz' : z' ∈ C) :
    axisSide n (γ z) < 0 ↔ axisSide n (γ z') < 0 := by
  have hf : Continuous fun z => axisSide n (γ z) := (continuous_side _ _).comp γ.continuous
  have key : ∀ z ∈ C, ∀ z' ∈ C, axisSide n (γ z) < 0 → axisSide n (γ z') < 0 := by
    intro z hz z' hz' h1
    by_contra h2
    obtain ⟨y, hy, h3⟩ := hC.intermediate_value hz hz' hf.continuousOn ⟨h1.le, not_lt.1 h2⟩
    exact h y hy (axisSide_eq_zero_iff.1 h3)
  exact ⟨key z hz z' hz', key z' hz' z hz⟩

theorem core_same {n : ℕ} (hn : 1 ≤ n) {z z' : Plane} (hz : z ∈ core n) (hz' : z' ∈ core n) :
    SameSide n z z' := by
  intro γ hγ
  refine neg_iff_of_preconnected (isPreconnected_core n) (fun y hy h => ?_) hz hz'
  exact core_avoid hn (Subgroup.inv_mem _ hγ) h hy (γ.symm_apply_apply y)

/-- The line at height `1 / 2` lies on one side of every translate that is not the axis itself. -/
theorem mid_same {n : ℕ} (hn : 1 ≤ n) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) (h : ∀ t : ℤ, γ ≠ axisElt n ^ t) (u u' : ℝ) :
    axisSide n (γ (mid u)) < 0 ↔ axisSide n (γ (mid u')) < 0 := by
  have h1 : Continuous mid := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  refine neg_iff_of_preconnected (isPreconnected_range h1) ?_ ⟨u, rfl⟩ ⟨u', rfl⟩
  rintro _ ⟨y, rfl⟩ h2
  obtain ⟨-, t, ht⟩ := mid_avoid hn (Subgroup.inv_mem _ hγ) h2 (u := y) (γ.symm_apply_apply _)
  apply h (-t)
  rw [zpow_neg, ← ht, inv_inv]

theorem wordProd_mem_closure (l : List Letter) :
    wordProd letters l ∈ Subgroup.closure (range letterMap) :=
  (word_wordProd (L := letters) l).mem_closure

/-- **Small letters do not cross.** -/
theorem small_same {n : ℕ} (hn : 1 ≤ n) (l : List Letter) (hl : ∀ i ∈ l, i.Small n) :
    SameSide n (mid 0) (wordProd letters l (mid 0)) := by
  induction l with
  | nil => exact fun _ _ => Iff.rfl
  | cons i l ih =>
    have hi : letterMap i ∈ Subgroup.closure (range letterMap) := Subgroup.subset_closure ⟨i, rfl⟩
    obtain ⟨z, hz, hz'⟩ := core_letter (hl i List.mem_cons_self)
    have h1 := core_same hn (mid_zero_mem n) hz'
    have h2 := (core_same hn hz (mid_zero_mem n)).apply hi
    have h3 := (ih fun j hj => hl j (List.mem_cons_of_mem i hj)).apply hi
    rw [wordProd_cons]
    exact (h1.trans h2).trans h3

/-- The region of a letter that is not small lies outside the axis. -/
theorem axisSide_pos_of_mem {n : ℕ} (hn : 1 ≤ n) {i : Letter} (hi : ¬ i.Small n) {z : Plane}
    (hz : z ∈ letters.H i) : 0 < axisSide n z := by
  obtain ⟨b1, b2, b3, b4⟩ := axis_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz' : side i.lo i.hi z ≤ 0 := hz
  obtain ⟨u1, u2⟩ := side_bounds i.lo_le_hi hz'
  have hv := pow_pos z.2 2
  change 0 < (z.1.1 - rgt n 0) * (z.1.1 - lft n 0) + z.1.2 ^ 2
  cases i with
  | turn j hj =>
    simp only [Letter.lo, Letter.hi] at u1 u2
    by_cases h : (n : ℤ) < j
    · have h1 : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
      have h2 := mul_pos (by linarith : 0 < z.1.1 - rgt n 0) (by linarith : 0 < z.1.1 - lft n 0)
      linarith
    · have h0 : j < -(n : ℤ) := by
        by_contra h1
        exact hi ⟨not_lt.1 h1, not_lt.1 h⟩
      have h1 : (j : ℝ) + 1 ≤ -n := by exact_mod_cast h0
      have h2 := mul_pos_of_neg_of_neg (by linarith : z.1.1 - rgt n 0 < 0)
        (by linarith : z.1.1 - lft n 0 < 0)
      linarith
  | par => exact (hi trivial).elim
  | parInv => exact (hi trivial).elim

theorem mid_zero_not_mem (i : Letter) : mid 0 ∉ letters.H i := by
  have h : (0 : ℝ) < (0 - i.lo) * (0 - i.hi) + (1 / 2) ^ 2 := by
    cases i with
    | turn j h =>
      simp only [Letter.lo, Letter.hi]
      rcases lt_or_gt_of_ne h with hj | hj
      · have hj' : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast (show j + 1 ≤ 0 by omega)
        nlinarith
      · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        nlinarith
    | par =>
      simp only [Letter.lo, Letter.hi]
      norm_num
    | parInv =>
      simp only [Letter.lo, Letter.hi]
      norm_num
  intro h1
  have h2 : (0 - i.lo) * (0 - i.hi) + (1 / 2 : ℝ) ^ 2 ≤ 0 := h1
  exact absurd h (not_lt.2 h2)

/-- A reduced word consists of small letters, or its first letter that is not small moves the point
outside. -/
theorem RedLen.split (n : ℕ) {i : Letter} {k : ℕ} {γ : Plane ≃ₜ Plane} (h : RedLen letters i k γ) :
    (∃ l : List Letter, (∀ i ∈ l, i.Small n) ∧ wordProd letters l = γ) ∨
    ∃ l : List Letter, (∀ i ∈ l, i.Small n) ∧ ∃ j : Letter, ¬ j.Small n ∧ ∃ y ∈ letters.H j,
      γ (mid 0) = wordProd letters l y := by
  have hnone : ∀ i ∈ ([] : List Letter), i.Small n := fun i hi => absurd hi List.not_mem_nil
  induction h with
  | one i =>
    by_cases hi : i.Small n
    · refine Or.inl ⟨[i], ?_, ?_⟩
      · intro j hj
        rw [List.mem_singleton.1 hj]
        exact hi
      · rw [wordProd_cons, wordProd_nil, mul_one]
    · exact Or.inr ⟨[], hnone, i, hi, _,
        (RedLen.one (L := letters) i).smul_mem mid_zero_not_mem, rfl⟩
  | cons i j k γ h hij ih =>
    by_cases hi : i.Small n
    · have hc : ∀ l : List Letter, (∀ i ∈ l, i.Small n) → ∀ j ∈ i :: l, j.Small n := by
        intro l hl j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hi
        · exact hl j hj
      rcases ih with ⟨l, hl, e⟩ | ⟨l, hl, m, hm, y, hy, e⟩
      · exact Or.inl ⟨i :: l, hc l hl, by rw [wordProd_cons, e]⟩
      · refine Or.inr ⟨i :: l, hc l hl, m, hm, y, hy, ?_⟩
        rw [wordProd_cons]
        exact congrArg (fun w => letterMap i w) e
    · exact Or.inr ⟨[], hnone, i, hi, _,
        (RedLen.cons (L := letters) i j k γ h hij).smul_mem mid_zero_not_mem, rfl⟩

theorem exists_word_of_mem_closure {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) : ∃ m, Word letters m γ := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, word_letter letters i⟩
  | one => exact ⟨0, Word.nil⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, ha.mul hb⟩
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, ha.inv⟩

/-- **All other products cross.** -/
theorem small_of_same {n : ℕ} (hn : 1 ≤ n) {γ : Plane ≃ₜ Plane}
    (hγ : γ ∈ Subgroup.closure (range letterMap)) (h : SameSide n (mid 0) (γ (mid 0))) :
    ∃ l : List Letter, (∀ i ∈ l, i.Small n) ∧ wordProd letters l = γ := by
  obtain ⟨m, hm⟩ := exists_word_of_mem_closure hγ
  rcases hm.red with ⟨rfl, -⟩ | ⟨i, k, hk, -⟩
  · exact ⟨[], fun i hi => absurd hi List.not_mem_nil, rfl⟩
  rcases hk.split n with h1 | ⟨l, hl, j, hj, y, hy, e⟩
  · exact h1
  · exfalso
    have hw := wordProd_mem_closure l
    have h1 := small_same hn l hl _ (Subgroup.inv_mem _ hw)
    have h2 := h _ (Subgroup.inv_mem _ hw)
    have e1 : (wordProd letters l)⁻¹ (wordProd letters l (mid 0)) = mid 0 :=
      (wordProd letters l).symm_apply_apply _
    have e2 : (wordProd letters l)⁻¹ (wordProd letters l y) = y :=
      (wordProd letters l).symm_apply_apply _
    rw [e1] at h1
    rw [e, e2] at h2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 := axisSide_mid_neg hn (by linarith : -(n : ℝ) ≤ 0) hn0
    exact absurd (h2.1 (h1.2 h3)) (not_lt.2 (axisSide_pos_of_mem hn hj hy).le)

end LochNessFiniteQuotients.PingPong
