/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.PingPong

/-!
# The letters of the group of the Loch Ness monster surface without a point

`Plane` is the upper half-plane, in real coordinates `(u, v)` with `0 < v`. `mob a b c d` is the
homeomorphism `z ↦ (a z + b) / (c z + d)`, for `a d - b c = 1`.

The half circle over `[x, y]` is `side x y z = 0`, the closed half-disc is `side x y z ≤ 0`.
`side_mob` is the one identity from which all statements about half circles follow.

The letters are the half-turns `z ↦ j - 1 / (4 (z - j))`, for integers `j ≠ 0`, and the parabolic
map `z ↦ z / (1 - 4 z)`, with its inverse. The surface without a point is the quotient of the plane
by the words with an even number of letters.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set

/-- The upper half-plane in real coordinates. -/
abbrev Plane : Type := {p : ℝ × ℝ // 0 < p.2}

/-- Homeomorphisms act on the plane. -/
instance planeAction : MulAction (Plane ≃ₜ Plane) Plane where
  smul g z := g z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-! ### Moebius maps -/

theorem den_pos {a b c d : ℝ} (h : a * d - b * c = 1) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < (c * u + d) ^ 2 + (c * v) ^ 2 := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro hd
      rw [hc, hd, mul_zero, mul_zero, sub_zero] at h
      exact zero_ne_one h
    have e : (c * u + d) ^ 2 + (c * v) ^ 2 = d ^ 2 := by rw [hc]; ring
    rw [e]
    exact lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 hd))
  · have h1 : c * v ≠ 0 := mul_ne_zero hc hv.ne'
    have h2 : 0 < (c * v) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
    have h3 := sq_nonneg (c * u + d)
    linarith

/-- The map `z ↦ (a z + b) / (c z + d)`. -/
noncomputable def mobFun (a b c d : ℝ) (h : a * d - b * c = 1) (z : Plane) : Plane :=
  ⟨(((a * z.1.1 + b) * (c * z.1.1 + d) + a * c * z.1.2 ^ 2) /
      ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2),
    z.1.2 / ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2)), div_pos z.2 (den_pos h _ z.2)⟩

theorem continuous_mobFun (a b c d : ℝ) (h : a * d - b * c = 1) :
    Continuous (mobFun a b c d h) := by
  have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
  have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
  have hM : Continuous fun z : Plane => (c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2 :=
    (((continuous_const.mul hu).add continuous_const).pow 2).add ((continuous_const.mul hv).pow 2)
  have hA : Continuous fun z : Plane =>
      (a * z.1.1 + b) * (c * z.1.1 + d) + a * c * z.1.2 ^ 2 :=
    (((continuous_const.mul hu).add continuous_const).mul
      ((continuous_const.mul hu).add continuous_const)).add (continuous_const.mul (hv.pow 2))
  exact Continuous.subtype_mk
    ((hA.div hM fun z => (den_pos h _ z.2).ne').prodMk
      (hv.div hM fun z => (den_pos h _ z.2).ne')) _

/-- The computation behind the inverse map. -/
theorem inv_aux {a b c d u v U V M : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v) :
    ((-c * U + a) ^ 2 + (-c * V) ^ 2) * M = 1 ∧
      (d * U + -b) * (-c * U + a) + d * -c * V ^ 2 =
        u * ((-c * U + a) ^ 2 + (-c * V) ^ 2) ∧
      V = v * ((-c * U + a) ^ 2 + (-c * V) ^ 2) := by
  have k1 : (-c * U + a) * M = c * u + d := by
    linear_combination (-c) * hU + (c * u + d) * h + a * hM
  have k2 : (d * U + -b) * M = (c * u + d) * u + c * v ^ 2 := by
    linear_combination d * hU - b * hM + (u * (c * u + d) + c * v ^ 2) * h
  have e1 : ((-c * U + a) ^ 2 + (-c * V) ^ 2) * M = 1 := by
    apply mul_right_cancel₀ hM0
    have l : ((-c * U + a) ^ 2 + (-c * V) ^ 2) * M * M =
        ((-c * U + a) * M) ^ 2 + (c * (V * M)) ^ 2 := by ring
    rw [l, k1, hV, one_mul]
    exact hM.symm
  refine ⟨e1, ?_, ?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero hM0 hM0)
    have l : ((d * U + -b) * (-c * U + a) + d * -c * V ^ 2) * (M * M) =
        ((d * U + -b) * M) * ((-c * U + a) * M) - d * c * (V * M) ^ 2 := by ring
    have r : u * ((-c * U + a) ^ 2 + (-c * V) ^ 2) * (M * M) =
        u * (((-c * U + a) ^ 2 + (-c * V) ^ 2) * M) * M := by ring
    rw [l, k1, k2, hV, r, e1, hM]
    ring
  · linear_combination (-V) * e1 + ((-c * U + a) ^ 2 + (-c * V) ^ 2) * hV

/-- The matrix `± (d, -b; -c, a)` gives the inverse map. -/
theorem mobFun_mobFun {a b c d a' b' c' d' ε : ℝ} (h : a * d - b * c = 1)
    (h' : a' * d' - b' * c' = 1) (hε : ε * ε = 1) (ha : a' = ε * d) (hb : b' = ε * -b)
    (hc : c' = ε * -c) (hd : d' = ε * a) (z : Plane) :
    mobFun a' b' c' d' h' (mobFun a b c d h z) = z := by
  have hM := den_pos h z.1.1 z.2
  obtain ⟨-, e2, e3⟩ := inv_aux (u := z.1.1) (v := z.1.2)
    (U := (mobFun a b c d h z).1.1) (V := (mobFun a b c d h z).1.2) h rfl hM.ne'
    (div_mul_cancel₀ _ hM.ne') (div_mul_cancel₀ _ hM.ne')
  have hM' := den_pos h' (mobFun a b c d h z).1.1 (mobFun a b c d h z).2
  have l1 : ∀ U V : ℝ, (c' * U + d') ^ 2 + (c' * V) ^ 2 = (-c * U + a) ^ 2 + (-c * V) ^ 2 := by
    intro U V
    rw [hc, hd]
    linear_combination ((-c * U + a) ^ 2 + (-c * V) ^ 2) * hε
  have l2 : ∀ U V : ℝ, (a' * U + b') * (c' * U + d') + a' * c' * V ^ 2 =
      (d * U + -b) * (-c * U + a) + d * -c * V ^ 2 := by
    intro U V
    rw [ha, hb, hc, hd]
    linear_combination ((d * U + -b) * (-c * U + a) + d * -c * V ^ 2) * hε
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine (div_eq_iff hM'.ne').2 ?_
    rw [l1, l2]
    exact e2
  · refine (div_eq_iff hM'.ne').2 ?_
    rw [l1]
    exact e3

/-- The map `z ↦ (a z + b) / (c z + d)` as a homeomorphism. -/
noncomputable def mob (a b c d : ℝ) (h : a * d - b * c = 1) : Plane ≃ₜ Plane where
  toFun := mobFun a b c d h
  invFun := mobFun d (-b) (-c) a (by linear_combination h)
  left_inv z := mobFun_mobFun (ε := 1) h _ (by norm_num) (by ring) (by ring) (by ring) (by ring) z
  right_inv z := mobFun_mobFun (ε := 1) _ h (by norm_num) (by ring) (by ring) (by ring) (by ring) z
  continuous_toFun := continuous_mobFun a b c d h
  continuous_invFun := continuous_mobFun d (-b) (-c) a _

/-! ### Half circles -/

/-- `side x y z` is `0` on the half circle over `[x, y]`, negative below it, positive outside. -/
def side (x y : ℝ) (z : Plane) : ℝ := (z.1.1 - x) * (z.1.1 - y) + z.1.2 ^ 2

theorem side_comm (x y : ℝ) (z : Plane) : side x y z = side y x z := by
  unfold side
  ring

theorem side_bounds {x y : ℝ} {z : Plane} (hxy : x ≤ y) (h : side x y z ≤ 0) :
    x < z.1.1 ∧ z.1.1 < y := by
  have hv : 0 < z.1.2 ^ 2 := pow_pos z.2 2
  unfold side at h
  constructor
  · by_contra h1
    have h2 : z.1.1 ≤ x := not_lt.1 h1
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (h2.trans hxy))]
  · by_contra h1
    have h2 : y ≤ z.1.1 := not_lt.1 h1
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hxy.trans h2))]

/-- A half-disc lies strictly below every half circle around it. -/
theorem side_neg_of_nested {x y x₁ y₁ : ℝ} {z : Plane} (hx : x < x₁) (h1 : x₁ ≤ y₁) (hy : y₁ < y)
    (h : side x₁ y₁ z ≤ 0) : side x y z < 0 := by
  obtain ⟨l, r⟩ := side_bounds h1 h
  unfold side at h ⊢
  nlinarith [mul_pos (sub_pos.2 l) (sub_pos.2 hy), mul_pos (sub_pos.2 hx) (sub_pos.2 (r.trans hy))]

theorem side_aux {a b c d u v U V M x y x' y' : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v)
    (hx : x' * (c * x + d) = a * x + b) (hy : y' * (c * y + d) = a * y + b) :
    ((U - x') * (U - y') + V ^ 2) * ((c * x + d) * (c * y + d)) * M =
      (u - x) * (u - y) + v ^ 2 := by
  have k : ∀ s s' : ℝ, s' * (c * s + d) = a * s + b →
      (U - s') * (c * s + d) * M = (c * u + d) * (u - s) + c * v ^ 2 := by
    intro s s' hs
    linear_combination (c * s + d) * hU - M * hs - (a * s + b) * hM +
      ((c * u + d) * (u - s) + c * v ^ 2) * h
  apply mul_right_cancel₀ hM0
  have l : ((U - x') * (U - y') + V ^ 2) * ((c * x + d) * (c * y + d)) * M * M =
      ((U - x') * (c * x + d) * M) * ((U - y') * (c * y + d) * M) +
        (V * M) ^ 2 * ((c * x + d) * (c * y + d)) := by ring
  rw [l, k x x' hx, k y y' hy, hV, hM]
  ring

/-- How `side` changes under a Moebius map that carries `x` to `x'` and `y` to `y'`. -/
theorem side_mob {a b c d : ℝ} (h : a * d - b * c = 1) {x y x' y' : ℝ}
    (hx : x' * (c * x + d) = a * x + b) (hy : y' * (c * y + d) = a * y + b) (z : Plane) :
    side x' y' (mob a b c d h z) * ((c * x + d) * (c * y + d)) *
      ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) = side x y z := by
  have hM := den_pos h z.1.1 z.2
  exact side_aux (u := z.1.1) (v := z.1.2) h rfl hM.ne' (div_mul_cancel₀ _ hM.ne')
    (div_mul_cancel₀ _ hM.ne') hx hy

/-- Moebius maps carry half circles to half circles. -/
theorem side_mob_eq_zero_iff {a b c d : ℝ} (h : a * d - b * c = 1) {x y x' y' : ℝ}
    (hx : x' * (c * x + d) = a * x + b) (hy : y' * (c * y + d) = a * y + b)
    (hx0 : c * x + d ≠ 0) (hy0 : c * y + d ≠ 0) (z : Plane) :
    side x' y' (mob a b c d h z) = 0 ↔ side x y z = 0 := by
  have hM := den_pos h z.1.1 z.2
  have e := side_mob h hx hy z
  constructor
  · intro h0
    rw [← e, h0, zero_mul, zero_mul]
  · intro h0
    rw [h0] at e
    rcases mul_eq_zero.1 e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact e
      · exact absurd e (mul_ne_zero hx0 hy0)
    · exact absurd e hM.ne'

/-- If the two factors have different signs, the outside goes inside. -/
theorem side_mob_neg {a b c d : ℝ} (h : a * d - b * c = 1) {x y x' y' : ℝ}
    (hx : x' * (c * x + d) = a * x + b) (hy : y' * (c * y + d) = a * y + b)
    (h0 : (c * x + d) * (c * y + d) = -1) (z : Plane) :
    side x' y' (mob a b c d h z) < 0 ↔ 0 < side x y z := by
  have hM := den_pos h z.1.1 z.2
  have e := side_mob h hx hy z
  rw [h0] at e
  constructor
  · intro h1
    rw [← e]
    exact mul_pos (by linarith) hM
  · intro h1
    rw [← e] at h1
    by_contra h2
    have h3 := mul_nonneg (not_lt.1 h2) hM.le
    nlinarith

/-! ### The letters -/

/-- The names of the letters. -/
inductive Letter
  | turn (j : ℤ) (h : j ≠ 0) : Letter
  | par : Letter
  | parInv : Letter

namespace Letter

/-- The name of the inverse. -/
def inv : Letter → Letter
  | turn j h => turn j h
  | par => parInv
  | parInv => par

/-- The left end of the region. -/
noncomputable def lo : Letter → ℝ
  | turn j _ => j - 1 / 2
  | par => -1 / 2
  | parInv => 0

/-- The right end of the region. -/
noncomputable def hi : Letter → ℝ
  | turn j _ => j + 1 / 2
  | par => 0
  | parInv => 1 / 2

theorem lo_le_hi (i : Letter) : i.lo ≤ i.hi := by
  cases i with
  | turn j h => simp only [lo, hi]; linarith
  | par => simp only [lo, hi]; norm_num
  | parInv => simp only [lo, hi]; norm_num

end Letter

/-- The half-turn `z ↦ j - 1 / (4 (z - j))`. -/
noncomputable def halfTurn (j : ℝ) : Plane ≃ₜ Plane :=
  mob (2 * j) (-2 * j ^ 2 - 1 / 2) 2 (-2 * j) (by ring)

/-- The parabolic map `z ↦ z / (1 - 4 z)`. -/
noncomputable def parabolic : Plane ≃ₜ Plane := mob 1 0 (-4) 1 (by norm_num)

theorem halfTurn_mul_self (j : ℝ) : halfTurn j * halfTurn j = 1 := by
  have h : 2 * j * (-2 * j) - (-2 * j ^ 2 - 1 / 2) * 2 = 1 := by ring
  have h1 : ∀ z, mobFun (2 * j) (-2 * j ^ 2 - 1 / 2) 2 (-2 * j) h
      (mobFun (2 * j) (-2 * j ^ 2 - 1 / 2) 2 (-2 * j) h z) = z := fun z =>
    mobFun_mobFun (ε := -1) h h (by norm_num) (by ring) (by ring) (by ring) (by ring) z
  exact Homeomorph.ext h1

/-- The homeomorphism that belongs to a letter. -/
noncomputable def letterMap : Letter → (Plane ≃ₜ Plane)
  | .turn j _ => halfTurn j
  | .par => parabolic
  | .parInv => parabolic⁻¹

theorem side_halfTurn (j : ℝ) (z : Plane) :
    side (j + 1 / 2) (j - 1 / 2) (halfTurn j z) < 0 ↔ 0 < side (j - 1 / 2) (j + 1 / 2) z :=
  side_mob_neg _ (by ring) (by ring) (by ring) z

theorem side_parabolic (z : Plane) :
    side 0 (-1 / 2) (parabolic z) < 0 ↔ 0 < side 0 (1 / 2) z :=
  side_mob_neg _ (by norm_num) (by norm_num) (by norm_num) z

theorem side_parabolic' (z : Plane) :
    side 0 (1 / 2) (parabolic⁻¹ z) < 0 ↔ 0 < side 0 (-1 / 2) z := by
  have e := side_mob (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num) (x := 0) (y := 1 / 2)
    (x' := 0) (y' := -1 / 2) (by norm_num) (by norm_num) (parabolic⁻¹ z)
  have hz : parabolic (parabolic⁻¹ z) = z := parabolic.apply_symm_apply z
  have hM := den_pos (a := 1) (b := 0) (c := -4) (d := 1) (by norm_num) (parabolic⁻¹ z).1.1
    (parabolic⁻¹ z).2
  change side 0 (-1 / 2) (parabolic (parabolic⁻¹ z)) * _ * _ = _ at e
  rw [hz] at e
  have h0 : ((-4 : ℝ) * 0 + 1) * (-4 * (1 / 2) + 1) = -1 := by norm_num
  rw [h0] at e
  constructor
  · intro h1
    rw [← e] at h1
    by_contra h2
    have h3 : 0 ≤ side 0 (-1 / 2) z * -1 := by linarith [not_lt.1 h2]
    exact absurd (mul_nonneg h3 hM.le) (not_le.2 h1)
  · intro h1
    rw [← e]
    exact mul_neg_of_neg_of_pos (by linarith) hM

/-- Two regions with a common point are equal. -/
theorem letter_eq_of_mem {i j : Letter} {z : Plane} (hi : side i.lo i.hi z ≤ 0)
    (hj : side j.lo j.hi z ≤ 0) : i = j := by
  obtain ⟨a1, a2⟩ := side_bounds i.lo_le_hi hi
  obtain ⟨b1, b2⟩ := side_bounds j.lo_le_hi hj
  cases i with
  | turn m hm =>
    cases j with
    | turn k hk =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      have h1 : m < k + 1 := by exact_mod_cast (by linarith : (m : ℝ) < k + 1)
      have h2 : k < m + 1 := by exact_mod_cast (by linarith : (k : ℝ) < m + 1)
      have h3 : m = k := by omega
      subst h3
      rfl
    | par =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      have h1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have h2 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      exact absurd (by omega) hm
    | parInv =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      have h1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have h2 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      exact absurd (by omega) hm
  | par =>
    cases j with
    | turn k hk =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      have h1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      have h2 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      exact absurd (by omega) hk
    | par => rfl
    | parInv =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      exact absurd a2 (not_lt.2 b1.le)
  | parInv =>
    cases j with
    | turn k hk =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      have h1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      have h2 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      exact absurd (by omega) hk
    | par =>
      simp only [Letter.lo, Letter.hi] at a1 a2 b1 b2
      exact absurd a1 (not_lt.2 b2.le)
    | parInv => rfl

/-- The letters, with their half-discs, play ping-pong. -/
noncomputable def letters : Letters (Plane ≃ₜ Plane) Plane Letter where
  g := letterMap
  inv := Letter.inv
  H i := {z | side i.lo i.hi z ≤ 0}
  inv_inv i := by cases i <;> rfl
  g_inv i := by
    cases i with
    | turn j h => exact eq_inv_of_mul_eq_one_left (halfTurn_mul_self j)
    | par => rfl
    | parInv => exact (inv_inv parabolic).symm
  maps i z hz := by
    have hz' : 0 < side i.inv.lo i.inv.hi z := not_le.1 hz
    cases i with
    | turn j h =>
      have h1 := (side_halfTurn j z).2 hz'
      rw [side_comm] at h1
      exact h1.le
    | par =>
      have h1 := (side_parabolic z).2 hz'
      rw [side_comm] at h1
      exact h1.le
    | parInv =>
      have h2 : 0 < side (-1 / 2) 0 z := hz'
      rw [side_comm] at h2
      exact ((side_parabolic' z).2 h2).le
  disj _ _ _ hi hj := letter_eq_of_mem hi hj

end LochNessFiniteQuotients.PingPong
