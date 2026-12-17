/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.Moebius

/-!
# A chart that straightens the axis of a hyperbolic map

* `polar`: the homeomorphism `(u, v) ↦ (log (u ^ 2 + v ^ 2), u / v)` from the half-plane to `ℝ × ℝ`.
* `Moves g x y x' y' α β`: the map `g` carries `x` to `x'` and `y` to `y'`, with the factors `α` and
  `β`. The factors multiply when maps are composed (`Moves.comp`), so no matrix product is needed.
* `Moves.exists_chart`: if `g` fixes `x < y`, with factors `α β = 1` and `α ^ 2 ≠ β ^ 2`, then there
  is a homeomorphism to `ℝ × ℝ` that turns `g * g` into the translation by `(1, 0)` and the half
  circle over `[x, y]` into the line `ℝ × 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

noncomputable section

/-! ### Logarithmic polar coordinates -/

/-- The height of the point with logarithmic polar coordinates `p`. -/
def polarHeight (p : ℝ × ℝ) : ℝ := Real.exp ((p.1 - Real.log (1 + p.2 ^ 2)) / 2)

theorem one_add_sq_ne (t : ℝ) : 1 + t ^ 2 ≠ 0 := by
  have h := sq_nonneg t
  exact (by linarith : 0 < 1 + t ^ 2).ne'

theorem sum_sq_ne (z : Plane) : z.1.1 ^ 2 + z.1.2 ^ 2 ≠ 0 := by
  have h := sq_nonneg z.1.1
  have h1 := pow_pos z.2 2
  exact (by linarith : 0 < z.1.1 ^ 2 + z.1.2 ^ 2).ne'

theorem polarHeight_polar (z : Plane) :
    polarHeight (Real.log (z.1.1 ^ 2 + z.1.2 ^ 2), z.1.1 / z.1.2) = z.1.2 := by
  have hv : z.1.2 ≠ 0 := z.2.ne'
  have hv2 : z.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have e : 1 + (z.1.1 / z.1.2) ^ 2 = (z.1.1 ^ 2 + z.1.2 ^ 2) / z.1.2 ^ 2 := by
    rw [div_pow, eq_div_iff hv2, add_mul, div_mul_cancel₀ _ hv2, one_mul, add_comm]
  have l : Real.log (z.1.2 ^ 2) = 2 * Real.log z.1.2 := by
    rw [pow_two, Real.log_mul hv hv]
    ring
  change Real.exp ((Real.log (z.1.1 ^ 2 + z.1.2 ^ 2) -
    Real.log (1 + (z.1.1 / z.1.2) ^ 2)) / 2) = z.1.2
  rw [e, Real.log_div (sum_sq_ne z) hv2, l]
  have e2 : (Real.log (z.1.1 ^ 2 + z.1.2 ^ 2) -
      (Real.log (z.1.1 ^ 2 + z.1.2 ^ 2) - 2 * Real.log z.1.2)) / 2 = Real.log z.1.2 := by ring
  rw [e2, Real.exp_log z.2]

/-- Logarithmic polar coordinates. -/
def polar : Plane ≃ₜ ℝ × ℝ where
  toFun z := (Real.log (z.1.1 ^ 2 + z.1.2 ^ 2), z.1.1 / z.1.2)
  invFun p := ⟨(p.2 * polarHeight p, polarHeight p), Real.exp_pos _⟩
  left_inv z := by
    refine Subtype.ext (Prod.ext ?_ (polarHeight_polar z))
    change z.1.1 / z.1.2 * polarHeight (Real.log (z.1.1 ^ 2 + z.1.2 ^ 2), z.1.1 / z.1.2) = z.1.1
    rw [polarHeight_polar, div_mul_cancel₀ _ z.2.ne']
  right_inv p := by
    have hp : polarHeight p ≠ 0 := (Real.exp_pos _).ne'
    refine Prod.ext ?_ ?_
    · change Real.log ((p.2 * polarHeight p) ^ 2 + polarHeight p ^ 2) = p.1
      have e : (p.2 * polarHeight p) ^ 2 + polarHeight p ^ 2 =
          (1 + p.2 ^ 2) * (polarHeight p * polarHeight p) := by ring
      have l : Real.log (polarHeight p) = (p.1 - Real.log (1 + p.2 ^ 2)) / 2 := Real.log_exp _
      rw [e, Real.log_mul (one_add_sq_ne _) (mul_ne_zero hp hp), Real.log_mul hp hp, l]
      ring
    · change p.2 * polarHeight p / polarHeight p = p.2
      rw [mul_div_assoc, div_self hp, mul_one]
  continuous_toFun := by
    have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
    have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
    exact (Continuous.log ((hu.pow 2).add (hv.pow 2)) sum_sq_ne).prodMk
      (hu.div hv fun z => z.2.ne')
  continuous_invFun := by
    have hh : Continuous polarHeight :=
      Real.continuous_exp.comp ((continuous_fst.sub
        (Continuous.log (continuous_const.add (continuous_snd.pow 2))
          fun p => one_add_sq_ne p.2)).div_const 2)
    exact Continuous.subtype_mk ((continuous_snd.mul hh).prodMk hh) _

/-! ### The chart of a half circle -/

theorem side_self_pos (x : ℝ) (z : Plane) : 0 < side x x z := by
  have h := mul_self_nonneg (z.1.1 - x)
  have h1 := pow_pos z.2 2
  unfold side
  linarith

/-- The chart that belongs to the half circle over `[x, y]`. -/
theorem exists_halfCircle_chart {x y : ℝ} (hxy : x < y) : ∃ (χ : Plane ≃ₜ ℝ × ℝ) (k : ℝ),
    k < 0 ∧ ∀ z, χ z =
      (Real.log (side x x z) - Real.log (side y y z), k * (side x y z / z.1.2)) := by
  have hd : 0 < y - x := sub_pos.2 hxy
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 < p ∧ p * p * (y - x) = 1 := by
    refine ⟨(√(y - x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hd), ?_⟩
    rw [← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  have hdet : p * (y * p) - -x * p * -p = 1 := by linear_combination hp
  refine ⟨(mob p (-x * p) (-p) (y * p) hdet).trans polar, -(p * p),
    neg_lt_zero.2 (mul_pos hp0 hp0), fun z => ?_⟩
  have hM := den_pos hdet z.1.1 z.2
  refine Prod.ext ?_ ?_
  · change Real.log ((mob p (-x * p) (-p) (y * p) hdet z).1.1 ^ 2 +
      (mob p (-x * p) (-p) (y * p) hdet z).1.2 ^ 2) = _
    have e := side_mob hdet (x := x) (y := x) (x' := 0) (y' := 0) (by ring) (by ring) z
    have e1 : (mob p (-x * p) (-p) (y * p) hdet z).1.1 ^ 2 +
        (mob p (-x * p) (-p) (y * p) hdet z).1.2 ^ 2 =
        side 0 0 (mob p (-x * p) (-p) (y * p) hdet z) := by
      unfold side
      ring
    have e2 : (-p * z.1.1 + y * p) ^ 2 + (-p * z.1.2) ^ 2 = p * p * side y y z := by
      unfold side
      ring
    rw [e2] at e
    rw [e1]
    generalize side 0 0 (mob p (-x * p) (-p) (y * p) hdet z) = S at e ⊢
    have e3 : S * side y y z = side x x z := by
      linear_combination e - S * side y y z * (p * p * (y - x) + 1) * hp
    rw [eq_div_of_mul_eq (side_self_pos y z).ne' e3,
      Real.log_div (side_self_pos x z).ne' (side_self_pos y z).ne']
  · change ((p * z.1.1 + -x * p) * (-p * z.1.1 + y * p) + p * -p * z.1.2 ^ 2) /
      ((-p * z.1.1 + y * p) ^ 2 + (-p * z.1.2) ^ 2) /
      (z.1.2 / ((-p * z.1.1 + y * p) ^ 2 + (-p * z.1.2) ^ 2)) = -(p * p) * (side x y z / z.1.2)
    have e : (p * z.1.1 + -x * p) * (-p * z.1.1 + y * p) + p * -p * z.1.2 ^ 2 =
        -(p * p) * side x y z := by
      unfold side
      ring
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ hM.ne', e, mul_div_assoc]

/-! ### Maps with known ends -/

/-- The map `g` carries `x` to `x'` and `y` to `y'`, with the factors `α` and `β`. For a Moebius map
with the last row `c`, `d` these are `c x + d` and `c y + d`. -/
structure Moves (g : Plane ≃ₜ Plane) (x y x' y' α β : ℝ) : Prop where
  first : ∀ z, side x' x' (g z) * (α * α) * (z.1.2 / (g z).1.2) = side x x z
  second : ∀ z, side y' y' (g z) * (β * β) * (z.1.2 / (g z).1.2) = side y y z
  mixed : ∀ z, side x' y' (g z) * (α * β) * (z.1.2 / (g z).1.2) = side x y z

theorem Moves.one (x y : ℝ) : Moves 1 x y x y 1 1 := by
  have h : ∀ z : Plane, z.1.2 / ((1 : Plane ≃ₜ Plane) z).1.2 = 1 := fun z => div_self z.2.ne'
  have k : ∀ (s t : ℝ) (z : Plane), side s t ((1 : Plane ≃ₜ Plane) z) * (1 * 1) *
      (z.1.2 / ((1 : Plane ≃ₜ Plane) z).1.2) = side s t z := by
    intro s t z
    rw [h]
    change side s t z * (1 * 1) * 1 = side s t z
    ring
  exact ⟨k x x, k y y, k x y⟩

theorem Moves.of_mob {a b c d : ℝ} (h : a * d - b * c = 1) {x y x' y' : ℝ}
    (hx : x' * (c * x + d) = a * x + b) (hy : y' * (c * y + d) = a * y + b) :
    Moves (mob a b c d h) x y x' y' (c * x + d) (c * y + d) := by
  have k : ∀ z : Plane, z.1.2 / (mob a b c d h z).1.2 = (c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2 := by
    intro z
    have hM := den_pos h z.1.1 z.2
    have e : (mob a b c d h z).1.2 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) = z.1.2 :=
      div_mul_cancel₀ _ hM.ne'
    rw [div_eq_iff (mob a b c d h z).2.ne', mul_comm]
    exact e.symm
  exact ⟨fun z => by rw [k]; exact side_mob h hx hx z, fun z => by rw [k]; exact side_mob h hy hy z,
    fun z => by rw [k]; exact side_mob h hx hy z⟩

theorem Moves.comp {g₁ g₂ : Plane ≃ₜ Plane} {x y x' y' x'' y'' α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : Moves g₁ x' y' x'' y'' α₁ β₁) (h₂ : Moves g₂ x y x' y' α₂ β₂) :
    Moves (g₁ * g₂) x y x'' y'' (α₁ * α₂) (β₁ * β₂) := by
  have e : ∀ z : Plane, z.1.2 / ((g₁ * g₂) z).1.2 =
      (g₂ z).1.2 / (g₁ (g₂ z)).1.2 * (z.1.2 / (g₂ z).1.2) := by
    intro z
    change z.1.2 / (g₁ (g₂ z)).1.2 = _
    rw [div_mul_div_comm, mul_comm (g₂ z).1.2 z.1.2, mul_div_mul_right _ _ (g₂ z).2.ne']
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [e, ← h₂.first z, ← h₁.first (g₂ z)]
    change side x'' x'' (g₁ (g₂ z)) * _ * _ = _
    ring
  · rw [e, ← h₂.second z, ← h₁.second (g₂ z)]
    change side y'' y'' (g₁ (g₂ z)) * _ * _ = _
    ring
  · rw [e, ← h₂.mixed z, ← h₁.mixed (g₂ z)]
    change side x'' y'' (g₁ (g₂ z)) * _ * _ = _
    ring

theorem Moves.swap {g : Plane ≃ₜ Plane} {x y x' y' α β : ℝ} (h : Moves g x y x' y' α β) :
    Moves g y x y' x' β α :=
  ⟨h.second, h.first, fun z => by
    rw [side_comm y' x', side_comm y x, mul_comm β α]
    exact h.mixed z⟩

theorem Moves.zero_iff {g : Plane ≃ₜ Plane} {x y x' y' α β : ℝ} (h : Moves g x y x' y' α β)
    (h0 : α * β ≠ 0) (z : Plane) : side x' y' (g z) = 0 ↔ side x y z = 0 := by
  have r : z.1.2 / (g z).1.2 ≠ 0 := (div_pos z.2 (g z).2).ne'
  rw [← h.mixed z]
  constructor
  · intro h1
    rw [h1, zero_mul, zero_mul]
  · intro h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right r)).resolve_right h0

theorem mul_nonneg_of_nonpos' {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have h := mul_nonneg (neg_nonneg.2 ha) (neg_nonneg.2 hb)
  rwa [neg_mul_neg] at h

/-- The chart that straightens the axis of `g`. The points under the half circle lie above the line.
-/
theorem Moves.exists_chart {g : Plane ≃ₜ Plane} {x y α β : ℝ} (h : Moves g x y x y α β)
    (h1 : α * β = 1) (h2 : α * α ≠ β * β) (hxy : x < y) : ∃ (χ : Plane ≃ₜ ℝ × ℝ) (k : ℝ), k < 0 ∧
      (∀ z, χ (g z) = ((χ z).1 + 1, (χ z).2)) ∧ ∀ z, (χ z).2 = k * (side x y z / z.1.2) := by
  obtain ⟨χ, k, hk, hχ⟩ := exists_halfCircle_chart hxy
  have hα : α ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hβ : β ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have pα : 0 < α * α := mul_self_pos.2 hα
  have pβ : 0 < β * β := mul_self_pos.2 hβ
  have hτ : Real.log (β * β) - Real.log (α * α) ≠ 0 := fun h0 =>
    h2 (Real.log_injOn_pos pα pβ (sub_eq_zero.1 h0).symm)
  -- the first coordinate grows by the same number everywhere
  have s1 : ∀ z, Real.log (side x x (g z)) - Real.log (side y y (g z)) =
      Real.log (side x x z) - Real.log (side y y z) +
        (Real.log (β * β) - Real.log (α * α)) := by
    intro z
    have r : 0 < z.1.2 / (g z).1.2 := div_pos z.2 (g z).2
    rw [← h.first z, ← h.second z,
      Real.log_mul (mul_pos (side_self_pos x (g z)) pα).ne' r.ne',
      Real.log_mul (side_self_pos x (g z)).ne' pα.ne',
      Real.log_mul (mul_pos (side_self_pos y (g z)) pβ).ne' r.ne',
      Real.log_mul (side_self_pos y (g z)).ne' pβ.ne']
    ring
  have s2 : ∀ z, side x y (g z) / (g z).1.2 = side x y z / z.1.2 := by
    intro z
    have hv : z.1.2 ≠ 0 := z.2.ne'
    rw [← h.mixed z, h1, mul_one, eq_div_iff hv, div_mul_eq_mul_div, mul_div_assoc]
  let c : ℝ := (Real.log (β * β) - Real.log (α * α))⁻¹
  have hc : c ≠ 0 := inv_ne_zero hτ
  have hc1 : c * (Real.log (β * β) - Real.log (α * α)) = 1 := inv_mul_cancel₀ hτ
  refine ⟨χ.trans ((Homeomorph.mulLeft₀ c hc).prodCongr (Homeomorph.refl ℝ)), k, hk, fun z => ?_,
    fun z => congrArg Prod.snd (hχ z)⟩
  refine Prod.ext ?_ ?_
  · change c * (χ (g z)).1 = c * (χ z).1 + 1
    rw [hχ, hχ]
    change c * (Real.log (side x x (g z)) - Real.log (side y y (g z))) =
      c * (Real.log (side x x z) - Real.log (side y y z)) + 1
    rw [s1 z]
    linear_combination hc1
  · change (χ (g z)).2 = (χ z).2
    rw [hχ, hχ]
    change k * (side x y (g z) / (g z).1.2) = k * (side x y z / z.1.2)
    rw [s2 z]

/-- The same for the square of `g`. -/
theorem Moves.sq {g : Plane ≃ₜ Plane} {x y α β : ℝ} (h : Moves g x y x y α β) (h1 : α * β = 1)
    (h2 : α * α ≠ β * β) : Moves (g * g) x y x y (α * α) (β * β) ∧ α * α * (β * β) = 1 ∧
      α * α * (α * α) ≠ β * β * (β * β) := by
  refine ⟨h.comp h, by linear_combination (α * β + 1) * h1, fun h3 => h2 ?_⟩
  exact (mul_self_inj (mul_self_nonneg α) (mul_self_nonneg β)).1 h3

end

end LochNessFiniteQuotients.PingPong
