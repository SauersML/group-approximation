/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages of projections and of isometries

* `family_gap'`: let `T` be the average of finitely many projections. Then a high power of `T` nearly kills every vector
  that one of the projections kills, since the numbers `⟨T ^ j x, x⟩` decrease and are convex in `j`.
* `bessel`: Bessel's inequality for the orthogonal parts of a vector.
* `av π g` is the average of the isometries `π (g j)`, for a finite family `g` of elements of a group.
* Rules for cocycles, the translation parts of actions by affine isometries.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace ContractingGroup

/-! ### Powers of an average of projections -/

section Powers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  not_lt.mp fun hlt => by nlinarith

theorem iter_symm {T : H →ₗ[ℝ] H} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (m : ℕ) (x y : H) :
    ⟪T^[m] x, y⟫_ℝ = ⟪x, T^[m] y⟫_ℝ := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hT, ih, Function.iterate_succ_apply]

theorem iter_sub (T : H →ₗ[ℝ] H) (m : ℕ) (x y : H) : T^[m] (x - y) = T^[m] x - T^[m] y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, map_sub, ih, Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem norm_iter_le {T : H →ₗ[ℝ] H} (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (m : ℕ) (x : H) : ‖T^[m] x‖ ≤ ‖x‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (hT _).trans ih

/-- In the sequence of the numbers `⟨T ^ j x, x⟩` every step down is at most as large as the step before it, and
the numbers with odd `j` are not negative. So the step from `2 m` to `2 m + 1` is at most `|x| ^ 2 / (2 m + 1)`. -/
theorem pow_gap {T : H →ₗ[ℝ] H} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    (m : ℕ) (x : H) :
    (2 * (m : ℝ) + 1) * (⟪T^[m] x, T^[m] x⟫_ℝ - ⟪T (T^[m] x), T^[m] x⟫_ℝ) + ⟪T (T^[m] x), T^[m] x⟫_ℝ
      ≤ ⟪x, x⟫_ℝ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[m] x = z at ih ⊢
    have h1 : 0 ≤ ⟪z - T z, z - T z⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪T (z - T z), z - T z⟫_ℝ := hpos _
    have e1 : ⟪z, T z⟫_ℝ = ⟪T z, z⟫_ℝ := (hT z z).symm
    have e2 : ⟪T (T z), z⟫_ℝ = ⟪T z, T z⟫_ℝ := hT (T z) z
    rw [inner_sub_sub_self, e1] at h1
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, e2] at h2
    have h3 : ⟪T z, T z⟫_ℝ - ⟪T (T z), T z⟫_ℝ ≤ ⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)
    push_cast
    nlinarith [h4, ih, h2, h1]

variable {I : Type*} [Fintype I]

/-- `T` is the average of the projections `p i`. Then `T ^ m x` is nearly in the image of every `p i`. -/
theorem family_gap {p : I → H →ₗ[ℝ] H} (hs : ∀ i x y, ⟪p i x, y⟫_ℝ = ⟪x, p i y⟫_ℝ)
    (hp : ∀ i x, p i (p i x) = p i x) {T : H →ₗ[ℝ] H} (hT : ∀ x, (Fintype.card I : ℝ) • T x = ∑ i, p i x)
    (m : ℕ) (i : I) (x : H) :
    (2 * (m : ℝ) + 1) * ‖T^[m] x - p i (T^[m] x)‖ ^ 2 ≤ Fintype.card I * ‖x‖ ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hin : ∀ x y, (Fintype.card I : ℝ) * ⟪T x, y⟫_ℝ = ∑ j, ⟪p j x, y⟫_ℝ := by
    intro x y
    rw [← real_inner_smul_left, hT, sum_inner]
  have hq : ∀ j z, ⟪p j z, p j z⟫_ℝ = ⟪p j z, z⟫_ℝ := by
    intro j z
    rw [hs j z (p j z), hp, ← hs j z z]
  have hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    intro x y
    apply mul_left_cancel₀ hpos.ne'
    rw [hin, real_inner_comm (T y) x, hin]
    exact Finset.sum_congr rfl fun j _ => by rw [hs j x y]; exact real_inner_comm _ _
  have hnn : ∀ z, 0 ≤ ⟪T z, z⟫_ℝ := by
    intro z
    refine (mul_nonneg_iff_of_pos_left hpos).mp ?_
    rw [hin]
    exact Finset.sum_nonneg fun j _ => by rw [← hq]; exact real_inner_self_nonneg
  have hd : ∀ j z, ‖z - p j z‖ ^ 2 = ⟪z, z⟫_ℝ - ⟪p j z, z⟫_ℝ := by
    intro j z
    rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self]
    linarith [hq j z, hs j z z]
  have hgap := pow_gap hsym hnn m x
  have hz := hnn (T^[m] x)
  generalize T^[m] x = z at hgap hz ⊢
  have h1 : ‖z - p i z‖ ^ 2 ≤ Fintype.card I * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ) := by
    calc ‖z - p i z‖ ^ 2 ≤ ∑ j, ‖z - p j z‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖z - p j z‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = Fintype.card I * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ) := by
          rw [mul_sub, hin]
          simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (2 * (m : ℝ) + 1) * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ) ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x]
    linarith
  calc (2 * (m : ℝ) + 1) * ‖z - p i z‖ ^ 2
      ≤ (2 * (m : ℝ) + 1) * (Fintype.card I * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Fintype.card I * ((2 * (m : ℝ) + 1) * (⟪z, z⟫_ℝ - ⟪T z, z⟫_ℝ)) := by ring
    _ ≤ Fintype.card I * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hpos.le

/-- The adjoint form: `T ^ m` nearly kills what a single `p i` kills. -/
theorem family_gap' {p : I → H →ₗ[ℝ] H} (hs : ∀ i x y, ⟪p i x, y⟫_ℝ = ⟪x, p i y⟫_ℝ)
    (hp : ∀ i x, p i (p i x) = p i x) {T : H →ₗ[ℝ] H} (hT : ∀ x, (Fintype.card I : ℝ) • T x = ∑ i, p i x)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (m : ℕ) (i : I) (x : H) :
    (2 * (m : ℝ) + 1) * ‖T^[m] (x - p i x)‖ ^ 2 ≤ Fintype.card I * ‖x‖ ^ 2 := by
  have hr : (0 : ℝ) ≤ Fintype.card I * ‖x‖ ^ 2 := by positivity
  have hw : ‖T^[m] (x - p i x)‖ ^ 2 ≤ ‖x‖ * ‖T^[m] (T^[m] (x - p i x)) - p i (T^[m] (T^[m] (x - p i x)))‖ := by
    rw [← real_inner_self_eq_norm_sq, iter_symm hsym]
    refine le_trans (le_of_eq ?_) (real_inner_le_norm _ _)
    rw [inner_sub_left, inner_sub_right, hs]
  have hg := family_gap hs hp hT m i (T^[m] (x - p i x))
  generalize T^[m] (T^[m] (x - p i x)) - p i (T^[m] (T^[m] (x - p i x))) = y at hw hg
  generalize T^[m] (x - p i x) = w at hw hg ⊢
  rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hr
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖w‖ ^ 2 * ((2 * (m : ℝ) + 1) * ‖w‖ ^ 2) = (2 * (m : ℝ) + 1) * (‖w‖ ^ 2) ^ 2 := by ring
      _ ≤ (2 * (m : ℝ) + 1) * (‖x‖ * ‖y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hw 2) (by positivity)
      _ = ‖x‖ ^ 2 * ((2 * (m : ℝ) + 1) * ‖y‖ ^ 2) := by ring
      _ ≤ ‖x‖ ^ 2 * (Fintype.card I * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = ‖w‖ ^ 2 * (Fintype.card I * ‖x‖ ^ 2) := by ring

/-- Bessel's inequality for the orthogonal parts `f u` of a vector `x`. -/
theorem bessel {U : Type*} [Fintype U] (f : U → H) (x : H) (h1 : ∀ u, ⟪f u, x⟫_ℝ = ‖f u‖ ^ 2)
    (h2 : ∀ u u', u ≠ u' → ⟪f u, f u'⟫_ℝ = 0) : ∑ u, ‖f u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hy : ⟪∑ u, f u, x⟫_ℝ = ∑ u, ‖f u‖ ^ 2 := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun u _ => h1 u
  have hyy : ⟪∑ u, f u, ∑ u, f u⟫_ℝ = ∑ u, ‖f u‖ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_sum, Finset.sum_eq_single u (fun u' _ h => h2 u u' h.symm)
      (fun h => absurd (Finset.mem_univ u) h), real_inner_self_eq_norm_sq]
  have h := norm_sub_sq_real x (∑ u, f u)
  rw [real_inner_comm (∑ u, f u) x, hy, ← real_inner_self_eq_norm_sq (∑ u, f u), hyy] at h
  linarith [sq_nonneg ‖x - ∑ u, f u‖]

end Powers

/-! ### Averages over finite families of elements of the group -/

section Averages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type*} [Group G]
  (π : G →* (H ≃ₗᵢ[ℝ] H)) {J : Type*} [Fintype J]

theorem act_mul (a b : G) (x : H) : π (a * b) x = π a (π b x) := by
  rw [map_mul]
  rfl

theorem act_one (x : H) : π 1 x = x := by
  rw [map_one]
  rfl

theorem norm_avg_le [Nonempty J] {f : J → H} {r : ℝ} (h : ∀ j, ‖f j‖ ≤ r) :
    ‖(Fintype.card J : ℝ)⁻¹ • ∑ j, f j‖ ≤ r := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc]
  calc ‖∑ j, f j‖ ≤ ∑ j, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, r := Finset.sum_le_sum fun j _ => h j
    _ = Fintype.card J * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem avg_const [Nonempty J] (y : H) : (Fintype.card J : ℝ)⁻¹ • ∑ _j : J, y = y := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The average of the maps `π (g j)`. -/
noncomputable def av (g : J → G) : H →ₗ[ℝ] H where
  toFun x := (Fintype.card J : ℝ)⁻¹ • ∑ j, π (g j) x
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' r x := by
    have h : ∀ j, π (g j) (r • x) = r • π (g j) x := fun j => (π (g j)).map_smul r x
    simp only [h, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

theorem av_apply (g : J → G) (x : H) : av π g x = (Fintype.card J : ℝ)⁻¹ • ∑ j, π (g j) x := rfl

theorem norm_av_le [Nonempty J] (g : J → G) (x : H) : ‖av π g x‖ ≤ ‖x‖ := by
  rw [av_apply]
  exact norm_avg_le fun j => ((π (g j)).norm_map x).le

theorem av_fixed [Nonempty J] {g : J → G} {y : H} (h : ∀ j, π (g j) y = y) : av π g y = y := by
  rw [av_apply, Finset.sum_congr rfl fun j _ => h j, avg_const]

theorem av_absorb {g : J → G} (e : J ≃ J) {a : G} (h : ∀ j, a * g j = g (e j)) (x : H) :
    π a (av π g x) = av π g x := by
  have h1 : ∑ j, π a (π (g j) x) = ∑ j, π (g j) x := by
    rw [← Equiv.sum_comp e fun j => π (g j) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    show π a (π (g j) x) = π (g (e j)) x
    rw [← h j, act_mul]
  rw [av_apply, (π a).map_smul, map_sum, h1]

theorem av_comm {g : J → G} {a : G} (h : ∀ j, a * g j = g j * a) (x : H) :
    π a (av π g x) = av π g (π a x) := by
  have h1 : ∑ j, π a (π (g j) x) = ∑ j, π (g j) (π a x) :=
    Finset.sum_congr rfl fun j _ => by rw [← act_mul, ← act_mul, h j]
  rw [av_apply, av_apply, (π a).map_smul, map_sum, h1]

theorem av_symm {g : J → G} (e : J ≃ J) (h : ∀ j, (g j)⁻¹ = g (e j)) (x y : H) :
    ⟪av π g x, y⟫_ℝ = ⟪x, av π g y⟫_ℝ := by
  have h1 : ∑ j, ⟪π (g j) x, y⟫_ℝ = ∑ j, ⟪x, π (g j) y⟫_ℝ := by
    rw [← Equiv.sum_comp e fun j => ⟪x, π (g j) y⟫_ℝ]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ⟪π (g j) x, y⟫_ℝ = ⟪x, π (g (e j)) y⟫_ℝ
    have h2 : π (g j) (π (g j)⁻¹ y) = y := by rw [← act_mul, mul_inv_cancel, act_one]
    calc ⟪π (g j) x, y⟫_ℝ = ⟪π (g j) x, π (g j) (π (g j)⁻¹ y)⟫_ℝ := by rw [h2]
      _ = ⟪x, π (g j)⁻¹ y⟫_ℝ := (π (g j)).inner_map_map _ _
      _ = ⟪x, π (g (e j)) y⟫_ℝ := by rw [h j]
  rw [av_apply, av_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, h1]

end Averages

/-! ### Actions by affine isometries -/

section Cocycles

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {π : G →* (E ≃ₗᵢ[ℝ] E)}
  {b : G → E}

theorem IsCocycle.apply_one (hb : IsCocycle π b) : b 1 = 0 := by
  have h := hb 1 1
  rw [one_mul, act_one] at h
  exact left_eq_add.1 h

theorem IsCocycle.apply_inv (hb : IsCocycle π b) (g : G) : b g⁻¹ = -(π g⁻¹ (b g)) := by
  have h := hb g⁻¹ g
  rw [inv_mul_cancel, hb.apply_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The distances by which a linear action moves a point come from a cocycle. -/
theorem isCocycle_orbit (π : G →* (E ≃ₗᵢ[ℝ] E)) (x : E) : IsCocycle π fun g => π g x - x := by
  intro g h
  show π (g * h) x - x = (π g x - x) + π g (π h x - x)
  rw [act_mul, map_sub]
  abel

/-- The distances by which the elements of `G` move the point `x` come from a cocycle, too. -/
theorem isCocycle_move (hb : IsCocycle π b) (x : E) : IsCocycle π fun g => b g + π g x - x := by
  intro g h
  show b (g * h) + π (g * h) x - x = (b g + π g x - x) + π g (b h + π h x - x)
  rw [hb g h, act_mul, map_sub, map_add]
  abel

end Cocycles

end ContractingGroup
