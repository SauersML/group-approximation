/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.Gauge
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Statement
public import QuaternionicCayleyMERigidity.Taut.Model.Action
public import QuaternionicCayleyMERigidity.Taut.Model.Geodesic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Translations, unipotent elements and rays of hyperbolic space

For a point `ξ` of the sphere at infinity of `Hyp K n` the group of the hyperbolic form contains a
translation `a` with the fixed points `ξ` and `-ξ`, and unipotent elements that fix `ξ`, take
`-ξ` to any other point, and are contracted by `a` (`northSouth`).  The unipotent elements are
written down for all three cases at once: for a null vector `P`, a vector `v` orthogonal to `P` and
a scalar `σ` with `star σ + σ = ⟨v, v⟩` the map

  `X ↦ X + v ⟨P, X⟩ - P (⟨v, X⟩ + σ ⟨P, X⟩)`

preserves the form (`form_shear`).  If `g P = t P` and `g v = v`, then conjugation by `g` replaces
`P` by `t P` (`conj_uni`), and this tends to the identity as `t` tends to `0`.

The rays from the centre to the points at infinity are asymptotic to their images under the group,
after a shift of the time (`tendsto_dist_geo`, `rays`).

These are classical facts about the groups `O(n,1)`, `U(n,1)` and `Sp(n,1)`; see S. S. Chen and
L. Greenberg, *Hyperbolic spaces*, Contributions to Analysis (1974), 49-87.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Topology
open scoped Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

/-! ### The form -/

section Form

variable {K : Type*} [NormedDivisionRing K] [StarRing K] {n : ℕ}

theorem star_form (X Y : Fin (n + 1) → K) : star (form X Y) = form Y X := by
  simp only [form, star_sub, star_mul, star_star, star_sum]

theorem form_add_left (X X' Y : Fin (n + 1) → K) : form (X + X') Y = form X Y + form X' Y := by
  simp only [form, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  abel

theorem form_add_right (X Y Y' : Fin (n + 1) → K) : form X (Y + Y') = form X Y + form X Y' := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

theorem form_neg_left (X Y : Fin (n + 1) → K) : form (-X) Y = -form X Y := by
  simp only [form, Pi.neg_apply, star_neg, neg_mul, Finset.sum_neg_distrib]
  abel

theorem form_neg_right (X Y : Fin (n + 1) → K) : form X (-Y) = -form X Y := by
  simp only [form, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  abel

theorem form_sub_left (X X' Y : Fin (n + 1) → K) : form (X - X') Y = form X Y - form X' Y := by
  rw [sub_eq_add_neg, form_add_left, form_neg_left, ← sub_eq_add_neg]

theorem form_sub_right (X Y Y' : Fin (n + 1) → K) : form X (Y - Y') = form X Y - form X Y' := by
  rw [sub_eq_add_neg, form_add_right, form_neg_right, ← sub_eq_add_neg]

theorem form_colMul_left (X Y : Fin (n + 1) → K) (c : K) :
    form (colMul X c) Y = star c * form X Y := by
  simp only [form, colMul_apply, star_mul, mul_sub, Finset.mul_sum, mul_assoc]

theorem form_colMul_right (X Y : Fin (n + 1) → K) (c : K) :
    form X (colMul Y c) = form X Y * c := by
  simp only [form, colMul_apply, sub_mul, Finset.sum_mul, mul_assoc]

/-- The coefficients of the linear function `X ↦ form P X`. -/
def row (P : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.cons (star (P 0)) fun i => -star (P i.succ)

theorem sum_row (P X : Fin (n + 1) → K) : ∑ j, row P j * X j = form P X := by
  rw [Fin.sum_univ_succ]
  simp only [row, Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_neg_distrib, form,
    sub_eq_add_neg]

/-! ### Unipotent maps -/

/-- The map `X ↦ X + v ⟨P, X⟩ - P (⟨v, X⟩ + σ ⟨P, X⟩)`. -/
def shear (P v : Fin (n + 1) → K) (σ : K) (X : Fin (n + 1) → K) : Fin (n + 1) → K :=
  X + colMul v (form P X) - colMul P (form v X + σ * form P X)

/-- The matrix of `shear P v σ`. -/
def shearMat (P v : Fin (n + 1) → K) (σ : K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => (if i = j then 1 else 0) + v i * row P j - P i * (row v j + σ * row P j)

theorem shearMat_mulVec (P v : Fin (n + 1) → K) (σ : K) (X : Fin (n + 1) → K) :
    shearMat P v σ *ᵥ X = shear P v σ X := by
  funext i
  rw [shear, Pi.sub_apply, Pi.add_apply, colMul_apply, colMul_apply, ← sum_row P X, ← sum_row v X]
  simp only [Matrix.mulVec, dotProduct, shearMat, Matrix.of_apply, sub_mul, add_mul, mul_add,
    ite_mul, one_mul, zero_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable {P v : Fin (n + 1) → K} {σ : K}

theorem form_shear (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v)
    (X Y : Fin (n + 1) → K) : form (shear P v σ X) (shear P v σ Y) = form X Y := by
  have hv' : form v P = 0 := by rw [← star_form P v, hv, star_zero]
  have h1 : form X P = star (form P X) := (star_form P X).symm
  have h2 : form X v = star (form v X) := (star_form v X).symm
  simp only [shear, form_sub_left, form_sub_right, form_add_left, form_add_right,
    form_colMul_left, form_colMul_right, hP, hv, hv', ← hσ, h1, h2, star_add, star_mul, mul_zero,
    sub_zero, add_zero, mul_add, add_mul, mul_assoc]
  abel

theorem shear_shear (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v)
    (X : Fin (n + 1) → K) : shear P (-v) (star σ) (shear P v σ X) = X := by
  have hv' : form v P = 0 := by rw [← star_form P v, hv, star_zero]
  have h1 : form P (shear P v σ X) = form P X := by
    simp only [shear, form_sub_right, form_add_right, form_colMul_right, hP, hv, zero_mul,
      add_zero, sub_zero]
  have h2 : form (-v) (shear P v σ X) = -(form v X + (star σ + σ) * form P X) := by
    simp only [shear, form_neg_left, form_sub_right, form_add_right, form_colMul_right, hv', ← hσ,
      neg_zero, zero_mul, sub_zero]
    rw [neg_mul, neg_add]
  have h3 : shear P (-v) (star σ) (shear P v σ X) =
      shear P v σ X + colMul (-v) (form P (shear P v σ X)) -
        colMul P (form (-v) (shear P v σ X) + star σ * form P (shear P v σ X)) := rfl
  rw [h3, h1, h2]
  funext i
  simp only [shear, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, colMul_apply, mul_add, add_mul,
    mul_neg, neg_mul, neg_add]
  abel

theorem shear_self (hP : form P P = 0) (hv : form P v = 0) : shear P v σ P = P := by
  have hv' : form v P = 0 := by rw [← star_form P v, hv, star_zero]
  funext i
  simp only [shear, hP, hv', Pi.sub_apply, Pi.add_apply, colMul_apply, mul_zero, add_zero,
    sub_zero]

/-- The element of the group of the hyperbolic form with the matrix `shearMat P v σ`. -/
def shearUnit (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v) :
    hypGroup K n :=
  ⟨{ val := shearMat P v σ
     inv := shearMat P (-v) (star σ)
     val_inv := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← Matrix.mulVec_mulVec, shearMat_mulVec, shearMat_mulVec, Matrix.one_mulVec]
      have h := shear_shear (P := P) (v := -v) (σ := star σ) hP
        (by rw [form_neg_right, hv, neg_zero])
        (by rw [star_star, form_neg_left, form_neg_right, neg_neg, ← hσ, add_comm])
        (Pi.single i 1)
      rwa [neg_neg, star_star] at h
     inv_val := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← Matrix.mulVec_mulVec, shearMat_mulVec, shearMat_mulVec, Matrix.one_mulVec,
        shear_shear hP hv hσ] },
    fun X Y => by
      change form (shearMat P v σ *ᵥ X) (shearMat P v σ *ᵥ Y) = _
      rw [shearMat_mulVec, shearMat_mulVec, form_shear hP hv hσ]⟩

/-- For two null vectors `P`, `Q` with `⟨P, Q⟩ = 1` and a null vector `B` not orthogonal to `P`
there is a unipotent map that fixes `P` and takes `Q` to a multiple of `B`. -/
theorem exists_shear {Q B : Fin (n + 1) → K} (hP : form P P = 0) (hQ : form Q Q = 0)
    (hPQ : form P Q = 1) (hB : form B B = 0) (hPB : form P B ≠ 0) :
    ∃ (v : Fin (n + 1) → K) (σ : K), form P v = 0 ∧ form Q v = 0 ∧ star σ + σ = form v v ∧
      shear P v σ Q = colMul B (form P B)⁻¹ := by
  obtain ⟨C, hC⟩ : ∃ C, C = colMul B (form P B)⁻¹ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = -form Q C := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = C - Q + colMul P σ := ⟨_, rfl⟩
  have h1 : form P C = 1 := by rw [hC, form_colMul_right, mul_inv_cancel₀ hPB]
  have h1' : form C P = 1 := by rw [← star_form P C, h1, star_one]
  have h2 : form C C = 0 := by
    rw [hC, form_colMul_left, form_colMul_right, hB, zero_mul, mul_zero]
  have hQP : form Q P = 1 := by rw [← star_form P Q, hPQ, star_one]
  have h3 : form Q C = -σ := by rw [hσ, neg_neg]
  have h4 : form C Q = -star σ := by rw [← star_form Q C, h3, star_neg]
  have h5 : form Q v = 0 := by
    rw [hv, form_add_right, form_sub_right, form_colMul_right, h3, hQ, hQP, sub_zero, one_mul,
      neg_add_cancel]
  have h6 : form v Q = 0 := by rw [← star_form Q v, h5, star_zero]
  refine ⟨v, σ, ?_, h5, ?_, ?_⟩
  · rw [hv, form_add_right, form_sub_right, form_colMul_right, h1, hPQ, hP, sub_self, zero_mul,
      add_zero]
  · simp only [hv, form_add_left, form_sub_left, form_add_right, form_sub_right, form_colMul_left,
      form_colMul_right, h1, h1', h2, h3, h4, hP, hQ, hPQ, hQP, mul_one, mul_zero, zero_mul,
      sub_self, add_zero]
    abel
  · rw [← hC]
    have h7 : shear P v σ Q = Q + colMul v 1 - colMul P σ := by
      rw [shear, hPQ, h6, mul_one, zero_add]
    rw [h7, hv]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, colMul_apply, mul_one]
    abel

/-! ### Null vectors and points at infinity -/

/-- `X` is a multiple of `(1, ξ)`. -/
def Rep (X : Fin (n + 1) → K) (ξ : Bdry K n) : Prop :=
  ∃ c : K, c ≠ 0 ∧ X = colMul (lift (ξ : V K n)) c

theorem rep_lift (ξ : Bdry K n) : Rep (lift (ξ : V K n)) ξ :=
  ⟨1, one_ne_zero, by
    funext i
    rw [colMul_apply, mul_one]⟩

end Form

section Hyperbolic

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem form_smul_left (t : ℝ) (X Y : Fin (n + 1) → K) : form (t • X) Y = t • form X Y := by
  simp only [form, Pi.smul_apply, star_smul, star_trivial, smul_mul_assoc, smul_sub,
    Finset.smul_sum]

theorem form_smul_right (t : ℝ) (X Y : Fin (n + 1) → K) : form X (t • Y) = t • form X Y := by
  simp only [form, Pi.smul_apply, mul_smul_comm, smul_sub, Finset.smul_sum]

theorem rep_smul {t : ℝ} (ht : t ≠ 0) (ξ : Bdry K n) : Rep (t • lift (ξ : V K n)) ξ :=
  ⟨t • 1, smul_ne_zero ht one_ne_zero, by
    funext i
    rw [Pi.smul_apply, colMul_apply, mul_smul_comm, mul_one]⟩

theorem Rep.smul_eq {g : hypGroup K n} {X : Fin (n + 1) → K} {ξ η : Bdry K n} (hX : Rep X ξ)
    (h : Rep (g.1.1 *ᵥ X) η) : g • ξ = η := by
  obtain ⟨c, hc, rfl⟩ := hX
  obtain ⟨d, hd, h⟩ := h
  rw [mulVec_colMul] at h
  refine Bdry.ext ?_
  rw [Bdry.val_smul, frac, ← proj_colMul _ hc, h, proj_colMul _ hd, proj_lift]

theorem form_lift_self (ξ : Bdry K n) : form (lift (ξ : V K n)) (lift (ξ : V K n)) = 0 := by
  rw [form_lift, hdot_self, ξ.norm_eq, one_pow, one_smul, sub_self]

theorem form_lift_ne_zero {ξ η : Bdry K n} (h : ξ ≠ η) :
    form (lift (ξ : V K n)) (lift (η : V K n)) ≠ 0 := fun h0 =>
  h ((gauge_eq_zero_iff ξ η).1 (by rw [gauge, ← form_lift, h0, norm_zero]))

/-- The antipodal point. -/
def anti (ξ : Bdry K n) : Bdry K n := Bdry.mk (-(ξ : V K n)) (by rw [norm_neg, ξ.norm_eq])

theorem anti_val (ξ : Bdry K n) : (anti ξ : V K n) = -(ξ : V K n) := rfl

theorem anti_anti (ξ : Bdry K n) : anti (anti ξ) = ξ :=
  Bdry.ext (by rw [anti_val, anti_val, neg_neg])

theorem form_lift_anti (ξ : Bdry K n) :
    form (lift (ξ : V K n)) (lift (anti ξ : V K n)) = (2 : ℝ) • (1 : K) := by
  rw [form_lift, anti_val, hdot_neg_right, hdot_self, ξ.norm_eq, one_pow, one_smul, sub_neg_eq_add,
    two_smul]

theorem form_anti_lift (ξ : Bdry K n) :
    form (lift (anti ξ : V K n)) (lift (ξ : V K n)) = (2 : ℝ) • (1 : K) := by
  have h := form_lift_anti (anti ξ)
  rwa [anti_anti] at h

theorem ne_anti (ξ : Bdry K n) : ξ ≠ anti ξ := fun h => by
  have h1 := form_lift_anti ξ
  rw [← h, form_lift_self] at h1
  exact smul_ne_zero two_ne_zero one_ne_zero h1.symm

/-! ### Unipotent elements are contracted -/

variable {P v : Fin (n + 1) → K} {σ : K}

/-- The unipotent elements for the multiples `t P` of a null vector. -/
noncomputable def uni (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v)
    (t : ℝ) : hypGroup K n :=
  shearUnit (P := t • P) (v := v) (σ := σ)
    (by rw [form_smul_left, form_smul_right, hP, smul_zero, smul_zero])
    (by rw [form_smul_left, hv, smul_zero]) hσ

theorem uni_mulVec (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v) (t : ℝ)
    (X : Fin (n + 1) → K) : (uni hP hv hσ t).1.1 *ᵥ X = shear (t • P) v σ X :=
  shearMat_mulVec _ _ _ _

theorem uni_zero (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v) :
    uni hP hv hσ 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [uni_mulVec]
  change _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ _
  rw [Matrix.one_mulVec, zero_smul]
  funext j
  simp [shear, form]

theorem row_smul (t : ℝ) (P : Fin (n + 1) → K) (j : Fin (n + 1)) :
    row (t • P) j = t • row P j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [row, Fin.cons_zero, Pi.smul_apply, star_smul, star_trivial]
  · simp only [row, Fin.cons_succ, Pi.smul_apply, star_smul, star_trivial, smul_neg]

theorem continuous_shearMat (P v : Fin (n + 1) → K) (σ : K) :
    Continuous fun t : ℝ => shearMat (t • P) v σ := by
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous fun t : ℝ => row (t • P) j := by
    simp only [row_smul]
    exact continuous_id.smul continuous_const
  have h2 : Continuous fun t : ℝ => (t • P) i := continuous_id.smul continuous_const
  exact (continuous_const.add (continuous_const.mul h1)).sub
    (h2.mul (continuous_const.add (continuous_const.mul h1)))

theorem continuous_uni (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v) :
    Continuous (uni hP hv hσ) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact continuous_shearMat P v σ
  · exact continuous_shearMat P (-v) (star σ)

/-- Conjugation by an element that multiplies `P` by `t` and fixes `v`. -/
theorem conj_uni (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v)
    (g : hypGroup K n) {t : ℝ} (hgP : g.1.1 *ᵥ P = t • P) (hgv : g.1.1 *ᵥ v = v) :
    g * uni hP hv hσ 1 * g⁻¹ = uni hP hv hσ t := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext_of_mulVec_single fun i => ?_
  generalize (Pi.single i 1 : Fin (n + 1) → K) = X
  obtain ⟨Y, hY⟩ : ∃ Y, Y = g⁻¹.1.1 *ᵥ X := ⟨_, rfl⟩
  have hX : g.1.1 *ᵥ Y = X := by
    have h0 : g.1.1 * g⁻¹.1.1 = 1 := Units.mul_inv g.1
    rw [hY, Matrix.mulVec_mulVec, h0, Matrix.one_mulVec]
  have h1 : form P Y = form (t • P) X := by rw [← form_mulVec g P Y, hgP, hX]
  have h2 : form v Y = form v X := by rw [← form_mulVec g v Y, hgv, hX]
  change (g.1.1 * (uni hP hv hσ 1).1.1 * g⁻¹.1.1) *ᵥ X = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hY, uni_mulVec, uni_mulVec, one_smul ℝ P,
    shear, shear, Matrix.mulVec_sub, Matrix.mulVec_add, mulVec_colMul, mulVec_colMul, hgP, hgv, hX,
    h1, h2]

theorem pow_mulVec (g : hypGroup K n) {t : ℝ} {X : Fin (n + 1) → K} (h : g.1.1 *ᵥ X = t • X)
    (k : ℕ) : (g ^ k).1.1 *ᵥ X = t ^ k • X := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    exact Matrix.one_mulVec X
  | succ k ih =>
    have h1 : (g ^ (k + 1)).1.1 = (g ^ k).1.1 * g.1.1 := by
      rw [pow_succ]
      rfl
    rw [h1, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

theorem tendsto_conj_uni (hP : form P P = 0) (hv : form P v = 0) (hσ : star σ + σ = form v v)
    (g : hypGroup K n) {t : ℝ} (ht : |t| < 1) (hgP : g.1.1 *ᵥ P = t • P)
    (hgv : g.1.1 *ᵥ v = v) :
    Tendsto (fun k : ℕ => g ^ k * uni hP hv hσ 1 * (g ^ k)⁻¹) atTop (𝓝 1) := by
  have h1 : ∀ k : ℕ, g ^ k * uni hP hv hσ 1 * (g ^ k)⁻¹ = uni hP hv hσ (t ^ k) := fun k => by
    have h2 := pow_mulVec g (t := 1) (X := v) (by rw [hgv, one_smul]) k
    rw [one_pow, one_smul] at h2
    exact conj_uni hP hv hσ (g ^ k) (pow_mulVec g hgP k) h2
  have h3 := ((continuous_uni hP hv hσ).tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht)
  simp only [Function.comp_def, uni_zero] at h3
  exact h3.congr fun k => (h1 k).symm

/-- For a point `b` different from `ξ` there is an element that fixes `ξ`, takes the antipode of `ξ`
to `b`, and is contracted by every `g` that contracts the line of `ξ` and fixes the vectors
orthogonal to the lines of `ξ` and its antipode. -/
theorem exists_fix (ξ : Bdry K n) {b : Bdry K n} (hb : b ≠ ξ) (g : hypGroup K n) {t : ℝ}
    (ht : |t| < 1) (hg : g.1.1 *ᵥ lift (ξ : V K n) = t • lift (ξ : V K n))
    (hgv : ∀ v, form (lift (ξ : V K n)) v = 0 → form (lift (anti ξ : V K n)) v = 0 →
      g.1.1 *ᵥ v = v) :
    ∃ u : hypGroup K n, u • ξ = ξ ∧ u • anti ξ = b ∧
      Tendsto (fun k : ℕ => g ^ k * u * (g ^ k)⁻¹) atTop (𝓝 1) := by
  have h2 : (2⁻¹ : ℝ) ≠ 0 := inv_ne_zero two_ne_zero
  have hP := form_lift_self ξ
  have hQ : form ((2⁻¹ : ℝ) • lift (anti ξ : V K n)) ((2⁻¹ : ℝ) • lift (anti ξ : V K n)) = 0 := by
    rw [form_smul_left, form_smul_right, form_lift_self, smul_zero, smul_zero]
  have hPQ : form (lift (ξ : V K n)) ((2⁻¹ : ℝ) • lift (anti ξ : V K n)) = 1 := by
    rw [form_smul_right, form_lift_anti, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hPB := form_lift_ne_zero hb.symm
  obtain ⟨v, σ, hv, hQv, hσ, hu⟩ := exists_shear hP hQ hPQ (form_lift_self b) hPB
  rw [form_smul_left] at hQv
  refine ⟨uni hP hv hσ 1, ?_, ?_,
    tendsto_conj_uni hP hv hσ g ht hg (hgv v hv ((smul_eq_zero.1 hQv).resolve_left h2))⟩
  · refine Rep.smul_eq (rep_lift ξ) ?_
    rw [uni_mulVec, one_smul, shear_self hP hv]
    exact rep_lift ξ
  · refine Rep.smul_eq (rep_smul h2 (anti ξ)) ?_
    rw [uni_mulVec, one_smul, hu]
    exact ⟨_, inv_ne_zero hPB, rfl⟩

/-! ### Translations -/

theorem boostCol_axis (ξ : Bdry K n) (a : ℝ) :
    boostCol (Real.tanh a • (ξ : V K n)) (lift (ξ : V K n)) =
      Real.exp a • lift (ξ : V K n) := by
  have hc : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hc' : 1 + Real.cosh a ≠ 0 := by
    have := Real.cosh_pos a
    positivity
  have hch : ch (Real.tanh a • (ξ : V K n)) = Real.cosh a := ch_geo ξ a
  have hd : hdot (Real.tanh a • (ξ : V K n)) (tl (lift (ξ : V K n))) = Real.tanh a • (1 : K) := by
    rw [tl_lift, hdot_smul_left, hdot_self, ξ.norm_eq, one_pow, one_smul]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have h1 : Real.cosh a * (1 + Real.tanh a) = Real.exp a := by
      rw [← Real.cosh_add_sinh, Real.tanh_eq_sinh_div_cosh]
      field_simp
    rw [boostCol_zero, hch, hd, lift_zero, Pi.smul_apply, lift_zero, ← h1, mul_smul, add_smul,
      one_smul]
  · have h2 : Real.cosh a • (1 : K) +
        (Real.cosh a ^ 2 / (1 + Real.cosh a)) • (Real.tanh a • (1 : K)) =
          (Real.cosh a + Real.cosh a ^ 2 / (1 + Real.cosh a) * Real.tanh a) • (1 : K) := by
      rw [add_smul, mul_smul]
    have h3 : Real.tanh a * (Real.cosh a + Real.cosh a ^ 2 / (1 + Real.cosh a) * Real.tanh a) + 1 =
        Real.exp a := by
      have h4 : Real.tanh a *
          (Real.cosh a + Real.cosh a ^ 2 / (1 + Real.cosh a) * Real.tanh a) =
            Real.sinh a + Real.sinh a ^ 2 / (1 + Real.cosh a) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
      have h5 : Real.sinh a ^ 2 / (1 + Real.cosh a) = Real.cosh a - 1 := by
        rw [div_eq_iff hc', Real.sinh_sq]
        ring
      rw [h4, h5, ← Real.cosh_add_sinh]
      ring
    change (Real.tanh a • (ξ : V K n)) i *
        (ch (Real.tanh a • (ξ : V K n)) • lift (ξ : V K n) 0 +
          (ch (Real.tanh a • (ξ : V K n)) ^ 2 / (1 + ch (Real.tanh a • (ξ : V K n)))) •
            hdot (Real.tanh a • (ξ : V K n)) (tl (lift (ξ : V K n)))) + lift (ξ : V K n) i.succ =
      Real.exp a • lift (ξ : V K n) i.succ
    rw [hch, hd, lift_zero, lift_succ, PiLp.smul_apply, h2, smul_mul_assoc, mul_smul_comm, mul_one,
      smul_smul, ← h3, add_smul, one_smul]

theorem boostCol_perp (x : V K n) {X : Fin (n + 1) → K} (h0 : X 0 = 0) (h : hdot x (tl X) = 0) :
    boostCol x X = X := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [boostCol_zero, h0, h, add_zero, smul_zero]
  · change x i * (ch x • X 0 + (ch x ^ 2 / (1 + ch x)) • hdot x (tl X)) + X i.succ = X i.succ
    rw [h0, h, smul_zero, smul_zero, add_zero, mul_zero, zero_add]

/-- A vector orthogonal to the lines of `ξ` and its antipode. -/
theorem perp_of_form {ξ : Bdry K n} {X : Fin (n + 1) → K} (h1 : form (lift (ξ : V K n)) X = 0)
    (h2 : form (lift (anti ξ : V K n)) X = 0) : X 0 = 0 ∧ hdot (ξ : V K n) (tl X) = 0 := by
  rw [form_eq, tl_lift, lift_zero, star_one, one_mul] at h1 h2
  rw [anti_val, hdot_neg_left, sub_neg_eq_add] at h2
  have h3 : X 0 = hdot (ξ : V K n) (tl X) := sub_eq_zero.1 h1
  have h4 : (2 : ℝ) • X 0 = 0 := by
    rw [two_smul]
    calc X 0 + X 0 = X 0 + hdot (ξ : V K n) (tl X) := congrArg (X 0 + ·) h3
      _ = 0 := h2
  have h5 : X 0 = 0 := (smul_eq_zero.1 h4).resolve_left two_ne_zero
  exact ⟨h5, h3.symm.trans h5⟩

theorem boost_geo_lift (ξ : Bdry K n) (a : ℝ) :
    (boost (geo ξ a)).1.1 *ᵥ lift (ξ : V K n) = Real.exp a • lift (ξ : V K n) := by
  rw [boost_mulVec, val_geo, boostCol_axis]

theorem boost_geo_inv_lift (ξ : Bdry K n) (a : ℝ) :
    (boost (geo ξ a))⁻¹.1.1 *ᵥ lift (ξ : V K n) = Real.exp (-a) • lift (ξ : V K n) := by
  rw [boost_inv_mulVec, val_geo, ← neg_smul, ← Real.tanh_neg, boostCol_axis]

theorem geo_anti (ξ : Bdry K n) (a : ℝ) : geo (anti ξ) (-a) = geo ξ a :=
  Hyp.ext (by rw [val_geo, val_geo, anti_val, Real.tanh_neg, neg_smul, smul_neg, neg_neg])

theorem boost_geo_anti (ξ : Bdry K n) (a : ℝ) :
    (boost (geo ξ a)).1.1 *ᵥ lift (anti ξ : V K n) = Real.exp (-a) • lift (anti ξ : V K n) := by
  rw [← geo_anti, boost_geo_lift]

theorem boost_geo_perp {ξ : Bdry K n} (a : ℝ) {X : Fin (n + 1) → K}
    (h1 : form (lift (ξ : V K n)) X = 0) (h2 : form (lift (anti ξ : V K n)) X = 0) :
    (boost (geo ξ a)).1.1 *ᵥ X = X := by
  obtain ⟨h3, h4⟩ := perp_of_form h1 h2
  rw [boost_mulVec, val_geo, boostCol_perp _ h3 (by rw [hdot_smul_left, h4, smul_zero])]

theorem boost_geo_inv_perp {ξ : Bdry K n} (a : ℝ) {X : Fin (n + 1) → K}
    (h1 : form (lift (ξ : V K n)) X = 0) (h2 : form (lift (anti ξ : V K n)) X = 0) :
    (boost (geo ξ a))⁻¹.1.1 *ᵥ X = X := by
  obtain ⟨h3, h4⟩ := perp_of_form h1 h2
  rw [boost_inv_mulVec, val_geo,
    boostCol_perp _ h3 (by rw [hdot_neg_left, hdot_smul_left, h4, smul_zero, neg_zero])]

theorem abs_exp_neg_one_lt : |Real.exp (-1)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.2 (by norm_num)

/-- The translation along the line from `-ξ` to `ξ`, and the unipotent elements it contracts. -/
noncomputable def northSouth (ξ : Bdry K n) : Ergodic.NorthSouth (hypGroup K n) (Bdry K n) where
  a := boost (geo ξ 1)
  p := ξ
  q := anti ξ
  ne := ne_anti ξ
  smul_p := Rep.smul_eq (rep_lift ξ) (by
    rw [boost_geo_lift]
    exact rep_smul (Real.exp_pos _).ne' ξ)
  smul_q := Rep.smul_eq (rep_lift (anti ξ)) (by
    rw [boost_geo_anti]
    exact rep_smul (Real.exp_pos _).ne' (anti ξ))
  exists_fix_p b hb := by
    obtain ⟨u, h1, h2, h3⟩ := exists_fix ξ hb (boost (geo ξ 1))⁻¹ abs_exp_neg_one_lt
      (boost_geo_inv_lift ξ 1) fun X hX hX' => boost_geo_inv_perp 1 hX hX'
    refine ⟨u, h1, h2, h3.congr fun k => ?_⟩
    rw [inv_pow, inv_inv]
  exists_fix_q b hb := by
    obtain ⟨u, h1, h2, h3⟩ := exists_fix (anti ξ) hb (boost (geo ξ 1)) abs_exp_neg_one_lt
      (boost_geo_anti ξ 1) fun X hX hX' => boost_geo_perp 1 (by rwa [anti_anti] at hX') hX
    rw [anti_anti] at h2
    exact ⟨u, h1, h2, h3⟩

/-- The group is transitive on the sphere at infinity, if the sphere is infinite. -/
theorem isPretransitive_bdry [Infinite (Bdry K n)] :
    MulAction.IsPretransitive (hypGroup K n) (Bdry K n) := by
  have h1 : ∀ ξ b : Bdry K n, b ≠ anti ξ → ∃ g : hypGroup K n, g • ξ = b := fun ξ b hb => by
    obtain ⟨u, -, hu, -⟩ := (northSouth (anti ξ)).exists_fix_p b hb
    have h2 : (northSouth (anti ξ)).q = ξ := anti_anti ξ
    rw [h2] at hu
    exact ⟨u, hu⟩
  refine ⟨fun ξ b => ?_⟩
  by_cases hb : b = anti ξ
  · obtain ⟨c, hc⟩ := ((Set.toFinite {anti ξ, anti b}).infinite_compl).nonempty
    rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    obtain ⟨g, hg⟩ := h1 ξ c hc.1
    obtain ⟨g', hg'⟩ := h1 c b fun h => hc.2 (by rw [h, anti_anti])
    exact ⟨g' * g, by rw [mul_smul, hg, hg']⟩
  · exact h1 ξ b hb

/-! ### Rays -/

theorem ch_smul_lift_geo (b : Bdry K n) (t : ℝ) :
    ch (geo b t : V K n) • lift (geo b t : V K n) =
      (Real.exp t / 2) • lift (b : V K n) + (Real.exp (-t) / 2) • lift (anti b : V K n) := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [ch_geo]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Pi.smul_apply, Pi.add_apply, lift_zero]
    rw [← add_smul, Real.cosh_eq, add_div]
  · have h1 : Real.cosh t * Real.tanh t = Real.exp t / 2 - Real.exp (-t) / 2 := by
      rw [← sub_div, ← Real.sinh_eq, Real.tanh_eq_sinh_div_cosh]
      field_simp
    simp only [Pi.smul_apply, Pi.add_apply, lift_succ, val_geo, anti_val, PiLp.smul_apply,
      PiLp.neg_apply, smul_neg]
    rw [smul_smul, h1, sub_smul, sub_eq_add_neg]

theorem coshD_smul_left (g : hypGroup K n) (x y : Hyp K n) :
    coshD (g • x) y = ‖form (g.1.1 *ᵥ (ch (x : V K n) • lift (x : V K n)))
      (ch (y : V K n) • lift (y : V K n))‖ := by
  rw [Matrix.mulVec_smul, mulVec_lift g x.norm_lt.le, form_smul_left, form_smul_right,
    form_colMul_left, form_lift, norm_smul, norm_smul, norm_mul, norm_star_eq, coshD, Hyp.val_smul,
    ch_frac g x.norm_lt, Real.norm_of_nonneg (ch_pos x.norm_lt).le,
    Real.norm_of_nonneg (ch_pos y.norm_lt).le]
  ring

/-- The distance of the image of a ray from the ray to the image of its end point. -/
theorem coshD_geo (g : hypGroup K n) (b : Bdry K n) (t : ℝ) :
    coshD (g • geo b t) (geo (g • b) (t + Real.log ‖den g (b : V K n)‖)) =
      ‖‖den g (b : V K n)‖⁻¹ • star (den g (b : V K n)) +
        (Real.exp (-t) / 2 * (Real.exp (-(t + Real.log ‖den g (b : V K n)‖)) / 2)) •
          form (g.1.1 *ᵥ lift (anti b : V K n)) (lift (anti (g • b) : V K n))‖ := by
  have hδ : den g (b : V K n) ≠ 0 := den_ne_zero g b.norm_eq.le
  have hgb : g.1.1 *ᵥ lift (b : V K n) =
      colMul (lift ((g • b : Bdry K n) : V K n)) (den g (b : V K n)) := mulVec_lift g b.norm_eq.le
  have h0 : form (g.1.1 *ᵥ lift (anti b : V K n)) (lift ((g • b : Bdry K n) : V K n)) =
      (2 * (‖den g (b : V K n)‖ ^ 2)⁻¹) • star (den g (b : V K n)) := by
    have h1 := form_mulVec g (lift (anti b : V K n)) (lift (b : V K n))
    rw [hgb, form_colMul_right, form_anti_lift] at h1
    rw [← mul_inv_cancel_right₀ hδ (form (g.1.1 *ᵥ lift (anti b : V K n)) _), h1, smul_mul_assoc,
      one_mul, inv_eq_smul_star_of_ne hδ, smul_smul]
  rw [coshD_smul_left, ch_smul_lift_geo, ch_smul_lift_geo, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hgb]
  have hD : 0 < ‖den g (b : V K n)‖ := norm_pos_iff.2 hδ
  generalize hs : Real.log ‖den g (b : V K n)‖ = s
  have hes : Real.exp s = ‖den g (b : V K n)‖ := by rw [← hs, Real.exp_log hD]
  have hcoef : Real.exp t / 2 * (Real.exp (-(t + s)) / 2) * 2 +
      Real.exp (-t) / 2 * (Real.exp (t + s) / 2) * (2 * (‖den g (b : V K n)‖ ^ 2)⁻¹) =
        ‖den g (b : V K n)‖⁻¹ := by
    have h1 : Real.exp t * (Real.exp t)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos t).ne'
    have h2 : ‖den g (b : V K n)‖ * ‖den g (b : V K n)‖⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    rw [Real.exp_neg, Real.exp_neg, Real.exp_add, hes, mul_inv, ← inv_pow]
    linear_combination (‖den g (b : V K n)‖⁻¹ / 2 +
      ‖den g (b : V K n)‖ * ‖den g (b : V K n)‖⁻¹ ^ 2 / 2) * h1 +
      ‖den g (b : V K n)‖⁻¹ / 2 * h2
  congr 1
  rw [← hcoef]
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, form_colMul_left,
    form_lift_self, form_lift_anti, h0, mul_zero, smul_zero, zero_add, mul_smul_comm, mul_one]
  module

theorem tendsto_dist_geo (g : hypGroup K n) (b : Bdry K n) :
    Tendsto (fun t : ℝ => dist (g • geo b t) (geo (g • b) (t + Real.log ‖den g (b : V K n)‖)))
      atTop (𝓝 0) := by
  have hD : 0 < ‖den g (b : V K n)‖ := norm_pos_iff.2 (den_ne_zero g b.norm_eq.le)
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t) / 2 *
      (Real.exp (-(t + Real.log ‖den g (b : V K n)‖)) / 2)) atTop (𝓝 0) := by
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right atTop
      (Real.log ‖den g (b : V K n)‖) tendsto_id)
    simp only [Function.comp_def, id_eq] at h3
    have h4 := h2.mul (h3.div_const 2)
    rw [zero_div, mul_zero] at h4
    exact h4
  have h5 : Tendsto (fun t : ℝ =>
      coshD (g • geo b t) (geo (g • b) (t + Real.log ‖den g (b : V K n)‖))) atTop (𝓝 1) := by
    simp only [coshD_geo]
    have h6 := ((h1.smul_const (form (g.1.1 *ᵥ lift (anti b : V K n))
      (lift (anti (g • b) : V K n)))).const_add
        (‖den g (b : V K n)‖⁻¹ • star (den g (b : V K n)))).norm
    rwa [zero_smul, add_zero, norm_smul, norm_inv, norm_norm, norm_star_eq,
      inv_mul_cancel₀ hD.ne'] at h6
  have h7 : Tendsto (fun t : ℝ =>
      coshD (g • geo b t) (geo (g • b) (t + Real.log ‖den g (b : V K n)‖))) atTop
        (𝓝[Set.Ici 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨h5, Eventually.of_forall fun t => one_le_coshD _ _⟩
  have h8 := (Real.continuousOn_arcosh 1 (Set.mem_Ici.2 le_rfl)).tendsto.comp h7
  rw [(Real.arcosh_eq_zero_iff le_rfl).2 rfl] at h8
  refine h8.congr fun t => ?_
  rw [Function.comp_apply, Hyp.dist_eq, hdist]

theorem continuous_geo : Continuous fun x : Bdry K n × ℝ => geo x.1 x.2 := by
  have h1 : Continuous Real.tanh := by
    have h2 : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [h2]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  refine Hyp.isOpenEmbedding_val.isInducing.continuous_iff.2 ?_
  change Continuous fun x : Bdry K n × ℝ => Real.tanh x.2 • (x.1 : V K n)
  exact (h1.comp' continuous_snd).smul (Bdry.continuous_val.comp' continuous_fst)

/-- The rays from the centre to the points at infinity, for a subgroup. -/
noncomputable def rays (Γ : Subgroup (hypGroup K n)) : Ergodic.Rays Γ (Hyp K n) (Bdry K n) where
  ray := geo
  continuous_ray := continuous_geo
  asymptotic g b := ⟨Real.log ‖den (g : hypGroup K n) (b : V K n)‖,
    tendsto_dist_geo (g : hypGroup K n) b⟩

end Hyperbolic

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
