/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneIsom
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Orbit
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.PlaneFlow
public import Mathlib.Analysis.SpecialFunctions.Arsinh

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# One-parameter groups of isometries of the Cayley hyperbolic plane

Let `M` be a hyperbolic plane over a product, whose kernel is written with nine operators
(`Fits M S`). Then `cosh²` of the distance is the form `pair` of the coordinates (`cosh_sq_dst_eq`).
So the flows of the linear vector fields give isometries `planeRot u t` of the plane, and together
with the coordinates of the orbit of the centre they satisfy the conditions of the file `Orbit`
(`isOrbit`). In particular every isometry is some `planeRot u t` times an isometry that fixes the
centre.

With the gap this gives property (T) of the group of all isometries, in the form of a fixed vector
near an almost fixed one (`exists_fixed_plane`).
-/

@[expose] public section

open MeasureTheory Topology
open scoped RealInnerProductSpace

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

open Plane Plane.Model

universe w

variable {ι E W V : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {M : Model E W V} {S : ι → E →ₗ[ℝ] E}

/-- The kernel of the plane is written with the operators `S`. -/
def Fits (M : Model E W V) (S : ι → E →ₗ[ℝ] E) : Prop :=
  ∀ y z, M.form (M.φ y) (M.φ z) =
    1 / 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2 + ∑ i, mom S y y i * mom S z z i)

/-- The distance in terms of the coordinates. -/
theorem cosh_sq_dst_eq (hM : Fits M S) (y z : E) :
    Real.cosh (M.dst y z) ^ 2 = pair (pos S y) (pos S z) := by
  have hy := one_add_pos y
  have hz := one_add_pos z
  have h1 := cosh_sq_dst (M := M) y z
  rw [M.q_eq, hM] at h1
  have hp : (√(1 + ‖y‖ ^ 2))⁻¹ * √(1 + ‖y‖ ^ 2) = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hy).ne'
  have hq : (√(1 + ‖z‖ ^ 2))⁻¹ * √(1 + ‖z‖ ^ 2) = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hz).ne'
  have hp2 : √(1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt hy.le
  have hq2 : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt hz.le
  have e1 : pair (pos S y) (pos S z) = (1 + ‖y‖ ^ 2) * (1 + ‖z‖ ^ 2) -
      2 * ⟪√(1 + ‖y‖ ^ 2) • y, √(1 + ‖z‖ ^ 2) • z⟫ +
        1 / 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2 + ∑ i, mom S y y i * mom S z z i) := rfl
  have e2 : pt y = (√(1 + ‖y‖ ^ 2))⁻¹ • y := rfl
  have e3 : pt z = (√(1 + ‖z‖ ^ 2))⁻¹ • z := rfl
  have e4 : ∀ (a : ℝ) (x : E), ‖a • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := fun a x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e5 : ∀ a b : ℝ, ∑ i, mom S (a • y) (a • y) i * mom S (b • z) (b • z) i =
      a ^ 2 * b ^ 2 * ∑ i, mom S y y i * mom S z z i := fun a b => by
    rw [mom_smul_smul, mom_smul_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [e2, e3, e4, e4, e5, real_inner_smul_left, real_inner_smul_right] at h1
  rw [e1, real_inner_smul_left, real_inner_smul_right]
  generalize ∑ i, mom S y y i * mom S z z i = m at h1 ⊢
  generalize √(1 + ‖y‖ ^ 2) = p at hp hp2 h1 ⊢
  generalize √(1 + ‖z‖ ^ 2) = q at hq hq2 h1 ⊢
  generalize p⁻¹ = a at hp h1
  generalize q⁻¹ = b at hq h1
  generalize Real.cosh (M.dst y z) ^ 2 = C at h1 ⊢
  generalize ‖y‖ ^ 2 = Y at hp2 h1 ⊢
  generalize ‖z‖ ^ 2 = Z at hq2 h1 ⊢
  generalize ⟪y, z⟫ = t at h1 ⊢
  have ha : a ^ 2 * p ^ 2 = 1 := by rw [← mul_pow, hp, one_pow]
  have hb : b ^ 2 * q ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  have h2 : 1 - a ^ 2 * Y = a ^ 2 := by linear_combination -ha + a ^ 2 * hp2
  have h3 : 1 - b ^ 2 * Z = b ^ 2 := by linear_combination -hb + b ^ 2 * hq2
  rw [h2, h3] at h1
  calc C = C * (a ^ 2 * p ^ 2) * (b ^ 2 * q ^ 2) := by rw [ha, hb, mul_one, mul_one]
    _ = C * (a ^ 2 * b ^ 2) * (p ^ 2 * q ^ 2) := by ring
    _ = p ^ 2 * q ^ 2 - 2 * ((a * p) * (b * q) * (p * (q * t))) +
        1 / 2 * ((a ^ 2 * p ^ 2) * (b ^ 2 * q ^ 2) * (Y * Z + m)) := by
      rw [h1]
      ring
    _ = (1 + Y) * (1 + Z) - 2 * (p * (q * t)) + 1 / 2 * (Y * Z + m) := by
      rw [hp, hq, ha, hb, hp2, hq2]
      ring

/-! ### The isometries -/

variable (S) in
/-- The flow of the vector field of `u`, in the chart. -/
def move (u : E) (t : ℝ) (y : E) : E := ofCone (planeFlow S u t (pos S y))

theorem move_zero (u y : E) : move S u 0 y = y := by
  rw [move, planeFlow_zero, ofCone_pos]

theorem pos_move (hS : IsNine S) (u : E) (t : ℝ) (y : E) :
    pos S (move S u t y) = planeFlow S u t (pos S y) :=
  pos_ofCone (onCone_planeFlow hS (onCone_pos y) u t)

theorem move_move (hS : IsNine S) (u : E) (s t : ℝ) (y : E) :
    move S u s (move S u t y) = move S u (s + t) y := by
  rw [move, pos_move hS, ← planeFlow_add]
  rfl

theorem dst_move (hS : IsNine S) (hM : Fits M S) (u : E) (t : ℝ) (y z : E) :
    M.dst (move S u t y) (move S u t z) = M.dst y z := by
  have h1 : Real.cosh (M.dst (move S u t y) (move S u t z)) ^ 2 = Real.cosh (M.dst y z) ^ 2 := by
    rw [cosh_sq_dst_eq hM, cosh_sq_dst_eq hM, pos_move hS, pos_move hS, pair_planeFlow]
  have h2 := (pow_left_inj₀ (Real.cosh_pos _).le (Real.cosh_pos _).le two_ne_zero).1 h1
  have h3 := Real.cosh_le_cosh.1 h2.le
  have h4 := Real.cosh_le_cosh.1 h2.ge
  rw [abs_of_nonneg (dst_nonneg _ _), abs_of_nonneg (dst_nonneg _ _)] at h3 h4
  exact le_antisymm h3 h4

/-- The one-parameter group of isometries that belongs to `u`. -/
def planeRot (hS : IsNine S) (hM : Fits M S) (u : E) (t : ℝ) : M.Isom :=
  mkIsom (move S u t) (move S u (-t))
    (fun y => by rw [move_move hS, neg_add_cancel, move_zero])
    (fun y => by rw [move_move hS, add_neg_cancel, move_zero]) (dst_move hS hM u t)

theorem act_planeRot (hS : IsNine S) (hM : Fits M S) (u : E) (t : ℝ) (y : E) :
    act (planeRot hS hM u t) y = move S u t y := rfl

theorem continuous_move (hS : IsNine S) (u y : E) : Continuous fun t => move S u t y := by
  have h1 : Continuous fun t => planeFlow S u t (pos S y) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_planeFlow S u (pos S y) t).continuousAt
  have h2 : ∀ t, √(planeFlow S u t (pos S y)).1 ≠ 0 := fun t =>
    (Real.sqrt_pos.2 (one_pos.trans_le (onCone_planeFlow hS (onCone_pos y) u t).one_le)).ne'
  exact ((h1.fst.sqrt).inv₀ h2).smul h1.snd.fst

/-- The first coordinate is `cosh²` of the distance from the centre. -/
theorem size_pos (hM : Fits M S) (y : E) : size ι E (pos S y) = Real.cosh (M.dst 0 y) ^ 2 := by
  have h1 : ∀ i, mom S (0 : E) 0 i = 0 := fun i => inner_zero_right _
  rw [cosh_sq_dst_eq hM]
  change 1 + ‖y‖ ^ 2 = (1 + ‖(0 : E)‖ ^ 2) * (1 + ‖y‖ ^ 2) -
    2 * ⟪√(1 + ‖(0 : E)‖ ^ 2) • (0 : E), √(1 + ‖y‖ ^ 2) • y⟫ +
      1 / 2 * (‖(0 : E)‖ ^ 2 * ‖y‖ ^ 2 + ∑ i, mom S (0 : E) 0 i * mom S y y i)
  rw [Finset.sum_eq_zero fun i _ => by rw [h1, zero_mul], smul_zero, inner_zero_left, norm_zero]
  ring

theorem exists_move_zero (hS : IsNine S) (y : E) : ∃ u t, move S u t 0 = y := by
  rcases eq_or_ne y 0 with rfl | h
  · exact ⟨0, 0, move_zero _ _⟩
  · have h0 := norm_ne_zero_iff.2 h
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    refine ⟨‖y‖⁻¹ • y, Real.arsinh ‖y‖, ?_⟩
    rw [move, planeFlow_pos_zero hS hu, ofCone_pos, Real.sinh_arsinh, smul_smul, mul_inv_cancel₀ h0,
      one_smul]

theorem size_act_of_fix (hM : Fits M S) {k : M.Isom} (hk : act k 0 = 0) (y : E) :
    size ι E (pos S (act k y)) = size ι E (pos S y) := by
  have h1 := dst_act k 0 y
  rw [hk] at h1
  rw [size_pos hM, size_pos hM, h1]

theorem le_cosh_sq {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.cosh x ^ 2 := by
  have h1 := Real.self_le_sinh_iff.2 hx
  have h2 := Real.sinh_lt_cosh x
  nlinarith [Real.one_le_cosh x]

/-- The orbit of the centre under the group of all isometries. -/
theorem isOrbit (hS : IsNine S) (hM : Fits M S) :
    Orbit.IsOrbit (size ι E) (field S) (fun g : M.Isom => pos S (act g 0)) (planeRot hS hM) where
  continuous_orbit := continuous_pos.comp
    (continuous_act.comp (continuous_id.prodMk continuous_const))
  isCompact_le R := by
    have hc : Continuous fun g : M.Isom => size ι E (pos S (act g 0)) :=
      (size ι E).continuous.comp (continuous_pos.comp
        (continuous_act.comp (continuous_id.prodMk continuous_const)))
    refine (IsomGroup.isCompact_setOf_dist_le (M.chart.symm 0) R).of_isClosed_subset
      (isClosed_le hc continuous_const) fun g hg => ?_
    have hg' : size ι E (pos S (act g 0)) ≤ R := hg
    rw [size_pos hM, dst_comm] at hg'
    exact (le_cosh_sq (dst_nonneg (M := M) (act g 0) 0)).trans hg'
  size_inv g := by
    have h1 : M.dst 0 (act g⁻¹ 0) = M.dst 0 (act g 0) := by
      rw [← dst_act g 0 (act g⁻¹ 0), act_act_inv, dst_comm]
    change size ι E (pos S (act g⁻¹ 0)) = size ι E (pos S (act g 0))
    rw [size_pos hM, size_pos hM, h1]
  continuous_rot u := IsomGroup.continuous_iff.2 fun x =>
    M.chart.symm.continuous.comp (continuous_move hS u (M.chart x))
  rot_add u s t := IsometryEquiv.ext fun y => (move_move hS u s t y).symm
  hasDerivAt_rot u t g := by
    have h : ∀ s, pos S (act (planeRot hS hM u s * g) 0) =
        planeFlow S u s (pos S (act g 0)) := fun s =>
      pos_move hS u s (act g 0)
    change HasDerivAt (fun s => pos S (act (planeRot hS hM u s * g) 0))
      (field S u (pos S (act (planeRot hS hM u t * g) 0))) t
    simp only [h]
    exact hasDerivAt_planeFlow S u (pos S (act g 0)) t
  polar g := by
    obtain ⟨u, t, h1⟩ := exists_move_zero hS (act g 0)
    refine ⟨u, t, (planeRot hS hM u t)⁻¹ * g, (mul_inv_cancel_left _ _).symm, fun h => ?_⟩
    have h2 : act ((planeRot hS hM u t)⁻¹ * g) 0 = 0 := by
      rw [act_mul, ← h1, ← act_planeRot hS hM, act_inv_act]
    exact size_act_of_fix hM h2 (act h 0)

/-! ### The fixed vector -/

/-- On the plane the Laplacian of a function of the first coordinate depends only on that
coordinate. -/
theorem lap_eq_of_onCone [Nontrivial ι] {α : Type*} [Fintype α] (hS : IsNine S)
    (e : OrthonormalBasis α ℝ E) {b : ℝ → ℝ} (hb : Orbit.IsProfile b) {c c' : Cone ι E}
    (hc : OnCone S c) (hc' : OnCone S c') (h : c.1 = c'.1) :
    (Orbit.lap (size ι E) (field S) e (Orbit.base (size ι E) hb)).1 c =
      (Orbit.lap (size ι E) (field S) e (Orbit.base (size ι E) hb)).1 c' := by
  have h1 : c.2.2.1 = c'.2.2.1 := by linarith [hc.sub_eq, hc'.sub_eq]
  rw [lap_field hS e hb, lap_field hS e hb, hc.vec_sq, hc'.vec_sq, h1, h]

/-- **Property (T) of the isometry group of a plane with nine operators.** There are a compact set
`K` and a constant `C` such that for every strongly continuous representation by isometries of a
real Hilbert space, a vector that is moved by at most `s` by the elements of `K` has a fixed vector
at distance at most `C s`. -/
theorem exists_fixed_plane (hS : IsNine S) (hM : Fits M S) (hι : Fintype.card ι = 9)
    (hE : Module.finrank ℝ E = 16) (μ : Measure M.Isom) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] :
    ∃ (K : Set M.Isom) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (ρ : M.Isom →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
        0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hO := isOrbit hS hM
  refine Orbit.exists_fixed μ (stdOrthonormalBasis ℝ E) hO (fun hb g => ?_)
    fun hb _ _ _ T hT => sum_der_le hS (stdOrthonormalBasis ℝ E) hι (by rw [Fintype.card_fin, hE])
      hb T hT
  exact lap_eq_of_onCone hS _ hb (onCone_pos _) (onCone_pos _) (hO.size_inv g)

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
