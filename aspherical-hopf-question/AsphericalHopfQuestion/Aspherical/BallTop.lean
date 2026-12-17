/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Squeeze
public import AsphericalHopfQuestion.ManifoldDegree.TopReflected

/-!
# The reflected ball has top homology

`Sphere.not_isZero_ballReflected`: let the ball of a complete fan in `ℝ^(k+1)`, `k ≥ 1`, be reflected in
its mirrors, where the graph of the fan has at least one vertex.  The result is a closed connected manifold
of dimension `k + 1`, and `H_{k+1}` of it is not zero.  No orientation is defined.

This is `ManifoldDegree.not_isZero_reflected`, applied to the ball and its middle point `0`.  Its
hypotheses hold for these reasons: the ball is contractible; the ball without `0` can be pushed into the
boundary along the straight lines through `0` (`exists_radial`); and the boundary can be squeezed into
the mirrors (`exists_squeeze`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology CategoryTheory CategoryTheory.Limits
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ManifoldDegree

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- The middle point of the ball. -/
def middle : S.Ball := ⟨0, S.zero_mem_Ball⟩

theorem norm_pos_of_ne (x : ↥({S.middle}ᶜ : Set S.Ball)) : 0 < ‖x.1.1‖ :=
  norm_pos_iff.2 fun e ↦ x.2 (Subtype.ext e : x.1 = S.middle)

/-- The factor that moves `x` along its line: at the time `0` it is `1 / ‖x‖`, and at the time `1` it
is `1`. -/
def pushBy (t : ℝ) (x : S.U → ℝ) : ℝ := (1 - t) * ‖x‖⁻¹ + t

variable {S} in
theorem pushBy_bounds {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {x : S.U → ℝ} (hx : 0 < ‖x‖) (h1 : ‖x‖ ≤ 1) :
    0 < S.pushBy t x ∧ S.pushBy t x * ‖x‖ ≤ 1 := by
  have h2 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx).2 h1
  have h3 : 0 ≤ (1 - t) * (‖x‖⁻¹ - 1) := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h2)
  have h4 : ((1 - t) * ‖x‖⁻¹ + t) * ‖x‖ = (1 - t) + t * ‖x‖ := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
  have h5 : t * ‖x‖ ≤ t := mul_le_of_le_one_right t0 h1
  refine ⟨?_, ?_⟩
  · show 0 < (1 - t) * ‖x‖⁻¹ + t
    linarith
  · show ((1 - t) * ‖x‖⁻¹ + t) * ‖x‖ ≤ 1
    rw [h4]
    linarith

/-- The push stays in the ball. -/
theorem pushBy_mem (t : unitInterval) (x : ↥({S.middle}ᶜ : Set S.Ball)) :
    S.pushBy (t : ℝ) x.1.1 • x.1.1 ∈ S.Ball := by
  obtain ⟨h1, h2⟩ := pushBy_bounds (S := S) t.2.1 t.2.2 (S.norm_pos_of_ne x) (S.norm_le_one x.1.2)
  refine ⟨S.cone_smul_mem x.1.2.1 h1.le, fun v ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (HalfCube.coord_le_norm x.1.2.1.1 v) h1.le).trans h2

/-- The push does not meet the middle point. -/
theorem pushBy_ne (t : unitInterval) (x : ↥({S.middle}ᶜ : Set S.Ball)) :
    (⟨S.pushBy (t : ℝ) x.1.1 • x.1.1, S.pushBy_mem t x⟩ : S.Ball) ∈ ({S.middle}ᶜ : Set S.Ball) := by
  intro e
  have h1 := (pushBy_bounds (S := S) t.2.1 t.2.2 (S.norm_pos_of_ne x) (S.norm_le_one x.1.2)).1
  have h3 := congrArg Subtype.val (e : _ = S.middle)
  have h2 : S.pushBy (t : ℝ) x.1.1 • x.1.1 = 0 := h3
  exact smul_ne_zero h1.ne' (norm_pos_iff.1 (S.norm_pos_of_ne x)) h2

/-- The ball without the middle point, pushed along the lines through the middle point. -/
def push : C(unitInterval × ↥({S.middle}ᶜ : Set S.Ball), ↥({S.middle}ᶜ : Set S.Ball)) :=
  ⟨fun p ↦ ⟨⟨S.pushBy (p.1 : ℝ) p.2.1.1 • p.2.1.1, S.pushBy_mem p.1 p.2⟩, S.pushBy_ne p.1 p.2⟩, by
    have c1 : Continuous fun p : unitInterval × ↥({S.middle}ᶜ : Set S.Ball) ↦ (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have c2 : Continuous fun p : unitInterval × ↥({S.middle}ᶜ : Set S.Ball) ↦ p.2.1.1 :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
    exact ((((continuous_const.sub c1).mul (c2.norm.inv₀ fun p ↦ (S.norm_pos_of_ne p.2).ne')).add
      c1).smul c2).subtype_mk _ |>.subtype_mk _⟩

theorem push_one (x : ↥({S.middle}ᶜ : Set S.Ball)) : S.push (1, x) = x := by
  refine Subtype.ext (Subtype.ext ?_)
  show ((1 - (1 : ℝ)) * ‖x.1.1‖⁻¹ + 1) • x.1.1 = x.1.1
  rw [sub_self, zero_mul, zero_add, one_smul]

theorem norm_push_zero (x : ↥({S.middle}ᶜ : Set S.Ball)) : ‖(S.push (0, x)).1.1‖ = 1 := by
  show ‖((1 - (0 : ℝ)) * ‖x.1.1‖⁻¹ + 0) • x.1.1‖ = 1
  rw [sub_zero, one_mul, add_zero, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (S.norm_pos_of_ne x).ne']

variable [Nonempty V]

theorem middle_notMem : S.middle ∉ ⋃ r, S.ballWall r := by
  intro h
  have h1 : ‖(0 : S.U → ℝ)‖ = 1 := (S.mem_walls_iff S.middle).1 h
  rw [norm_zero] at h1
  exact zero_ne_one h1

/-- The ball without its middle point can be pushed into the union of the mirrors. -/
theorem exists_radial (h : (⋃ r, S.ballWall r) ⊆ ({S.middle}ᶜ : Set S.Ball)) :
    ∃ p : C(↥({S.middle}ᶜ : Set S.Ball), ↥(⋃ r, S.ballWall r)),
      ((restrictMap (ContinuousMap.id S.Ball) (mapsTo_id_of_subset h)).comp p).Homotopic
        (ContinuousMap.id _) :=
  ⟨⟨fun x ↦ ⟨(S.push (0, x)).1, (S.mem_walls_iff _).2 (S.norm_push_zero x)⟩,
    (continuous_subtypeVal.comp (S.push.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
    ⟨⟨S.push, fun _ ↦ rfl, S.push_one⟩⟩⟩

/-- **The reflected ball has top homology.** -/
theorem not_isZero_ballReflected [Fintype I] {k : ℕ} (hk : 1 ≤ k) (hI : Fintype.card I = k + 1) :
    ¬ IsZero (Homology (k + 1) (Reflected S.ballWall)) := by
  haveI : CompactSpace S.Ball := isCompact_iff_compactSpace.1 S.isCompact_Ball
  haveI := S.contractibleSpace_Ball
  obtain ⟨hc⟩ := S.nonempty_chartedSpace_ballReflected
  haveI := hc
  obtain ⟨U, q, hU, hcov, hq, hqU⟩ := S.exists_squeeze
  have hD : (⋃ r, S.ballWall r) ⊆ ({S.middle}ᶜ : Set S.Ball) :=
    Set.subset_compl_singleton_iff.2 S.middle_notMem
  obtain ⟨p, hp⟩ := S.exists_radial hD
  have h1 : homologyMap k p ≫ setIncl k hD = 𝟙 _ :=
    (homologyMap_comp k p _).symm.trans ((homologyMap_eq_of_homotopic k hp).trans (homologyMap_id k))
  have h2 : Function.Surjective (setIncl k hD).hom := fun c ↦
    ⟨(homologyMap k p).hom c, congrArg (fun m ↦ m.hom c) h1⟩
  exact not_isZero_reflected (E := EuclideanSpace ℝ (Fin (Fintype.card I))) hk
    (finrank_euclideanSpace_fin.trans hI) (hasBalls_of_chartedSpace _ _) S.isClosed_ballWall
    S.middle_notMem (isZero_homology_of_contractible hk) h2 hU hcov hq hqU

end Sphere

end

end AsphericalHopfQuestion.Aspherical
