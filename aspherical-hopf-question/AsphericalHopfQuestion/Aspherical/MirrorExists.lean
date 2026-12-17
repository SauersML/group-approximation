/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Link
public import AsphericalHopfQuestion.Aspherical.Thick

/-!
# `W` reaches the boundary of the ball

Let `I` have more than two elements, so that the space `ℝ^I` of the fan has dimension at least 3.

* `Sphere.exists_adj_pair`: next to the pair of every vertex `y` there is another vertex of the
  complex, because the cone on the link of the pair is a Euclidean space of positive dimension.
* `Sphere.exists_boundary_Theta`: `Theta` has a point in the boundary of the ball.
* `Sphere.nonempty_mirror`: at least one mirror meets `W`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- **Next to every pair there is a vertex.** -/
theorem exists_adj_pair [Fintype I] (y : V) (hI : 2 < Fintype.card I) :
    ∃ v, ∀ b, S.H.Adj (S.ι (y, b)) v := by
  obtain ⟨e, -⟩ := statementLink V I G S {y} (by
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _)
  have hm : 0 < Fintype.card I - 2 * ({y} : Finset V).card := by
    rw [Finset.card_singleton]
    omega
  haveI : Nontrivial (EuclideanSpace ℝ (Fin (Fintype.card I - 2 * ({y} : Finset V).card))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]
      exact hm)
  obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (Fintype.card I - 2 * ({y} : Finset V).card)))
  obtain ⟨x, hx⟩ : ∃ x : S.linkCone (({y} : Finset V) : Set V), x.1 ≠ 0 := by
    by_contra h
    have h1 : ∀ x : S.linkCone (({y} : Finset V) : Set V), x.1 = 0 := fun x ↦
      not_not.1 fun h' ↦ h ⟨x, h'⟩
    exact hw (e.symm.injective (Subtype.ext ((h1 _).trans (h1 _).symm)))
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
  exact ⟨v, fun b ↦ (x.2.2 y (Finset.mem_coe.2 (Finset.mem_singleton_self y)) b).2 v hv⟩

/-- **`Theta` reaches the boundary of the ball.**  The two coordinates of one pair are `3 / 8`, the
coordinate of a vertex next to the pair is `1`, and all others are `0`. -/
theorem exists_boundary_Theta [Fintype I] (y : V) (hI : 2 < Fintype.card I) :
    ∃ x : S.Theta, ‖x.1‖ = 1 := by
  classical
  obtain ⟨v, hv⟩ := S.exists_adj_pair y hI
  obtain ⟨x, hx⟩ : ∃ x : S.U → ℝ, x = fun w ↦
      if w = v then 1 else if ∃ b, w = S.ι (y, b) then 3 / 8 else 0 := ⟨_, rfl⟩
  have hxw : ∀ w, x w = if w = v then 1 else if ∃ b, w = S.ι (y, b) then 3 / 8 else 0 := fun w ↦
    congrFun hx w
  have x0 : ∀ w, 0 ≤ x w := fun w ↦ by
    rw [hxw]
    split_ifs <;> norm_num
  have xle : ∀ w, x w ≤ 1 := fun w ↦ by
    rw [hxw]
    split_ifs <;> norm_num
  have x1 : x v = 1 := by rw [hxw, if_pos rfl]
  have x2 : ∀ b, x (S.ι (y, b)) = 3 / 8 := fun b ↦ by
    rw [hxw, if_neg (hv b).ne, if_pos ⟨b, rfl⟩]
  have x3 : ∀ w, x w ≠ 0 → w = v ∨ ∃ b, w = S.ι (y, b) := fun w hw ↦ by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact hw (by rw [hxw, if_neg h1, if_neg h2])
  have x4 : ∀ y', y' ≠ y → ∀ b, x (S.ι (y', b)) = if S.ι (y', b) = v then 1 else 0 :=
    fun y' hy b ↦ by
      have h : ¬ ∃ b', S.ι (y', b) = S.ι (y, b') := fun ⟨b', h⟩ ↦
        hy (Prod.ext_iff.1 (S.ι.injective h)).1
      rw [hxw, if_neg h]
  have hcone : x ∈ CliqueCone S.H := by
    refine ⟨x0, fun w w' hne hadj ↦ ?_⟩
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    rcases x3 w h1 with e | ⟨b, e⟩ <;> rcases x3 w' h2 with e' | ⟨b', e'⟩
    · exact hne (e.trans e'.symm)
    · rw [e, e'] at hadj
      exact hadj (hv b').symm
    · rw [e, e'] at hadj
      exact hadj (hv b)
    · rw [e, e'] at hadj hne
      exact hadj ((S.full _ _).2 ⟨fun h ↦ hne (congrArg S.ι h), Or.inl rfl⟩)
  have hom : ‖S.om y x‖ = 1 / 4 := by
    have h : S.om y x = ((1 / 4 : ℝ) : ℂ) := by
      apply Complex.ext
      · change 1 - x (S.ι (y, true)) - x (S.ι (y, false)) = 1 / 4
        rw [x2, x2]
        norm_num
      · change x (S.ι (y, true)) - x (S.ι (y, false)) = 0
        rw [x2, x2, sub_self]
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hom' : ∀ y', 1 / 4 ≤ ‖S.om y' x‖ := fun y' ↦ by
    by_cases hy : y' = y
    · exact (hom.symm.trans (by rw [hy])).le
    have hq : (1 / 4 : ℝ) ≤ 1 := by norm_num
    by_cases ht : S.ι (y', true) = v
    · have hf : S.ι (y', false) ≠ v := fun hf ↦
        Bool.noConfusion (show true = false from
          (Prod.ext_iff.1 (S.ι.injective (ht.trans hf.symm))).2)
      have h1 : (S.om y' x).im = 1 := by
        change x (S.ι (y', true)) - x (S.ι (y', false)) = 1
        rw [x4 y' hy, x4 y' hy, if_pos ht, if_neg hf, sub_zero]
      have h2 := Complex.abs_im_le_norm (S.om y' x)
      rw [h1, abs_one] at h2
      exact hq.trans h2
    · by_cases hf : S.ι (y', false) = v
      · have h1 : (S.om y' x).im = -1 := by
          change x (S.ι (y', true)) - x (S.ι (y', false)) = -1
          rw [x4 y' hy, x4 y' hy, if_neg ht, if_pos hf, zero_sub]
        have h2 := Complex.abs_im_le_norm (S.om y' x)
        rw [h1, abs_neg, abs_one] at h2
        exact hq.trans h2
      · have h1 : (S.om y' x).re = 1 := by
          change 1 - x (S.ι (y', true)) - x (S.ι (y', false)) = 1
          rw [x4 y' hy, x4 y' hy, if_neg ht, if_neg hf, sub_zero, sub_zero]
        have h2 := Complex.abs_re_le_norm (S.om y' x)
        rw [h1, abs_one] at h2
        exact hq.trans h2
  refine ⟨⟨x, ⟨hcone, xle⟩, hom', y, hom⟩, ?_⟩
  change ‖x‖ = 1
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ ?_
    rw [Real.norm_of_nonneg (x0 w)]
    exact xle w
  · calc (1 : ℝ) = ‖x v‖ := by rw [x1, norm_one]
      _ ≤ ‖x‖ := norm_le_pi_norm x v

/-- **At least one mirror meets `W`.** -/
theorem nonempty_mirror [Fintype V] [Nonempty V] [Fintype I] {Γ : Type} [Group Γ]
    (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ) (hI : 2 < Fintype.card I) :
    Nonempty (S.Mirror γ l) := by
  obtain ⟨x, hx⟩ := S.exists_boundary_Theta (Classical.arbitrary V) hI
  obtain ⟨r, hr⟩ := HalfCube.exists_iSup x.1
  have h1 : S.mir r x.1 = 0 :=
    (HalfCube.mir_eq_zero_iff (S.norm_le_one x.2.1) r).2 ⟨hx, hr⟩
  have h0 : S.phase γ l x ≠ 0 := norm_ne_zero_iff.1 (by
    rw [S.norm_phase]
    exact one_ne_zero)
  -- the time of the flow after which the point lies in `W`
  let s : ℝ := Complex.arg (S.phase γ l x)⁻¹ / (2 * Real.pi)
  have hs : turn s = (S.phase γ l x)⁻¹ := turn_arg (by rw [norm_inv, S.norm_phase, inv_one])
  have h2 : S.phase γ l (S.flowT s x) = 1 := by
    rw [S.phase_flowT, hs, inv_mul_cancel₀ h0]
  exact ⟨⟨r, (S.flowT s x).1, (S.mem_W_iff_phase γ l _).2 h2, (S.mir_flowT h1 s r).trans h1⟩⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical
