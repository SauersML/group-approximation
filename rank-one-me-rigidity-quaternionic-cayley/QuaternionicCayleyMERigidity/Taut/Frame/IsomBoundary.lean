/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.IsomHyp
public import QuaternionicCayleyMERigidity.Taut.Model.Geodesic

/-!
# The isometry group of hyperbolic space acts on the boundary

The group of the hyperbolic form acts on the boundary by a formula. Here the action is extended to all
isometries of `Hyp K n`, also those that do not come from a matrix. A boundary point is determined by
its Busemann function, and for an isometry `g` the point `g • ξ` is the one with
`buse (g • ξ) (g y) = buse ξ y + constant`.

That there is such a point: after a motion of the group we can assume that `g` fixes the centre. Then
`g` maps the ray from the centre to `ξ` onto the ray to a point `η`. So `‖1 - t (ξ* y)‖` and
`‖1 - t (η* g y)‖` are equal if `t` is the hyperbolic tangent of a positive number. Their squares are
polynomials in `t` of degree 2 with the same constant term. Two values of `t` are enough to see that
they are equal for `t = 1`, too, and this is the equation of the Busemann functions.

The action is continuous in both variables together and transitive.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open Topology
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem Bdry.nontrivial (ξ : Bdry K n) : Nontrivial (V K n) :=
  ⟨⟨ξ, 0, fun h => by
    have h1 := ξ.norm_eq
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩

theorem inner_one_sub_smul_le (ξ y : V K n) (s : ℝ) : 1 - s * ⟪ξ, y⟫ ≤ ‖1 - s • hdot ξ y‖ := by
  have h1 := abs_inner_one_le (1 - s • hdot ξ y)
  rw [inner_sub_right, real_inner_smul_right, inner_one_hdot, real_inner_self_eq_norm_sq,
    norm_one, one_pow] at h1
  exact (le_abs_self _).trans h1

/-- The case of equality in the triangle inequality. -/
theorem Bdry.eq_of_norm_one_sub_le {ξ η : Bdry K n} {s : ℝ} (hs : 0 < s)
    (h : ‖1 - s • hdot (ξ : V K n) η‖ ≤ 1 - s) : ξ = η := by
  have h1 := (inner_one_sub_smul_le (ξ : V K n) η s).trans h
  have h2 : 1 ≤ ⟪(ξ : V K n), η⟫ := le_of_mul_le_mul_left (by linarith) hs
  have h3 : ‖(ξ : V K n) - η‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, ξ.norm_eq, η.norm_eq, one_pow]
    linarith
  exact Bdry.ext (sub_eq_zero.1 (norm_eq_zero.1
    ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _)))))

theorem tanh_pos_of_pos {a : ℝ} (ha : 0 < a) : 0 < Real.tanh a := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 ha) (Real.cosh_pos a)

theorem tanh_mul_cosh (a : ℝ) : Real.tanh a * Real.cosh a = Real.sinh a := by
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos a).ne']

theorem cosh_dist_geo (ξ : Bdry K n) (a : ℝ) (y : Hyp K n) : Real.cosh (dist (geo ξ a) y) =
    ‖1 - Real.tanh a • hdot (ξ : V K n) y‖ * (Real.cosh a * ch (y : V K n)) := by
  rw [Hyp.cosh_dist_eq, coshD, ch_geo, val_geo, hdot_smul_left]

theorem dist_zero_geo (ξ : Bdry K n) {a : ℝ} (ha : 0 ≤ a) : dist 0 (geo ξ a) = a := by
  have h := dist_geo ξ 0 a
  rwa [geo_zero, zero_sub, abs_neg, abs_of_nonneg ha] at h

/-- Two rays from the centre whose points have the distance of points on one ray are equal. -/
theorem eq_of_dist_geo {ξ η : Bdry K n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : dist (geo ξ a) (geo η b) = |a - b|) : ξ = η := by
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have h1 : Real.cosh (dist (geo ξ a) (geo η b)) = Real.cosh (a - b) := by rw [h, Real.cosh_abs]
  rw [cosh_dist_geo, ch_geo, val_geo, hdot_smul_right, smul_smul, Real.cosh_sub] at h1
  refine Bdry.eq_of_norm_one_sub_le (mul_pos (tanh_pos_of_pos ha) (tanh_pos_of_pos hb)) (le_of_eq ?_)
  refine mul_right_cancel₀ (mul_pos hca hcb).ne' (h1.trans ?_)
  rw [← tanh_mul_cosh a, ← tanh_mul_cosh b]
  ring

/-- A boundary point is determined by its Busemann function. -/
theorem buse_injective {ξ η : Bdry K n} (h : ∀ y : Hyp K n, buse ξ y = buse η y) : ξ = η := by
  have hc := Real.cosh_pos 1
  have h1 : Real.exp (buse ξ (geo η 1)) = Real.exp (-1) := by rw [h, buse_geo]
  rw [exp_buse, ch_geo, val_geo, hdot_smul_right, ← Real.cosh_sub_sinh] at h1
  refine Bdry.eq_of_norm_one_sub_le (tanh_pos_of_pos one_pos) (le_of_eq ?_)
  refine mul_right_cancel₀ hc.ne' (h1.trans ?_)
  rw [sub_mul, one_mul, tanh_mul_cosh]

/-- Two quadratic functions `‖1 - t p‖ ^ 2` and `‖1 - t q‖ ^ 2` that agree at two places agree
at `1`. -/
theorem norm_one_sub_eq_of_two {p q : K} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    (h1 : ‖1 - s • p‖ = ‖1 - s • q‖) (h2 : ‖1 - t • p‖ = ‖1 - t • q‖) : ‖1 - p‖ = ‖1 - q‖ := by
  have e : ∀ (r : ℝ) (z : K), ‖1 - r • z‖ ^ 2 = 1 - 2 * (r * ⟪(1 : K), z⟫) + r ^ 2 * ‖z‖ ^ 2 := by
    intro r z
    rw [norm_one_sub_sq, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have g1 := congrArg (fun x : ℝ => x ^ 2) h1
  have g2 := congrArg (fun x : ℝ => x ^ 2) h2
  simp only [e] at g1 g2
  have k1 : 2 * (⟪(1 : K), q⟫ - ⟪(1 : K), p⟫) + s * (‖p‖ ^ 2 - ‖q‖ ^ 2) = 0 :=
    (mul_eq_zero.1 (by linear_combination g1 :
      s * (2 * (⟪(1 : K), q⟫ - ⟪(1 : K), p⟫) + s * (‖p‖ ^ 2 - ‖q‖ ^ 2)) = 0)).resolve_left hs
  have k2 : 2 * (⟪(1 : K), q⟫ - ⟪(1 : K), p⟫) + t * (‖p‖ ^ 2 - ‖q‖ ^ 2) = 0 :=
    (mul_eq_zero.1 (by linear_combination g2 :
      t * (2 * (⟪(1 : K), q⟫ - ⟪(1 : K), p⟫) + t * (‖p‖ ^ 2 - ‖q‖ ^ 2)) = 0)).resolve_left ht
  have k3 : ‖p‖ ^ 2 - ‖q‖ ^ 2 = 0 :=
    (mul_eq_zero.1 (by linear_combination k1 - k2 :
      (s - t) * (‖p‖ ^ 2 - ‖q‖ ^ 2) = 0)).resolve_left (sub_ne_zero.2 hst)
  rw [k3, mul_zero, add_zero] at k1
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_one_sub_sq, norm_one_sub_sq]
  linarith

/-! ### The image of a boundary point under an isometry -/

theorem exists_map_of_fixes (g : Hyp K n ≃ᵢ Hyp K n) (hg : g 0 = 0) (ξ : Bdry K n) :
    ∃ η : Bdry K n, ∀ y, buse η (g y) = buse ξ y := by
  haveI := ξ.nontrivial
  have hd : ∀ y, dist 0 (g y) = dist 0 y := fun y => by
    have h := g.dist_eq 0 y
    rwa [hg] at h
  have hch : ∀ y : Hyp K n, ch (g y : V K n) = ch (y : V K n) := fun y => by
    rw [← Hyp.cosh_dist_zero, ← Hyp.cosh_dist_zero, hd]
  obtain ⟨η, hη⟩ := exists_geo (g (geo ξ 1))
  obtain ⟨ζ, hζ⟩ := exists_geo (g (geo ξ 2))
  rw [hd, dist_zero_geo ξ zero_le_one] at hη
  rw [hd, dist_zero_geo ξ zero_le_two] at hζ
  have hζη : ζ = η :=
    eq_of_dist_geo two_pos one_pos (by rw [hζ, hη, g.dist_eq, dist_geo])
  rw [hζη] at hζ
  refine ⟨η, fun y => ?_⟩
  have key : ∀ a : ℝ, geo η a = g (geo ξ a) →
      ‖1 - Real.tanh a • hdot (η : V K n) (g y)‖ = ‖1 - Real.tanh a • hdot (ξ : V K n) y‖ := by
    intro a ha
    have h1 : Real.cosh (dist (geo η a) (g y)) = Real.cosh (dist (geo ξ a) y) := by
      rw [ha, g.dist_eq]
    rw [cosh_dist_geo, cosh_dist_geo, hch] at h1
    exact mul_right_cancel₀ (mul_pos (Real.cosh_pos a) (ch_pos y.norm_lt)).ne' h1
  have hne : Real.tanh 1 ≠ Real.tanh 2 := fun h => by
    have h1 : geo ξ 1 = geo ξ 2 := Hyp.ext (by rw [val_geo, val_geo, h])
    have h2 := dist_zero_geo ξ (zero_le_one (α := ℝ))
    rw [h1, dist_zero_geo ξ zero_le_two] at h2
    norm_num at h2
  rw [buse_eq_log, buse_eq_log, hch, norm_one_sub_eq_of_two (tanh_pos_of_pos one_pos).ne'
    (tanh_pos_of_pos two_pos).ne' hne (key 1 hη) (key 2 hζ)]

theorem exists_map (g : Hyp K n ≃ᵢ Hyp K n) (ξ : Bdry K n) :
    ∃ η : Bdry K n, ∀ y, buse η (g y) = buse ξ y + buse η (g 0) := by
  obtain ⟨η, hη⟩ := exists_map_of_fixes (IsometryEquiv.constSMul (boost (g 0))⁻¹ * g)
    (boost_inv_smul (g 0)) ξ
  refine ⟨boost (g 0) • η, fun y => ?_⟩
  have h1 := buse_smul (boost (g 0)) η ((boost (g 0))⁻¹ • g y)
  have h2 : buse η ((boost (g 0))⁻¹ • g y) = buse ξ y := hη y
  rwa [smul_inv_smul, h2, boost_smul_zero] at h1

theorem map_unique {g : Hyp K n ≃ᵢ Hyp K n} {ξ η η' : Bdry K n} {C C' : ℝ}
    (h : ∀ y, buse η (g y) = buse ξ y + C) (h' : ∀ y, buse η' (g y) = buse ξ y + C') : η = η' := by
  have h1 : ∀ z, buse η z - C = buse η' z - C' := fun z => by
    have a := h (g⁻¹ z)
    have b := h' (g⁻¹ z)
    rw [IsometryEquiv.apply_inv_self] at a b
    linarith
  have h2 := h1 0
  rw [buse_zero, buse_zero] at h2
  exact buse_injective fun z => by
    have h3 := h1 z
    linarith

noncomputable instance : SMul (Hyp K n ≃ᵢ Hyp K n) (Bdry K n) :=
  ⟨fun g ξ => (exists_map g ξ).choose⟩

/-- An isometry changes a Busemann function by a constant. -/
theorem buse_isom_smul (g : Hyp K n ≃ᵢ Hyp K n) (ξ : Bdry K n) (y : Hyp K n) :
    buse (g • ξ) (g y) = buse ξ y + buse (g • ξ) (g 0) := (exists_map g ξ).choose_spec y

theorem isom_smul_eq {g : Hyp K n ≃ᵢ Hyp K n} {ξ η : Bdry K n} {C : ℝ}
    (h : ∀ y, buse η (g y) = buse ξ y + C) : g • ξ = η := map_unique (buse_isom_smul g ξ) h

noncomputable instance : MulAction (Hyp K n ≃ᵢ Hyp K n) (Bdry K n) where
  one_smul ξ := isom_smul_eq (C := 0) fun y => (add_zero _).symm
  mul_smul g h ξ := isom_smul_eq (C := buse (h • ξ) (h 0) + buse (g • h • ξ) (g 0)) fun y => by
    change buse (g • h • ξ) (g (h y)) = _
    rw [buse_isom_smul g, buse_isom_smul h, add_assoc]

/-- On the boundary, too, the isometry `x ↦ g • x` acts as the element `g` of the group. -/
theorem constSMul_smul (g : hypGroup K n) (ξ : Bdry K n) :
    (IsometryEquiv.constSMul g : Hyp K n ≃ᵢ Hyp K n) • ξ = g • ξ :=
  isom_smul_eq fun y => buse_smul g ξ y

theorem buse_isom_smul_eq (g : Hyp K n ≃ᵢ Hyp K n) (ξ : Bdry K n) (z : Hyp K n) :
    buse (g • ξ) z = buse ξ (g⁻¹ z) - buse ξ (g⁻¹ 0) := by
  have a := buse_isom_smul g ξ (g⁻¹ z)
  have b := buse_isom_smul g ξ (g⁻¹ 0)
  rw [IsometryEquiv.apply_inv_self] at a b
  rw [buse_zero] at b
  linarith

/-! ### Continuity and transitivity -/

theorem isInducing_buse : IsInducing fun (ξ : Bdry K n) (y : Hyp K n) => buse ξ y := by
  have hc : Continuous fun (ξ : Bdry K n) (y : Hyp K n) => buse ξ y :=
    continuous_pi fun y => (continuous_buse (K := K) (n := n)).comp' (f := fun ξ => (ξ, y))
      (continuous_id.prodMk continuous_const)
  exact (hc.isClosedEmbedding fun ξ η h => buse_injective fun y => congrFun h y).isInducing

instance : ContinuousSMul (Hyp K n ≃ᵢ Hyp K n) (Bdry K n) := by
  refine ⟨isInducing_buse.continuous_iff.2 (continuous_pi fun z => ?_)⟩
  have h : ∀ w : Hyp K n, Continuous fun p : (Hyp K n ≃ᵢ Hyp K n) × Bdry K n =>
      buse p.2 (p.1⁻¹ w) := fun w =>
    (continuous_buse (K := K) (n := n)).comp'
      (f := fun p : (Hyp K n ≃ᵢ Hyp K n) × Bdry K n => (p.2, p.1⁻¹ w))
      (continuous_snd.prodMk
        ((IsomGroup.continuous_eval w).comp (continuous_inv.comp continuous_fst)))
  exact ((h z).sub (h 0)).congr fun p => (buse_isom_smul_eq p.1 p.2 z).symm

/-- The opposite point. -/
instance : Neg (Bdry K n) := ⟨fun ξ => Bdry.mk (-(ξ : V K n)) (by rw [norm_neg, ξ.norm_eq])⟩

@[simp] theorem Bdry.val_neg (ξ : Bdry K n) : ((-ξ : Bdry K n) : V K n) = -(ξ : V K n) := rfl

/-- Any two boundary points are exchanged by an isometry that keeps pairs of opposite points. -/
theorem exists_isom_smul_eq (ξ η : Bdry K n) :
    ∃ h : Hyp K n ≃ᵢ Hyp K n, h • ξ = η ∧ ∀ ω : Bdry K n, h • (-ω) = -(h • ω) := by
  rcases eq_or_ne (ξ : V K n) η with he | he
  · exact ⟨1, by rw [one_smul, Bdry.ext he], fun ω => by rw [one_smul, one_smul]⟩
  obtain ⟨hc, hv⟩ := quasiRefl_data (ξ.norm_eq.trans η.norm_eq.symm) he
  obtain ⟨h, hh⟩ := exists_isometryEquiv_quasiRefl hc hv
  have key : ∀ ω : Bdry K n, ((h • ω : Bdry K n) : V K n) =
      quasiRefl ((ξ : V K n) - (η : V K n)) (hdot ((ξ : V K n) - (η : V K n)) (ξ : V K n))
        (ω : V K n) := by
    intro ω
    have h1 : h • ω = Bdry.mk _ ((norm_quasiRefl hc hv (ω : V K n)).trans ω.norm_eq) := by
      refine isom_smul_eq (C := 0) fun y => ?_
      rw [add_zero, buse_eq_log, buse_eq_log, hh, Bdry.val_mk, hdot_quasiRefl hc hv, ch, ch,
        norm_quasiRefl hc hv]
    rw [h1, Bdry.val_mk]
  refine ⟨h, Bdry.ext ((key ξ).trans (quasiRefl_apply_left hc)), fun ω => Bdry.ext ?_⟩
  rw [key, Bdry.val_neg, Bdry.val_neg, key, quasiRefl_neg]

instance : MulAction.IsPretransitive (Hyp K n ≃ᵢ Hyp K n) (Bdry K n) :=
  ⟨fun ξ η => (exists_isom_smul_eq ξ η).imp fun _ h => h.1⟩

end QuaternionicCayleyMERigidity.Lib.Taut
