/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneAxis
public import QuaternionicCayleyMERigidity.Taut.Plane.Action
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Every isometry of the Cayley hyperbolic plane preserves the orientation

`det_fderiv_pos`: the derivative of an isometry of the Cayley hyperbolic plane has a positive
determinant at every point. This is known, because the isometry group is the connected group
`F₄(-20)`. The proof here does not use this. What it uses of the isometries is that they are
transitive on the sphere at infinity (`Model.exists_keeps_pole`).

Seen from a point and its image, the derivative is a linear isometry `T` of `W × V` that keeps the
form of the lines (`Model.keeps`). Such a `T` has a positive determinant (`Model.det_pos_of_keeps`):

* If `T` fixes the pole `(1, 0)`, then `T = (f, g)` with `g (k v) = f k · g v`. So
  `det g = det f · det t`, where `t` compares the multiplications by `g v` and by `v`, for a unit
  vector `v`. The vectors that are not zero form a connected set, so `det t` is positive, and
  `det T = det f ^ 2 · det t` (`Comp.det_mul_det_pos`).
* So for a point `ξ` of the sphere, all `T` that take the pole to `ξ` have the same sign. The `T` of
  each sign form a compact set, so the sphere is the union of two disjoint closed sets, one for each
  sign. The sphere is connected, and the identity has the sign `+1`.

This holds for the plane of every product that multiplies the norms, if `V` has dimension at least
2. For the real hyperbolic plane, where `V = ℝ`, it fails.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Module
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

/-- A linear map that keeps the norm has a determinant that is not zero. -/
theorem det_ne_zero_of_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F →ₗ[ℝ] F} (hT : ∀ v, ‖T v‖ = ‖v‖) : LinearMap.det T ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  have h1 : T v = 0 := LinearMap.mem_ker.1 hv
  have h2 := hT v
  rw [h1, norm_zero] at h2
  exact hv0 (norm_eq_zero.1 h2.symm)

/-- A linear map that keeps the norm keeps the inner product. -/
theorem inner_of_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : F →ₗ[ℝ] F} (hT : ∀ v, ‖T v‖ = ‖v‖) (v w : F) : ⟪T v, T w⟫ = ⟪v, w⟫ :=
  LinearIsometry.inner_map_map (⟨T, hT⟩ : F →ₗᵢ[ℝ] F) v w

/-! ### The sign of a pair of maps that keeps the product -/

namespace Comp

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : Comp W V)

/-- The multiplication by `v`, followed by the adjoint of the multiplication by `v₀`. -/
noncomputable def twist (v₀ v : V) : W →L[ℝ] W := (A.star v₀).comp (A.mul.flip v)

theorem twist_apply (v₀ v : V) (k : W) : A.twist v₀ v k = A.star v₀ (A.mul k v) := rfl

theorem star_mul_self (v : V) (k : W) : A.star v (A.mul k v) = ‖v‖ ^ 2 • k := by
  refine ext_inner_right ℝ fun l => ?_
  rw [A.inner_star, A.inner_mul_right, real_inner_smul_left, real_inner_comm k l, mul_comm]

theorem star_injective {v : V} (hv : v ≠ 0) {y y' : V} (h : A.star v y = A.star v y') :
    y = y' := by
  have h1 := A.norm_star v (y - y')
  rw [map_sub, h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1
    ((mul_eq_zero.1 h1.symm).resolve_left (norm_ne_zero_iff.2 hv)))

theorem det_twist_ne_zero {v₀ v : V} (h0 : v₀ ≠ 0) (hv : v ≠ 0) : (A.twist v₀ v).det ≠ 0 := by
  intro h
  obtain ⟨k, hk, hk0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  have h1 : A.star v₀ (A.mul k v) = A.star v₀ 0 := (LinearMap.mem_ker.1 hk).trans (map_zero _).symm
  have h2 := A.norm_mul k v
  rw [A.star_injective h0 h1, norm_zero] at h2
  exact (mul_ne_zero (norm_ne_zero_iff.2 hk0) (norm_ne_zero_iff.2 hv)) h2.symm

theorem det_twist_pos (hV : 1 < finrank ℝ V) {v₀ v : V} (h0 : ‖v₀‖ = 1) (hv : v ≠ 0) :
    0 < (A.twist v₀ v).det := by
  have h0' : v₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [h0]; exact one_ne_zero)
  have hc : Continuous fun u : V => (A.twist v₀ u).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp A.mul.flip.continuous)
  have h1 : (A.twist v₀ v₀).det = 1 := by
    have h2 : A.twist v₀ v₀ = ContinuousLinearMap.id ℝ W := ContinuousLinearMap.ext fun k => by
      rw [twist_apply, star_mul_self, h0, one_pow, one_smul, ContinuousLinearMap.id_apply]
    rw [h2]
    exact LinearMap.det_id
  have hs : IsPreconnected ({0}ᶜ : Set V) :=
    (isConnected_compl_singleton_of_one_lt_rank (one_lt_rank_of_one_lt_finrank hV)
      (0 : V)).isPreconnected
  by_contra h
  rw [not_lt] at h
  obtain ⟨u, hu, hu0⟩ := hs.intermediate_value (mem_compl_singleton_iff.2 hv)
    (mem_compl_singleton_iff.2 h0') hc.continuousOn ⟨h, zero_le_one.trans_eq h1.symm⟩
  exact A.det_twist_ne_zero h0' (mem_compl_singleton_iff.1 hu) hu0

/-- **Two maps that keep the product have determinants of the same sign.** -/
theorem det_mul_det_pos (hV : 1 < finrank ℝ V) {f : W →ₗ[ℝ] W} {g : V →ₗ[ℝ] V}
    (hf : LinearMap.det f ≠ 0) (hg : Function.Injective g)
    (h : ∀ k v, g (A.mul k v) = A.mul (f k) (g v)) :
    0 < LinearMap.det f * LinearMap.det g := by
  haveI : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (zero_lt_one.trans hV)
  obtain ⟨v₀, h0⟩ := exists_norm_eq V zero_le_one
  have h0' : v₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [h0]; exact one_ne_zero)
  have h1 : ∀ k, A.star v₀ (A.mul k v₀) = k := fun k => by
    rw [star_mul_self, h0, one_pow, one_smul]
  obtain ⟨e, he, he'⟩ : ∃ e : V ≃ₗ[ℝ] W, (∀ y, e y = A.star v₀ y) ∧
      ∀ k, e.symm k = A.mul k v₀ :=
    ⟨LinearEquiv.ofLinear (A.star v₀ : V →ₗ[ℝ] W) (A.mul.flip v₀ : W →ₗ[ℝ] V)
      (LinearMap.ext h1) (LinearMap.ext fun y => A.star_injective h0' (h1 (A.star v₀ y))),
      fun _ => rfl, fun _ => rfl⟩
  have h2 : (e : V →ₗ[ℝ] W) ∘ₗ g ∘ₗ (e.symm : W →ₗ[ℝ] V) =
      (A.twist v₀ (g v₀) : W →ₗ[ℝ] W) ∘ₗ f := LinearMap.ext fun k => by
    change e (g (e.symm k)) = A.star v₀ (A.mul (f k) (g v₀))
    rw [he, he', h]
  have h3 := LinearMap.det_conj g e
  rw [h2, LinearMap.det_comp] at h3
  have h4 : g v₀ ≠ 0 := fun h5 => h0' (hg (h5.trans (map_zero g).symm))
  have h5 := A.det_twist_pos hV h0 h4
  have h6 : LinearMap.det f * LinearMap.det g =
      (A.twist v₀ (g v₀)).det * LinearMap.det f ^ 2 := by
    rw [← h3]
    ring
  rw [h6]
  exact mul_pos h5 (sq_pos_of_ne_zero hf)

end Comp

/-! ### The linear isometries that keep the lines -/

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

variable (M) in
/-- The linear maps that keep the norm and the form of the lines. -/
def keeps : Set (E →L[ℝ] E) :=
  {T | (∀ v, ‖T v‖ = ‖v‖) ∧ ∀ p r, M.form (M.φ (T p)) (M.φ (T r)) = M.form (M.φ p) (M.φ r)}

theorem form_pole (r : E) : M.form (M.φ (M.pole : E)) (M.φ r) = ‖(M.φ r).1‖ ^ 2 := by
  rw [φ_pole]
  change ‖M.one‖ ^ 2 * ‖(M.φ r).1‖ ^ 2 + ‖(0 : V)‖ ^ 2 * ‖(M.φ r).2‖ ^ 2 +
    2 * ⟪M.mul M.one 0, M.mul (M.φ r).1 (M.φ r).2⟫ = _
  rw [map_zero, inner_zero_left, norm_zero, M.norm_one]
  ring

variable [FiniteDimensional ℝ E]

/-- A map that keeps the lines and fixes the pole has a positive determinant. -/
theorem det_pos_of_pole (hV : 1 < finrank ℝ V) {T : E →L[ℝ] E} (hT : T ∈ M.keeps)
    (hp : T (M.pole : E) = M.pole) : 0 < T.det := by
  haveI : FiniteDimensional ℝ (W × V) := M.φ.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℝ W := Module.Finite.of_surjective (LinearMap.fst ℝ W V)
    LinearMap.fst_surjective
  haveI : FiniteDimensional ℝ V := Module.Finite.of_surjective (LinearMap.snd ℝ W V)
    LinearMap.snd_surjective
  obtain ⟨hTn, hTf⟩ := hT
  -- the map keeps the norms of both coordinates
  have h1 : ∀ r, ‖(M.φ (T r)).1‖ = ‖(M.φ r).1‖ := fun r => by
    have h := hTf M.pole r
    rw [hp, form_pole, form_pole] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have h2 : ∀ r, ‖(M.φ (T r)).2‖ = ‖(M.φ r).2‖ := fun r => by
    have a := M.norm_sq_eq (T r)
    have b := M.norm_sq_eq r
    rw [hTn, b, h1] at a
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  -- the same map on pairs
  obtain ⟨S, hS, hdet⟩ : ∃ S : (W × V) →ₗ[ℝ] (W × V), (∀ w, S w = M.φ (T (M.φ.symm w))) ∧
      LinearMap.det S = T.det :=
    ⟨(M.φ.toLinearEquiv : E →ₗ[ℝ] W × V) ∘ₗ (T : E →ₗ[ℝ] E) ∘ₗ
      (M.φ.toLinearEquiv.symm : W × V →ₗ[ℝ] E), fun _ => rfl,
      LinearMap.det_conj (T : E →ₗ[ℝ] E) M.φ.toLinearEquiv⟩
  have s1 : ∀ w, ‖(S w).1‖ = ‖w.1‖ := fun w => by
    rw [hS, h1, ContinuousLinearEquiv.apply_symm_apply]
  have s2 : ∀ w, ‖(S w).2‖ = ‖w.2‖ := fun w => by
    rw [hS, h2, ContinuousLinearEquiv.apply_symm_apply]
  have sf : ∀ w w', M.form (S w) (S w') = M.form w w' := fun w w' => by
    rw [hS, hS, hTf, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have sp : S (M.one, 0) = (M.one, 0) := by
    rw [hS]
    exact (congrArg M.φ hp).trans M.φ_pole
  -- it is a pair of maps
  obtain ⟨f, hf⟩ : ∃ f : W →ₗ[ℝ] W, ∀ k, f k = (S (k, 0)).1 :=
    ⟨LinearMap.fst ℝ W V ∘ₗ S ∘ₗ LinearMap.inl ℝ W V, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : V →ₗ[ℝ] V, ∀ v, g v = (S (0, v)).2 :=
    ⟨LinearMap.snd ℝ W V ∘ₗ S ∘ₗ LinearMap.inr ℝ W V, fun _ => rfl⟩
  have hfg : ∀ k v, S (k, v) = (f k, g v) := fun k v => by
    have e : ((k, v) : W × V) = (k, 0) + (0, v) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    have a : (S (k, 0)).2 = 0 := norm_eq_zero.1 ((s2 _).trans norm_zero)
    have b : (S (0, v)).1 = 0 := norm_eq_zero.1 ((s1 _).trans norm_zero)
    rw [e, map_add, hf, hg]
    exact Prod.ext (by rw [Prod.fst_add, b, add_zero]) (by rw [Prod.snd_add, a, zero_add])
  have hSfg : S = LinearMap.prodMap f g := LinearMap.ext fun w => hfg w.1 w.2
  have hfn : ∀ k, ‖f k‖ = ‖k‖ := fun k => by rw [hf, s1]
  have hgn : ∀ v, ‖g v‖ = ‖v‖ := fun v => by rw [hg, s2]
  have hgi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun v hv => by
    have h := hgn v
    rw [hv, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  have hf1 : f M.one = M.one := by rw [hf, sp]
  -- the pair keeps the product
  have hmul : ∀ k v, g (M.mul k v) = M.mul (f k) (g v) := fun k v => by
    refine ext_inner_right ℝ fun u => ?_
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hgi u
    have h := sf (k, v) (M.one, w)
    rw [hfg, hfg, hf1] at h
    have h' : ‖f k‖ ^ 2 * ‖M.one‖ ^ 2 + ‖g v‖ ^ 2 * ‖g w‖ ^ 2 +
        2 * ⟪M.mul (f k) (g v), M.mul M.one (g w)⟫ = ‖k‖ ^ 2 * ‖M.one‖ ^ 2 +
        ‖v‖ ^ 2 * ‖w‖ ^ 2 + 2 * ⟪M.mul k v, M.mul M.one w⟫ := h
    rw [hfn, hgn, hgn, M.one_mul, M.one_mul] at h'
    rw [inner_of_norm hgn]
    linarith
  rw [← hdet, hSfg, LinearMap.det_prodMap]
  exact M.det_mul_det_pos hV (det_ne_zero_of_norm hfn) hgi hmul

omit [FiniteDimensional ℝ E] in
theorem isClosed_keeps : IsClosed M.keeps := by
  have h0 : ∀ v : E, Continuous fun T : E →L[ℝ] E => T v := fun v =>
    continuous_id.clm_apply continuous_const
  have h1 : ∀ v : E, Continuous fun T : E →L[ℝ] E => (M.φ (T v)).1 := fun v =>
    continuous_fst.comp (M.φ.continuous.comp (h0 v))
  have h2 : ∀ v : E, Continuous fun T : E →L[ℝ] E => (M.φ (T v)).2 := fun v =>
    continuous_snd.comp (M.φ.continuous.comp (h0 v))
  have h3 : ∀ v : E, Continuous fun T : E →L[ℝ] E => M.mul (M.φ (T v)).1 (M.φ (T v)).2 :=
    fun v => (M.mul.continuous.comp (h1 v)).clm_apply (h2 v)
  have h4 : ∀ p r : E, Continuous fun T : E →L[ℝ] E => M.form (M.φ (T p)) (M.φ (T r)) :=
    fun p r => ((((h1 p).norm.pow 2).mul ((h1 r).norm.pow 2)).add
      (((h2 p).norm.pow 2).mul ((h2 r).norm.pow 2))).add
        (continuous_const.mul ((h3 p).inner (𝕜 := ℝ) (h3 r)))
  have h5 : M.keeps = (⋂ v : E, {T : E →L[ℝ] E | ‖T v‖ = ‖v‖}) ∩
      ⋂ p : E, ⋂ r : E, {T : E →L[ℝ] E |
        M.form (M.φ (T p)) (M.φ (T r)) = M.form (M.φ p) (M.φ r)} := by
    ext T
    simp only [keeps, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [h5]
  exact (isClosed_iInter fun v => isClosed_eq (h0 v).norm continuous_const).inter
    (isClosed_iInter fun p => isClosed_iInter fun r => isClosed_eq (h4 p r) continuous_const)

theorem isCompact_keeps : IsCompact M.keeps := by
  haveI : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  refine isCompact_of_isClosed_isBounded isClosed_keeps
    (isBounded_iff_forall_norm_le.2 ⟨1, fun T hT => ?_⟩)
  exact T.opNorm_le_bound zero_le_one fun v => ((hT.1 v).trans (one_mul _).symm).le

/-- The quotient of two maps that keep the lines keeps them too. -/
theorem exists_comp_eq {T T' : E →L[ℝ] E} (hT : T ∈ M.keeps) (hT' : T' ∈ M.keeps) :
    ∃ R ∈ M.keeps, T'.comp R = T := by
  obtain ⟨B, hB⟩ : ∃ B : E ≃ₗᵢ[ℝ] E, ∀ v, B v = T' v :=
    ⟨LinearIsometry.toLinearIsometryEquiv ⟨(T' : E →ₗ[ℝ] E), hT'.1⟩ rfl, fun _ => rfl⟩
  have h1 : ∀ v, T' (B.symm v) = v := fun v => by rw [← hB, B.apply_symm_apply]
  refine ⟨(B.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp T, ⟨fun v => ?_, fun p r => ?_⟩,
    ContinuousLinearMap.ext fun v => h1 (T v)⟩
  · change ‖B.symm (T v)‖ = ‖v‖
    rw [B.symm.norm_map, hT.1]
  · change M.form (M.φ (B.symm (T p))) (M.φ (B.symm (T r))) = _
    rw [← hT'.2, h1, h1, hT.2]

/-- The maps that keep the lines are transitive on the sphere. -/
theorem exists_keeps_pole (ξ : Bary.Boundary E) : ∃ T ∈ M.keeps, T (M.pole : E) = ξ := by
  haveI := isPretransitive_boundary (M := M)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M.Isom M.pole ξ
  obtain ⟨A, -, hA, hq⟩ := exists_linear_of_fix (g * M.tra (act g⁻¹ 0))
    (by rw [act_mul, act_tra_zero, act_act_inv])
  refine ⟨(A.toContinuousLinearEquiv : E →L[ℝ] E), ⟨A.norm_map, fun p r => ?_⟩, ?_⟩
  · change M.form (M.φ (A p)) (M.φ (A r)) = _
    have h := hq p r
    rw [M.q_eq, M.q_eq, A.inner_map_map] at h
    linarith
  · change A (M.pole : E) = ξ
    rw [← hA, mul_smul, tra_smul_pole, hg]

/-- **A linear map that keeps the norm and the lines has a positive determinant.** -/
theorem det_pos_of_keeps (hV : 1 < finrank ℝ V) {T : E →L[ℝ] E} (hT : T ∈ M.keeps) :
    0 < T.det := by
  haveI : FiniteDimensional ℝ (W × V) := M.φ.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℝ W := Module.Finite.of_surjective (LinearMap.fst ℝ W V)
    LinearMap.fst_surjective
  haveI : FiniteDimensional ℝ V := Module.Finite.of_surjective (LinearMap.snd ℝ W V)
    LinearMap.snd_surjective
  have hE : 1 < finrank ℝ E := by
    rw [M.φ.toLinearEquiv.finrank_eq, finrank_prod]
    omega
  by_contra hneg
  rw [not_lt] at hneg
  have hev : Continuous fun R : E →L[ℝ] E => R (M.pole : E) :=
    continuous_id.clm_apply continuous_const
  have hd : Continuous fun R : E →L[ℝ] E => R.det := ContinuousLinearMap.continuous_det
  -- the images of the two signs are closed
  have hc1 : IsClosed ((fun R : E →L[ℝ] E => R (M.pole : E)) '' (M.keeps ∩ {R | R.det ≤ 0})) :=
    ((isCompact_keeps.inter_right (isClosed_le hd continuous_const)).image hev).isClosed
  have hc2 : IsClosed ((fun R : E →L[ℝ] E => R (M.pole : E)) '' (M.keeps ∩ {R | 0 ≤ R.det})) :=
    ((isCompact_keeps.inter_right (isClosed_le continuous_const hd)).image hev).isClosed
  have hs : IsPreconnected (sphere (0 : E) 1) :=
    (isConnected_sphere (one_lt_rank_of_one_lt_finrank hE) 0 zero_le_one).isPreconnected
  have hmem : ∀ R ∈ M.keeps, R (M.pole : E) ∈ sphere (0 : E) 1 := fun R hR =>
    mem_sphere_zero_iff_norm.2 ((hR.1 _).trans (norm_eq_of_mem_sphere M.pole))
  have hid : ContinuousLinearMap.id ℝ E ∈ M.keeps := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hid0 : (0 : ℝ) ≤ (ContinuousLinearMap.id ℝ E).det :=
    zero_le_one.trans_eq LinearMap.det_id.symm
  obtain ⟨x, -, ⟨R, ⟨hR, hR0⟩, hRx⟩, ⟨R', ⟨hR', hR0'⟩, hRx'⟩⟩ :=
    isPreconnected_closed_iff.1 hs _ _ hc1 hc2
      (fun x hx => by
        obtain ⟨R, hR, hRx⟩ := exists_keeps_pole (M := M) ⟨x, hx⟩
        rcases le_total R.det 0 with h | h
        · exact Or.inl ⟨R, ⟨hR, h⟩, hRx⟩
        · exact Or.inr ⟨R, ⟨hR, h⟩, hRx⟩)
      ⟨_, hmem T hT, T, ⟨hT, hneg⟩, rfl⟩ ⟨_, hmem _ hid, _, ⟨hid, hid0⟩, rfl⟩
  -- two maps of different signs do not agree at the pole
  obtain ⟨Q, hQ, hQe⟩ := exists_comp_eq hR hR'
  have h1 : Q (M.pole : E) = M.pole := by
    have h2 : R' (Q (M.pole : E)) = R' M.pole := by
      have h3 : R' (Q (M.pole : E)) = R M.pole := congrArg (fun B : E →L[ℝ] E => B M.pole) hQe
      exact h3.trans (hRx.trans hRx'.symm)
    have h4 := hR'.1 (Q (M.pole : E) - M.pole)
    rw [map_sub, h2, sub_self, norm_zero] at h4
    exact sub_eq_zero.1 (norm_eq_zero.1 h4.symm)
  have h2 : R'.det * Q.det = R.det :=
    (LinearMap.det_comp _ _).symm.trans (congrArg ContinuousLinearMap.det hQe)
  have h3 : 0 ≤ R.det := h2 ▸ mul_nonneg hR0' (det_pos_of_pole hV hQ h1).le
  exact det_ne_zero_of_norm (T := (R : E →ₗ[ℝ] E)) hR.1 (le_antisymm hR0 h3)

/-! ### The derivative of an isometry -/

/-- **An isometry of the plane preserves the orientation**, if `V` has dimension at least 2. -/
theorem det_fderiv_pos_of_dst (hV : 1 < finrank ℝ V) {f : E → E}
    (hf : ∀ y z, M.dst (f y) (f z) = M.dst y z) (y : E) : 0 < (fderiv ℝ f y).det := by
  -- seen from `y` and from its image, the map is linear
  have hy := norm_pt_lt y
  have hG := ((isIso_of_dst hf).comp (isIso_mot (norm_mot_zero (M := M) hy))).mot_comp
    (norm_pt_lt (f y))
  have h : ∀ w z, M.mot (M.mot (pt y) 0) w = pt z →
      M.mot (pt (f y)) (pt (f (ofPt (M.mot (M.mot (pt y) 0) w)))) =
        M.mot (pt (f y)) (pt (f z)) := fun w z hw => by rw [hw, ofPt_pt]
  obtain ⟨A, hA, hF⟩ := hG.exists_linear
    ((h 0 y (mot_inv_zero hy)).trans (mot_self (norm_pt_lt (f y))))
  have hA' : (fun z => M.mot (pt (f y)) (pt (f z))) = fun z => A (M.mot (pt y) (pt z)) :=
    funext fun z => (h (M.mot (pt y) (pt z)) z (mot_inv_mot hy (norm_pt_lt z).le)).symm.trans
      (hA (M.mot (pt y) (pt z)) (norm_mot_pt_lt y z))
  -- so its derivative is this linear map, in the frames
  have h1 : HasFDerivAt (fun z => M.mot (pt (f y)) (pt (f z)))
      ((M.fr (f y)).comp (fderiv ℝ f y)) y :=
    HasFDerivAt.comp (g := fun z => M.mot (pt (f y)) (pt z)) (f := f) y (hasFDerivAt_fr (f y))
      ((contDiff_of_dst hf).differentiable one_ne_zero y).hasFDerivAt
  have h2 : HasFDerivAt (fun z => A (M.mot (pt y) (pt z)))
      ((A.toContinuousLinearEquiv : E →L[ℝ] E).comp (M.fr y)) y :=
    HasFDerivAt.comp (g := A) (f := fun z => M.mot (pt y) (pt z)) y
      (A.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt (hasFDerivAt_fr y)
  rw [hA'] at h1
  have h3 : (M.fr (f y)).det * (fderiv ℝ f y).det =
      (A.toContinuousLinearEquiv : E →L[ℝ] E).det * (M.fr y).det :=
    (LinearMap.det_comp _ _).symm.trans
      ((congrArg ContinuousLinearMap.det (h1.unique h2)).trans (LinearMap.det_comp _ _))
  have h4 : 0 < (A.toContinuousLinearEquiv : E →L[ℝ] E).det :=
    det_pos_of_keeps (M := M) hV ⟨A.norm_map, hF⟩
  have h5 := mul_pos h4 (det_fr_pos (M := M) y)
  rw [← h3] at h5
  exact (mul_pos_iff_of_pos_left (det_fr_pos (f y))).1 h5

end Model

/-! ### The Cayley plane -/

/-- **Every isometry of the Cayley hyperbolic plane preserves the orientation.** -/
theorem det_fderiv_pos [MeasurableSpace Cayley.Octo.Tangent] [BorelSpace Cayley.Octo.Tangent]
    {f : Cayley.Octo.Tangent → Cayley.Octo.Tangent}
    (hf : ∀ y z, cayleyPlane.dist (f y) (f z) = cayleyPlane.dist y z) (y : Cayley.Octo.Tangent) :
    0 < (fderiv ℝ f y).det :=
  Model.det_fderiv_pos_of_dst (M := cayleyModel) (by rw [Cayley.Octo.finrank_octonion]; norm_num)
    hf y

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
