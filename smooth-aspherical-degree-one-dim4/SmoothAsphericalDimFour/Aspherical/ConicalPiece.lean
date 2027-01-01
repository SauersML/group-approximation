/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.AcyclicCovering
public import SmoothAsphericalDimFour.Aspherical.ChamberCover
public import SmoothAsphericalDimFour.Aspherical.Conical
public import SmoothAsphericalDimFour.Aspherical.Exchange

/-!
# The universal covering after the exchange of a conical neighbourhood

Let the conical space `O` be an open part of `W` by `i`, and of `Circle × S` by `i'`.  The space
`IsConical.Exchange` arises from `W` if the core of `O` is taken out, and the complement of the core
in `Circle × S` is glued in by the flip.  This file applies `exchange_cover` to it.

* The old piece is `O`.  It has the infinite cyclic covering `IsConical.Cover`, the pairs `(t, x)`
  such that `exp t` is the angle of the point `0 • x` of the core.  The angle does not change along
  the rays, so the flip acts on `Cover` too.  By `exists_shift` the angle of `i' x` itself differs
  from it by a real number `δ x`, and so `Cover` is an open part of `ℝ × S` (`coverHomeo`).
* The new piece is the complement of the core in `Circle × S`, with the covering
  `IsConical.NewCover` in `ℝ × S`.
* `Thin` is the common part of the two coverings.  It is path connected (`pathConnectedSpace_thin`),
  because two path connected open sets that cover the simply connected space `ℝ × S` have a path
  connected intersection (`isPathConnected_inter`).
* `exists_core_lift` and `exists_cover_lift`: on `Cover` the classifying map of `W` lifts to
  `StepFun Q`, compatible with an injective homomorphism `ℤ → Q`.  First it is lifted over the core,
  where the universal covering of the core gives it, and then along the rays.
* `exists_new_lift`: on `NewCover` it lifts because this space is simply connected.  The
  homomorphism `ℤ → Q` is again injective, since both lifts can be compared on `Thin`.

`IsConical.exchange_cover` is the result: the covering of the new space that belongs to its
classifying map is simply connected and has no homology in positive degrees.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

open CategoryTheory.Limits Set Topology
open SmoothAsphericalDimFour.Construction
open SmoothAsphericalDimFour.Construction.Detect (StepFun Cls proj proj_smul isCoveringMap_proj
  isQuotientCoveringMap_proj)
open scoped unitInterval NNReal

noncomputable section

/-! ## 1. Two open sets in a simply connected space -/

/-- **Two path connected open sets that cover a simply connected space have a path connected
intersection.**  Otherwise there is a transport that is trivial on the loops of both sets, but not
on a loop that goes through two components of the intersection. -/
theorem isPathConnected_inter {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hU' : IsPathConnected U)
    (hV' : IsPathConnected V) : IsPathConnected (U ∩ V) := by
  classical
  obtain ⟨a, -, haU, haV⟩ := isPreconnected_univ U V hU hV hUV.symm.subset
    ⟨_, mem_univ _, hU'.nonempty.some_mem⟩ ⟨_, mem_univ _, hV'.nonempty.some_mem⟩
  refine ⟨a, ⟨haU, haV⟩, fun {b} hb ↦ Classical.byContradiction fun hab ↦ ?_⟩
  -- the component of `a` in the intersection
  obtain ⟨g, hg⟩ : ∃ g : X → ℤˣ, ∀ z, g z = if JoinedIn (U ∩ V) a z then -1 else 1 :=
    ⟨_, fun _ ↦ rfl⟩
  have hg' : ∀ x y : X, JoinedIn (U ∩ V) x y → g x = g y := fun x y h ↦ by
    have h1 : JoinedIn (U ∩ V) a x ↔ JoinedIn (U ∩ V) a y :=
      ⟨fun h' ↦ h'.trans h, fun h' ↦ h'.trans h.symm⟩
    exact (hg x).trans ((if_congr h1 rfl rfl).trans (hg y).symm)
  have hcompat : ∀ (x y : X) (p : Path x y) (h₁ : ∀ t, p t ∈ U) (h₂ : ∀ t, p t ∈ V),
      (Transport.ofPotential fun z : U ↦ g z).hol (within p h₁) =
        (Transport.ofPotential fun _ : V ↦ (1 : ℤˣ)).hol (within p h₂) := fun x y p h₁ h₂ ↦ by
    change (g x)⁻¹ * g y = (1 : ℤˣ)⁻¹ * 1
    rw [hg' x y ⟨p, fun t ↦ ⟨h₁ t, h₂ t⟩⟩]
    exact (inv_mul_cancel (g y)).trans (inv_mul_cancel (1 : ℤˣ)).symm
  obtain ⟨T, hT, -⟩ := gluesOverCover X ℤˣ Bool (fun i ↦ cond i U V)
    (by
      rintro (_ | _)
      · exact hV
      · exact hU)
    (fun z ↦ by
      have hz : z ∈ U ∪ V := by
        rw [hUV]
        exact mem_univ z
      rcases hz with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
    (fun i ↦ Bool.rec (motive := fun i ↦ Transport ↥(cond i U V) ℤˣ)
      (Transport.ofPotential fun _ : V ↦ (1 : ℤˣ)) (Transport.ofPotential fun z : U ↦ g z) i)
    (by
      rintro (_ | _) (_ | _) x y p h₁ h₂
      · rfl
      · exact (hcompat x y p h₂ h₁).symm
      · exact hcompat x y p h₁ h₂
      · rfl)
  have hTU : T.comap (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) =
      Transport.ofPotential fun z : U ↦ g z := hT true
  have hTV : T.comap (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, X)) =
      Transport.ofPotential fun _ : V ↦ (1 : ℤˣ) := hT false
  -- from `a` to `b` in `U`, and in `V`
  obtain ⟨γ, hγ⟩ := hU'.joinedIn a haU b hb.1
  obtain ⟨γ', hγ'⟩ := hV'.joinedIn a haV b hb.2
  have h1 : T.hol ((within γ hγ).map continuous_subtypeVal) = (g a)⁻¹ * g b :=
    congrArg (fun R : Transport U ℤˣ ↦ R.hol (within γ hγ)) hTU
  have h2 : T.hol ((within γ' hγ').map continuous_subtypeVal) = (1 : ℤˣ)⁻¹ * 1 :=
    congrArg (fun R : Transport V ℤˣ ↦ R.hol (within γ' hγ')) hTV
  have h3 : (g a)⁻¹ * g b = (1 : ℤˣ)⁻¹ * 1 :=
    h1.symm.trans ((T.hol_congr (SimplyConnectedSpace.paths_homotopic _ _)).trans h2)
  have h0 : JoinedIn (U ∩ V) a a := JoinedIn.refl ⟨haU, haV⟩
  have h4 : g a = -1 := (hg a).trans (if_pos h0)
  have h5 : g b = 1 := (hg b).trans (if_neg hab)
  rw [h4, h5] at h3
  exact absurd h3 (by decide)

/-! ## 2. Sets over the circle -/

section Unroll

variable {S : Type} [TopologicalSpace S]

theorem isLocalHomeomorph_exp_prod :
    IsLocalHomeomorph fun z : ℝ × S ↦ (Circle.exp z.1, z.2) := fun z ↦ by
  obtain ⟨e, he, h⟩ := isLocalHomeomorph_circleExp z.1
  exact ⟨e.prod (OpenPartialHomeomorph.refl S), ⟨he, mem_univ z.2⟩,
    funext fun w ↦ Prod.ext (congrFun h w.1) rfl⟩

omit [TopologicalSpace S] in
/-- Two points of the covering over the same point differ by an integer. -/
theorem exists_smul_eq {M : Set (Circle × S)} (y y' : unroll M)
    (h1 : Circle.exp y.1.1 = Circle.exp y'.1.1) (h2 : y.1.2 = y'.1.2) :
    ∃ m : Multiplicative ℤ, m • y' = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  exact ⟨Multiplicative.ofAdd m, Subtype.ext (Prod.ext hm.symm h2.symm)⟩

omit [TopologicalSpace S] in
theorem exp_smul {M : Set (Circle × S)} (m : Multiplicative ℤ) (y : unroll M) :
    Circle.exp (m • y).1.1 = Circle.exp y.1.1 := by
  rw [unroll_smul_fst, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem exp_fst_eq (u : C(S, Circle)) (y : unroll (graphOver u)) : Circle.exp y.1.1 = u y.1.2 := y.2

end Unroll

/-! ## 3. The lift over the core -/

/-- **The lift over the core.**  Let the infinite cyclic covering of a space `X` over the circle be
the quotient of a space `L` by the kernel of `κ : A → ℤ`, and let `l : L → E` lie over a map
`w : X → W`, compatible with `α : A → N`.  If `φ (α a) = 1` exactly for the elements `a` of the
kernel of `κ`, then the classifying map lifts over this covering, compatible with an injective
homomorphism `ℤ → Q`. -/
theorem exists_core_lift {E W N Q X L A : Type} [TopologicalSpace E] [TopologicalSpace W]
    [TopologicalSpace X] [TopologicalSpace L] [Group N] [Group Q] [Group A] [MulAction N E]
    [MulAction A L] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    {u : C(X, Circle)} {w : X → W} {π : C(L, unroll (graphOver u))} (hπ : IsQuotientMap π)
    {κ : A →* Multiplicative ℤ} (hκ : Function.Surjective κ)
    (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) {α : A →* N}
    (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1) {l : C(L, E)} (hl : ∀ z, p (l z) = w (π z).1.2)
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z) :
    ∃ (Ψ : C(unroll (graphOver u), StepFun Q)) (μ : Multiplicative ℤ →* Q),
      Function.Injective μ ∧ (∀ (m : Multiplicative ℤ) (y : unroll (graphOver u)),
        Ψ (m • y) = μ m • Ψ y) ∧ ∀ y : unroll (graphOver u), c (w y.1.2) = proj (Ψ y) := by
  have hdet : ∀ a b, κ a = κ b → φ (α a) = φ (α b) := fun a b e ↦ by
    have h1 : φ (α (a * b⁻¹)) = 1 := (hα _).2 (by rw [map_mul, map_inv, e, mul_inv_cancel])
    rw [map_mul, map_inv, map_mul, map_inv] at h1
    exact mul_inv_eq_one.1 h1
  obtain ⟨μ, hμ⟩ : ∃ μ : Multiplicative ℤ →* Q, ∀ a, μ (κ a) = φ (α a) := by
    have hκ' : ∀ m, ∃ a, κ a = m := hκ
    choose s hs using hκ'
    refine ⟨MonoidHom.mk' (fun m ↦ φ (α (s m))) fun m n ↦ ?_, fun a ↦ hdet _ _ (hs (κ a))⟩
    change φ (α (s (m * n))) = φ (α (s m)) * φ (α (s n))
    rw [← map_mul φ, ← map_mul α]
    exact hdet _ _ (by rw [map_mul, hs, hs, hs])
  have hfac : Function.FactorsThrough (F.comp l) π := fun z z' e ↦ by
    obtain ⟨a, ha, h1⟩ := hπ' z z' e
    change F (l z) = F (l z')
    rw [← h1, hlA, hF, (hα a).2 ha, one_smul]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : C(unroll (graphOver u), StepFun Q), ∀ z, Ψ (π z) = F (l z) :=
    ⟨hπ.lift (F.comp l) hfac, fun z ↦ DFunLike.congr_fun (hπ.lift_comp (F.comp l) hfac) z⟩
  refine ⟨Ψ, μ, (injective_iff_map_eq_one μ).2 fun m hm ↦ ?_, fun m y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hκ m
    exact (hα a).1 ((hμ a).symm.trans hm)
  · obtain ⟨a, rfl⟩ := hκ m
    obtain ⟨z, rfl⟩ := hπ.surjective y
    rw [← hπA, hΨ, hΨ, hlA, hF, hμ]
  · obtain ⟨z, rfl⟩ := hπ.surjective y
    rw [hΨ, ← hc, hl]

/-- **A map with a lift is trivial on loops.**  If `c ∘ k` lifts to the covering `StepFun Q`, then a
loop of `V` whose image lifts to a path from `e₀` to `n • e₀` has `φ n = 1`. -/
theorem eq_one_of_lift {E W N Q V : Type} [TopologicalSpace E] [TopologicalSpace W]
    [TopologicalSpace V] [Group N] [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q}
    {F : C(E, StepFun Q)} {c : C(W, Cls Q)} (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) {k : V → W} {G : C(V, StepFun Q)}
    (hG : ∀ v, c (k v) = proj (G v)) {v₀ : V} {e₀ : E} (γ : Path v₀ v₀) (n : N)
    (Γ : Path e₀ (n • e₀)) (h : ∀ t, p (Γ t) = k (γ t)) : φ n = 1 := by
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  have h1 : ∀ t, proj (F (Γ t)) = proj (G (γ t)) := fun t ↦ by rw [← hc, h, hG]
  obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.1
    (isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 (h1 0))
  have h2 : (fun t ↦ F (Γ t)) = fun t ↦ q • G (γ t) :=
    isCoveringMap_proj.eq_of_comp_eq (F.continuous.comp Γ.continuous)
      ((G.continuous.comp γ.continuous).const_smul q)
      (funext fun t ↦ (h1 t).trans (proj_smul q _).symm) 0 hq.symm
  have h3 : F (Γ 1) = F (Γ 0) := by
    refine (congrFun h2 1).trans (Eq.trans ?_ (congrFun h2 0).symm)
    rw [γ.target, γ.source]
  rw [Γ.target, Γ.source, hF] at h3
  exact IsCancelSMul.right_cancel _ _ (F e₀) (h3.trans (one_smul Q (F e₀)).symm)

namespace IsConical

variable {O S : Type} [TopologicalSpace O] [TopologicalSpace S] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}
  {i' : O → Circle × S}

/-! ## 4. The infinite cyclic covering of a conical space -/

/-- The angle of the point of the core that belongs to `x`. -/
def angle (h : IsConical ρ) (hi' : Continuous i') : C(O, Circle) :=
  ⟨fun x ↦ (i' ((0 : ℝ≥0) • x)).1, continuous_fst.comp (hi'.comp
    (h.continuous_act.comp (continuous_const.prodMk continuous_id)))⟩

theorem angle_smul (h : IsConical ρ) (hi' : Continuous i') (c : ℝ≥0) (x : O) :
    h.angle hi' (c • x) = h.angle hi' x := by
  change (i' ((0 : ℝ≥0) • c • x)).1 = (i' ((0 : ℝ≥0) • x)).1
  rw [smul_smul, zero_mul]

/-- **The angle of a point and the angle of its point in the core** differ by a real number that
depends continuously on the point. -/
theorem exists_shift (h : IsConical ρ) (hi' : Continuous i') :
    ∃ δ : C(O, ℝ), ∀ x, (i' x).1 = h.angle hi' x * Circle.exp (δ x) := by
  have hcont : Continuous fun z : I × O ↦ (i' (unitInterval.toNNReal z.1 • z.2)).1 :=
    continuous_fst.comp (hi'.comp (h.continuous_act.comp
      ((unitInterval.toNNReal_continuous.comp continuous_fst).prodMk continuous_snd)))
  let H : C(I × O, Circle) :=
    ⟨fun z ↦ (h.angle hi' z.2)⁻¹ * (i' (unitInterval.toNNReal z.1 • z.2)).1,
      ((h.angle hi').continuous.comp continuous_snd).inv.mul hcont⟩
  let f : C(O, ℝ) := ContinuousMap.const O 0
  have H0 : ∀ x, H (0, x) = Circle.exp (f x) := fun x ↦ by
    change (i' ((0 : ℝ≥0) • x)).1⁻¹ * (i' (unitInterval.toNNReal 0 • x)).1 = Circle.exp 0
    rw [unitInterval.toNNReal_zero, inv_mul_cancel, Circle.exp_zero]
  have h1 : ∀ x, Circle.exp (Circle.isCoveringMap_exp.liftHomotopy H f H0 (1, x)) = H (1, x) :=
    fun x ↦ congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f H0) (1, x)
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy H f H0).comp
    ((ContinuousMap.const O (1 : I)).prodMk (ContinuousMap.id O)), fun x ↦ ?_⟩
  change (i' x).1 = h.angle hi' x *
    Circle.exp (Circle.isCoveringMap_exp.liftHomotopy H f H0 (1, x))
  rw [h1]
  change (i' x).1 = h.angle hi' x *
    ((h.angle hi' x)⁻¹ * (i' (unitInterval.toNNReal 1 • x)).1)
  rw [unitInterval.toNNReal_one, one_smul, mul_inv_cancel_left]

/-- **The infinite cyclic covering of `O`**: the pairs `(t, x)` such that `exp t` is the angle of
`x`. -/
abbrev Cover (h : IsConical ρ) (hi' : Continuous i') : Type := ↥(unroll (graphOver (h.angle hi')))

/-- The part of the covering with `0 < ρ < 1`. -/
abbrev Thin (h : IsConical ρ) (hi' : Continuous i') : Type :=
  ↥(unroll {y : Circle × O | y.1 = h.angle hi' y.2 ∧ ρ y.2 ≠ 0 ∧ ρ y.2 < 1})

theorem thin_spec (h : IsConical ρ) (hi' : Continuous i') (w : h.Thin hi') :
    Circle.exp w.1.1 = h.angle hi' w.1.2 ∧ ρ w.1.2 ≠ 0 ∧ ρ w.1.2 < 1 := w.2

/-- The point of `O`, which does not lie in the core. -/
def rim (h : IsConical ρ) (hi' : Continuous i') (w : h.Thin hi') : Rim ρ :=
  ⟨w.1.2, (h.thin_spec hi' w).2.1⟩

/-- The infinite cyclic covering of the complement of the core in `Circle × S`. -/
abbrev NewCover (i' : O → Circle × S) (ρ : O → ℝ≥0) : Type := ↥(unroll (i' '' {x | ρ x = 0})ᶜ)

variable {δ : C(O, ℝ)}

theorem eq_of_shift (h : IsConical ρ) (hi' : Continuous i')
    (hδ : ∀ x, (i' x).1 = h.angle hi' x * Circle.exp (δ x)) {t : ℝ} {x : O}
    (ht : Circle.exp t = h.angle hi' x) : (Circle.exp (t + δ x), (i' x).2) = i' x :=
  Prod.ext ((Circle.exp_add t (δ x)).trans ((congrArg (· * Circle.exp (δ x)) ht).trans (hδ x).symm))
    rfl

theorem exp_sub_shift (h : IsConical ρ) (hi' : Continuous i')
    (hδ : ∀ x, (i' x).1 = h.angle hi' x * Circle.exp (δ x)) {t : ℝ} {x : O}
    (ht : (i' x).1 = Circle.exp t) : Circle.exp (t - δ x) = h.angle hi' x := by
  have h1 : Circle.exp (t - δ x) * Circle.exp (δ x) = h.angle hi' x * Circle.exp (δ x) := by
    rw [← Circle.exp_add, sub_add_cancel, ← ht, hδ]
  exact mul_right_cancel h1

/-- The point of `O` below a point of `ℝ × S`. -/
def below (hi' : IsOpenEmbedding i') (z : unroll (range i')) : O :=
  hi'.isEmbedding.toHomeomorph.symm ⟨(Circle.exp z.1.1, z.1.2), z.2⟩

omit [MulAction ℝ≥0 O] in
theorem apply_below (hi' : IsOpenEmbedding i') (z : unroll (range i')) :
    i' (below hi' z) = (Circle.exp z.1.1, z.1.2) :=
  congrArg Subtype.val
    (hi'.isEmbedding.toHomeomorph.apply_symm_apply ⟨(Circle.exp z.1.1, z.1.2), z.2⟩)

omit [MulAction ℝ≥0 O] in
theorem continuous_below (hi' : IsOpenEmbedding i') : Continuous (below hi') :=
  hi'.isEmbedding.toHomeomorph.symm.continuous.comp
    ((continuous_unroll.comp continuous_subtypeVal).subtype_mk _)

/-- **The covering of `O` is an open part of `ℝ × S`.** -/
def coverHomeo (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x)) :
    h.Cover hi'.continuous ≃ₜ unroll (range i') where
  toFun v := ⟨(v.1.1 + δ v.1.2, (i' v.1.2).2), v.1.2,
    (h.eq_of_shift hi'.continuous hδ (exp_fst_eq _ v)).symm⟩
  invFun z := ⟨(z.1.1 - δ (below hi' z), below hi' z),
    h.exp_sub_shift hi'.continuous hδ (congrArg Prod.fst (apply_below hi' z))⟩
  left_inv v := by
    have h1 : below hi' ⟨(v.1.1 + δ v.1.2, (i' v.1.2).2), v.1.2,
        (h.eq_of_shift hi'.continuous hδ (exp_fst_eq _ v)).symm⟩ = v.1.2 :=
      hi'.injective ((apply_below hi' _).trans
        (h.eq_of_shift hi'.continuous hδ (exp_fst_eq _ v)))
    exact Subtype.ext (Prod.ext ((congrArg (fun y ↦ v.1.1 + δ v.1.2 - δ y) h1).trans
      (add_sub_cancel_right v.1.1 (δ v.1.2))) h1)
  right_inv z := by
    refine Subtype.ext (Prod.ext (sub_add_cancel z.1.1 (δ (below hi' z))) ?_)
    have h1 := congrArg Prod.snd (apply_below hi' z)
    exact h1
  continuous_toFun := (((continuous_fst.comp continuous_subtypeVal).add (δ.continuous.comp
    (continuous_snd.comp continuous_subtypeVal))).prodMk (continuous_snd.comp
      (hi'.continuous.comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _
  continuous_invFun := (((continuous_fst.comp continuous_subtypeVal).sub (δ.continuous.comp
    (continuous_below hi'))).prodMk (continuous_below hi')).subtype_mk _

theorem coverHomeo_spec (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    (v : h.Cover hi'.continuous) :
    (Circle.exp (h.coverHomeo hi' hδ v).1.1, (h.coverHomeo hi' hδ v).1.2) = i' v.1.2 :=
  h.eq_of_shift hi'.continuous hδ (exp_fst_eq _ v)

omit [MulAction ℝ≥0 O] in
theorem isOpen_unroll_range (hi' : IsOpenEmbedding i') : IsOpen (unroll (range i')) :=
  hi'.isOpen_range.preimage continuous_unroll

theorem isLocalHomeomorph_cover (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x)) :
    IsLocalHomeomorph fun v : h.Cover hi'.continuous ↦ v.1.2 := by
  have h1 : (i' ∘ fun v : h.Cover hi'.continuous ↦ v.1.2) =
      (fun z : ℝ × S ↦ (Circle.exp z.1, z.2)) ∘ Subtype.val ∘ h.coverHomeo hi' hδ :=
    funext fun v ↦ (h.coverHomeo_spec hi' hδ v).symm
  refine IsLocalHomeomorph.of_comp (g := i') ?_ hi'.isLocalHomeomorph
    (continuous_snd.comp continuous_subtypeVal)
  rw [h1]
  exact isLocalHomeomorph_exp_prod.comp
    ((isOpen_unroll_range hi').isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      (h.coverHomeo hi' hδ).isLocalHomeomorph)

theorem isOpen_newCover [T2Space S] (h : IsConical ρ) (hi' : Continuous i') :
    IsOpen (unroll (i' '' {x | ρ x = 0})ᶜ) :=
  (h.isCompact_core.image hi').isClosed.isOpen_compl.preimage continuous_unroll

/-! ## 5. The common part of the two coverings -/

/-- **The common part is path connected.** -/
theorem pathConnectedSpace_thin [T2Space S] [SimplyConnectedSpace (ℝ × S)] (h : IsConical ρ)
    (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    [PathConnectedSpace (h.Cover hi'.continuous)] [PathConnectedSpace (NewCover i' ρ)] :
    PathConnectedSpace (h.Thin hi'.continuous) := by
  have h1 : IsPathConnected (unroll (range i')) := isPathConnected_iff_pathConnectedSpace.2
    ((h.coverHomeo hi' hδ).surjective.pathConnectedSpace (h.coverHomeo hi' hδ).continuous)
  have h2 : unroll (range i') ∪ unroll (i' '' {x | ρ x = 0})ᶜ = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : (Circle.exp z.1, z.2) ∈ i' '' {x | ρ x = 0}
    · exact Or.inl (image_subset_range _ _ hz)
    · exact Or.inr hz
  have h3 := isPathConnected_inter (isOpen_unroll_range hi') (h.isOpen_newCover hi'.continuous) h2
    h1 (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
  haveI := isPathConnected_iff_pathConnectedSpace.1 h3
  -- the point of the covering of `O`
  obtain ⟨v, hv, hvz⟩ : ∃ v : ↥(unroll (range i') ∩ unroll (i' '' {x | ρ x = 0})ᶜ) →
      h.Cover hi'.continuous, Continuous v ∧ ∀ z, v z = (h.coverHomeo hi' hδ).symm ⟨z.1, z.2.1⟩ :=
    ⟨_, (h.coverHomeo hi' hδ).symm.continuous.comp
      (continuous_subtypeVal.subtype_mk fun z ↦ z.2.1), fun _ ↦ rfl⟩
  have hv0 : ∀ z, ρ (v z).1.2 ≠ 0 := fun z h0 ↦ by
    have h4 := h.coverHomeo_spec hi' hδ (v z)
    rw [hvz z, (h.coverHomeo hi' hδ).apply_symm_apply, ← hvz z] at h4
    exact z.2.2 ⟨(v z).1.2, h0, h4.symm⟩
  have hmem : ∀ z, Circle.exp (v z).1.1 = h.angle hi'.continuous (shrink ρ 1 (v z).1.2) ∧
      ρ (shrink ρ 1 (v z).1.2) ≠ 0 ∧ ρ (shrink ρ 1 (v z).1.2) < 1 := fun z ↦ by
    refine ⟨(exp_fst_eq _ (v z)).trans (h.angle_smul hi'.continuous _ _).symm, ?_,
      h.rho_shrink_lt one_pos _⟩
    unfold shrink
    rw [h.smul]
    exact mul_ne_zero (div_pos one_pos (one_add_pos _)).ne' (hv0 z)
  have hcont : Continuous fun z ↦
      (⟨((v z).1.1, shrink ρ 1 (v z).1.2), hmem z⟩ : h.Thin hi'.continuous) :=
    (((continuous_fst.comp continuous_subtypeVal).comp hv).prodMk
      ((h.isOpenEmbedding_shrink one_pos).continuous.comp
        ((continuous_snd.comp continuous_subtypeVal).comp hv))).subtype_mk _
  refine Function.Surjective.pathConnectedSpace ?_ hcont
  intro w
  obtain ⟨ht, hx0, hx1⟩ := h.thin_spec hi'.continuous w
  obtain ⟨y, hy⟩ : ∃ y, shrink ρ 1 y = w.1.2 := ⟨_, h.shrink_grow one_pos hx1⟩
  have hy0 : ρ y ≠ 0 := fun e ↦ hx0 (by rw [← hy, shrink_core h.fixed 1 e, e])
  have ht' : Circle.exp w.1.1 = h.angle hi'.continuous y :=
    ht.trans ((congrArg (h.angle hi'.continuous) hy.symm).trans
      (h.angle_smul hi'.continuous (1 / (1 + ρ y)) y))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : h.Cover hi'.continuous, v₀.1 = (w.1.1, y) := ⟨⟨(w.1.1, y), ht'⟩, rfl⟩
  have h4 : (Circle.exp (h.coverHomeo hi' hδ v₀).1.1, (h.coverHomeo hi' hδ v₀).1.2) ∉
      i' '' {x | ρ x = 0} := by
    rintro ⟨y', hy', e⟩
    have h5 : y' = v₀.1.2 := hi'.injective (e.trans (h.coverHomeo_spec hi' hδ v₀))
    have h6 : ρ v₀.1.2 = 0 := (congrArg ρ h5).symm.trans hy'
    exact hy0 ((congrArg (fun z : ℝ × O ↦ ρ z.2) hv₀).symm.trans h6)
  refine ⟨⟨(h.coverHomeo hi' hδ v₀).1, (h.coverHomeo hi' hδ v₀).2, h4⟩, ?_⟩
  have h5 : (v ⟨(h.coverHomeo hi' hδ v₀).1, (h.coverHomeo hi' hδ v₀).2, h4⟩).1 = (w.1.1, y) :=
    (congrArg Subtype.val ((hvz _).trans ((h.coverHomeo hi' hδ).symm_apply_apply v₀))).trans hv₀
  have h6 := congrArg Prod.fst h5
  have h7 := (congrArg (fun z : ℝ × O ↦ shrink ρ 1 z.2) h5).trans hy
  exact Subtype.ext (Prod.ext h6 h7)

/-- The common part in the covering of `O`, on the side of `W`: the flip is applied. -/
def far (h : IsConical ρ) (hi' : Continuous i') (w : h.Thin hi') : h.Cover hi' :=
  ⟨(w.1.1, (h.flip (h.rim hi' w)).1), (h.thin_spec hi' w).1.trans (h.angle_smul hi' _ _).symm⟩

theorem continuous_far (h : IsConical ρ) (hi' : Continuous i') : Continuous (h.far hi') := by
  have h1 : Continuous (h.rim hi') := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  exact ((continuous_fst.comp continuous_subtypeVal).prodMk (continuous_subtypeVal.comp
    (h.flip.continuous.comp h1))).subtype_mk _

theorem one_lt_rho_flip (h : IsConical ρ) (x : Rim ρ) (hx : ρ x.1 < 1) : 1 < ρ (h.flip x).1 := by
  rw [h.rho_flip_val]
  exact (one_lt_inv₀ (pos_iff_ne_zero.2 x.2)).2 hx

theorem range_far (h : IsConical ρ) (hi' : Continuous i') :
    range (h.far hi') = {v : h.Cover hi' | 1 < ρ v.1.2} := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact h.one_lt_rho_flip (h.rim hi' w) (h.thin_spec hi' w).2.2
  · intro hv
    have hv' : 1 < ρ v.1.2 := hv
    have h0 : ρ v.1.2 ≠ 0 := (one_pos.trans hv').ne'
    have h1 : ρ (h.flip ⟨v.1.2, h0⟩).1 < 1 := by
      rw [h.rho_flip_val]
      exact inv_lt_one_of_one_lt₀ hv'
    refine ⟨⟨(v.1.1, (h.flip ⟨v.1.2, h0⟩).1), (exp_fst_eq _ v).trans
      (h.angle_smul hi' _ _).symm, (h.flip ⟨v.1.2, h0⟩).2, h1⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    exact congrArg Subtype.val (h.flip_apply_flip ⟨v.1.2, h0⟩)

theorem near_mem (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    (w : h.Thin hi'.continuous) :
    (Circle.exp (w.1.1 + δ w.1.2), (i' w.1.2).2) ∉ i' '' {x | ρ x = 0} := by
  rintro ⟨y, hy, e⟩
  have h1 : y = w.1.2 := hi'.injective
    (e.trans (h.eq_of_shift hi'.continuous hδ (h.thin_spec hi'.continuous w).1))
  exact (h.thin_spec hi'.continuous w).2.1 ((congrArg ρ h1).symm.trans hy)

/-- The common part in the covering of `Circle × S` without the core. -/
def near (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    (w : h.Thin hi'.continuous) : NewCover i' ρ :=
  ⟨(w.1.1 + δ w.1.2, (i' w.1.2).2), h.near_mem hi' hδ w⟩

theorem continuous_near (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x)) :
    Continuous (h.near hi' hδ) :=
  (((continuous_fst.comp continuous_subtypeVal).add (δ.continuous.comp
    (continuous_snd.comp continuous_subtypeVal))).prodMk (continuous_snd.comp
      (hi'.continuous.comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _

theorem near_spec (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    (w : h.Thin hi'.continuous) :
    (Circle.exp (h.near hi' hδ w).1.1, (h.near hi' hδ w).1.2) = i' w.1.2 :=
  h.eq_of_shift hi'.continuous hδ (h.thin_spec hi'.continuous w).1

theorem near_smul (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x)) (m : Multiplicative ℤ)
    (w : h.Thin hi'.continuous) : h.near hi' hδ (m • w) = m • h.near hi' hδ w :=
  Subtype.ext (Prod.ext (add_right_comm w.1.1 _ (δ w.1.2)) rfl)

/-- The point of the covering that lies over a given point near the core. -/
theorem exists_near (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x)) (b : NewCover i' ρ) {x : O}
    (hx : i' x = (Circle.exp b.1.1, b.1.2)) (hx0 : ρ x ≠ 0) (hx1 : ρ x < 1) :
    ∃ w, h.near hi' hδ w = b := by
  refine ⟨⟨(b.1.1 - δ x, x), h.exp_sub_shift hi'.continuous hδ (congrArg Prod.fst hx), hx0, hx1⟩,
    Subtype.ext (Prod.ext (sub_add_cancel b.1.1 (δ x)) ?_)⟩
  have h1 := congrArg Prod.snd hx
  exact h1

/-! ## 6. The covering of `O` and that of the core -/

section Core

variable {X : Type} [TopologicalSpace X] {j : C(X, O)} {r : C(O, X)} {u : C(X, Circle)}

/-- From the covering of `O` to that of the core. -/
def toCore (h : IsConical ρ) (hi' : Continuous i') (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x)
    (hju : ∀ ξ, (i' (j ξ)).1 = u ξ) : C(h.Cover hi', unroll (graphOver u)) :=
  ⟨fun v ↦ ⟨(v.1.1, r v.1.2), (exp_fst_eq _ v).trans
    ((congrArg (fun z ↦ (i' z).1) (hjr v.1.2).symm).trans (hju (r v.1.2)))⟩,
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      (r.continuous.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _⟩

/-- **The covering of `O` has the homology of the covering of the core**, and it is path connected
if that is so. -/
theorem acyclic_cover (h : IsConical ρ) (hi' : Continuous i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ) (hrj : ∀ ξ, r (j ξ) = ξ)
    [PathConnectedSpace (unroll (graphOver u))]
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u)))) :
    PathConnectedSpace (h.Cover hi') ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i (h.Cover hi')) := by
  let T := h.toCore hi' hjr hju
  have hj0 : ∀ ξ, (0 : ℝ≥0) • j ξ = j ξ := fun ξ ↦ by rw [← hjr, hrj]
  -- the embedding of the covering of the core
  let J : C(unroll (graphOver u), h.Cover hi') :=
    ⟨fun y ↦ ⟨(y.1.1, j y.1.2), (exp_fst_eq u y).trans ((hju y.1.2).symm.trans
      (congrArg (fun z ↦ (i' z).1) (hj0 y.1.2).symm))⟩,
      ((continuous_fst.comp continuous_subtypeVal).prodMk
        (j.continuous.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _⟩
  let H : (J.comp T).Homotopy (ContinuousMap.id (h.Cover hi')) :=
    { toFun := fun z ↦ ⟨(z.2.1.1, unitInterval.toNNReal z.1 • z.2.1.2),
        (exp_fst_eq _ z.2).trans (h.angle_smul hi' _ _).symm⟩
      continuous_toFun := (((continuous_fst.comp continuous_subtypeVal).comp
        continuous_snd).prodMk (h.continuous_act.comp ((unitInterval.toNNReal_continuous.comp
          continuous_fst).prodMk ((continuous_snd.comp continuous_subtypeVal).comp
            continuous_snd)))).subtype_mk _
      map_zero_left := fun v ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        change unitInterval.toNNReal 0 • v.1.2 = j (r v.1.2)
        rw [unitInterval.toNNReal_zero, hjr]
      map_one_left := fun v ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        change unitInterval.toNNReal 1 • v.1.2 = v.1.2
        rw [unitInterval.toNNReal_one, one_smul] }
  have hTJ : T.comp J = ContinuousMap.id (unroll (graphOver u)) :=
    ContinuousMap.ext fun y ↦ Subtype.ext (Prod.ext rfl (hrj y.1.2))
  constructor
  · have h1 : ∀ v, Joined (J (T v)) v := fun v ↦ ⟨H.evalAt v⟩
    refine ⟨(inferInstance : Nonempty (unroll (graphOver u))).map J, fun v v' ↦ ?_⟩
    have h2 : Joined (J (T v)) (J (T v')) :=
      ⟨(PathConnectedSpace.somePath (T v) (T v')).map J.continuous⟩
    exact (h1 v).symm.trans (h2.trans (h1 v'))
  · intro i hi
    haveI := isIso_homologyMap_of_homotopic i T J ⟨H⟩ (homotopic_of_eq hTJ)
    exact (hX i hi).of_iso (CategoryTheory.asIso (homologyMap i T))

/-- **The lift over `O`**: the lift over the core is continued along the rays. -/
theorem exists_cover_lift {W Q : Type} [TopologicalSpace W] [Group Q] {c : C(W, Cls Q)}
    {i : O → W} (h : IsConical ρ) (hi : Continuous i) (hi' : Continuous i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    {Ψ : C(unroll (graphOver u), StepFun Q)} {μ : Multiplicative ℤ →* Q}
    (hΨ : ∀ (m : Multiplicative ℤ) (y : unroll (graphOver u)), Ψ (m • y) = μ m • Ψ y)
    (hΨc : ∀ y : unroll (graphOver u), c (i (j y.1.2)) = proj (Ψ y)) :
    ∃ Φ : C(h.Cover hi', StepFun Q), (∀ (m : Multiplicative ℤ) (v : h.Cover hi'),
      Φ (m • v) = μ m • Φ v) ∧ ∀ v : h.Cover hi', c (i v.1.2) = proj (Φ v) := by
  let T := h.toCore hi' hjr hju
  let H : C(I × h.Cover hi', Cls Q) := ⟨fun z ↦ c (i (unitInterval.toNNReal z.1 • z.2.1.2)),
    c.continuous.comp (hi.comp (h.continuous_act.comp ((unitInterval.toNNReal_continuous.comp
      continuous_fst).prodMk ((continuous_snd.comp continuous_subtypeVal).comp continuous_snd))))⟩
  have H0 : ∀ v, H (0, v) = proj ((Ψ.comp T) v) := fun v ↦ by
    change c (i (unitInterval.toNNReal 0 • v.1.2)) = proj (Ψ (T v))
    rw [unitInterval.toNNReal_zero, ← hjr]
    exact hΨc (T v)
  obtain ⟨Φ', hlift, hzero⟩ : ∃ Φ' : C(I × h.Cover hi', StepFun Q),
      (∀ t v, proj (Φ' (t, v)) = c (i (unitInterval.toNNReal t • v.1.2))) ∧
        ∀ v, Φ' (0, v) = Ψ (T v) :=
    ⟨isCoveringMap_proj.liftHomotopy H (Ψ.comp T) H0,
      fun t v ↦ congrFun (isCoveringMap_proj.liftHomotopy_lifts H (Ψ.comp T) H0) (t, v),
      isCoveringMap_proj.liftHomotopy_zero H (Ψ.comp T) H0⟩
  refine ⟨Φ'.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)), fun m v ↦ ?_,
    fun v ↦ ?_⟩
  · have h1 : (fun t : I ↦ Φ' (t, m • v)) = fun t ↦ μ m • Φ' (t, v) := by
      refine isCoveringMap_proj.eq_of_comp_eq
        (Φ'.continuous.comp (continuous_id.prodMk continuous_const))
        ((Φ'.continuous.comp (continuous_id.prodMk continuous_const)).const_smul (μ m))
        (funext fun t ↦ ?_) 0 ?_
      · exact (hlift t (m • v)).trans ((hlift t v).symm.trans (proj_smul (μ m) _).symm)
      · exact (hzero (m • v)).trans ((hΨ m (T v)).trans (congrArg (μ m • ·) (hzero v).symm))
    exact congrFun h1 1
  · change c (i v.1.2) = proj (Φ' (1, v))
    rw [hlift, unitInterval.toNNReal_one, one_smul]

/-- **The loops of the covering of `O` go to `1`.**  This is the condition on the old
piece, for the covering `Cover` with the map `v ↦ i v.1.2`. -/
theorem eq_one_of_cover {E W N Q L A : Type} [TopologicalSpace E] [TopologicalSpace W]
    [TopologicalSpace L] [Group N] [Group Q] [Group A] [MulAction N E] [MulAction A L]
    {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)} {i : O → W}
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (h : IsConical ρ) (hi : Continuous i) (hi' : Continuous i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    {π : C(L, unroll (graphOver u))} (hπ : IsQuotientMap π) {κ : A →* Multiplicative ℤ}
    (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) {α : A →* N}
    (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1) {l : C(L, E)} (hl : ∀ z, p (l z) = i (j (π z).1.2))
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z) {v₀ : h.Cover hi'} {e₀ : E}
    (γ : Path v₀ v₀) (n : N) (Γ : Path e₀ (n • e₀)) (hγ : ∀ t, p (Γ t) = i (γ t).1.2) :
    φ n = 1 := by
  obtain ⟨Ψ, μ, -, hΨ, hΨc⟩ :=
    exists_core_lift (w := fun ξ ↦ i (j ξ)) hF hc hπ hκ hπA hπ' hα hl hlA
  obtain ⟨Φ, -, hΦc⟩ := h.exists_cover_lift hi hi' hjr hju hΨ hΨc
  exact eq_one_of_lift (k := fun v : h.Cover hi' ↦ i v.1.2) hF hc hΦc γ n Γ hγ

/-- **The same condition for the covering `ℝ × S → Circle × S`.**  A loop of `O` that lifts to a
closed loop of `ℝ × S` goes to `1`. -/
theorem eq_one_of_closed_lift {E W N Q L A : Type} [TopologicalSpace E] [TopologicalSpace W]
    [TopologicalSpace L] [Group N] [Group Q] [Group A] [MulAction N E] [MulAction A L]
    {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)} {i : O → W}
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (h : IsConical ρ) (hi : Continuous i) (hi' : IsOpenEmbedding i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    {π : C(L, unroll (graphOver u))} (hπ : IsQuotientMap π) {κ : A →* Multiplicative ℤ}
    (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) {α : A →* N}
    (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1) {l : C(L, E)} (hl : ∀ z, p (l z) = i (j (π z).1.2))
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z) {ω : I → O} {b : ℝ × S} {e₀ : E}
    (γ : Path b b) (hγ : ∀ t, (Circle.exp (γ t).1, (γ t).2) = i' (ω t)) (n : N)
    (Γ : Path e₀ (n • e₀)) (hΓ : ∀ t, p (Γ t) = i (ω t)) : φ n = 1 := by
  obtain ⟨δ, hδ⟩ := h.exists_shift hi'.continuous
  -- the closed loop in the covering of `O`
  have hmem : ∀ t, (Circle.exp (γ t).1, (γ t).2) ∈ range i' := fun t ↦ ⟨ω t, (hγ t).symm⟩
  let θ : I → h.Cover hi'.continuous := fun t ↦ (h.coverHomeo hi' hδ).symm ⟨γ t, hmem t⟩
  have hθ : Continuous θ := (h.coverHomeo hi' hδ).symm.continuous.comp
    (γ.continuous.subtype_mk hmem)
  have hends : θ 1 = θ 0 := congrArg (h.coverHomeo hi' hδ).symm
    (Subtype.ext (γ.target.trans γ.source.symm))
  have hω : ∀ t, (θ t).1.2 = ω t := fun t ↦ by
    refine hi'.injective ((h.coverHomeo_spec hi' hδ (θ t)).symm.trans ?_)
    rw [← hγ t]
    exact congrArg (fun z : unroll (range i') ↦ (Circle.exp z.1.1, z.1.2))
      ((h.coverHomeo hi' hδ).apply_symm_apply ⟨γ t, hmem t⟩)
  exact h.eq_one_of_cover hF hc hi hi'.continuous hjr hju hπ hκ hπA hπ' hα hl hlA
    (v₀ := θ 0) ⟨⟨θ, hθ⟩, rfl, hends⟩ n Γ fun t ↦ (hΓ t).trans (congrArg i (hω t)).symm

/-- **The part of `ℝ × S` over `O` is path connected**, if the covering of the core is. -/
theorem isPathConnected_unroll_range (h : IsConical ρ) (hi' : IsOpenEmbedding i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ) (hrj : ∀ ξ, r (j ξ) = ξ)
    [PathConnectedSpace (unroll (graphOver u))]
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u)))) :
    IsPathConnected (unroll (range i')) := by
  obtain ⟨δ, hδ⟩ := h.exists_shift hi'.continuous
  haveI := (h.acyclic_cover hi'.continuous hjr hju hrj hX).1
  exact isPathConnected_iff_pathConnectedSpace.2
    ((h.coverHomeo hi' hδ).surjective.pathConnectedSpace (h.coverHomeo hi' hδ).continuous)

end Core

/-! ## 7. The two pieces -/

section Pieces

variable {W Q : Type} [TopologicalSpace W] [Group Q] {c : C(W, Cls Q)} {i : O → W}

/-- **The old piece.** -/
theorem isPiece_old (h : IsConical ρ) (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    {Φ : C(h.Cover hi'.continuous, StepFun Q)} {μ : Multiplicative ℤ →* Q}
    (hμ : Function.Injective μ)
    (hΦ : ∀ (m : Multiplicative ℤ) (v : h.Cover hi'.continuous), Φ (m • v) = μ m • Φ v)
    (hc : ∀ v : h.Cover hi'.continuous, c (i v.1.2) = proj (Φ v)) :
    IsPiece c (range i) (fun v : h.Cover hi'.continuous ↦ i v.1.2) Φ := by
  refine isPiece_of_orbits (hi.isLocalHomeomorph.comp (h.isLocalHomeomorph_cover hi' hδ)) ?_
    (fun _ _ ↦ rfl) (fun v v' e ↦ ?_) hμ hΦ hc
  · apply Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := Circle.exp_surjective (h.angle hi'.continuous x)
      exact ⟨⟨(t, x), ht⟩, rfl⟩
  · have h1 : v.1.2 = v'.1.2 := hi.injective e
    refine exists_smul_eq v v' ?_ h1
    exact (exp_fst_eq _ v).trans
      ((congrArg (h.angle hi'.continuous) h1).trans (exp_fst_eq _ v').symm)

/-- The map from the covering of the complement of the core in `Circle × S` to the new space. -/
def newPoint (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
    (b : NewCover i' ρ) : h.Exchange hi hi' := h.new hi hi' ⟨(Circle.exp b.1.1, b.1.2), b.2⟩

omit [TopologicalSpace S] [TopologicalSpace W] in
theorem newPoint_smul (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
    (m : Multiplicative ℤ) (b : NewCover i' ρ) :
    h.newPoint hi hi' (m • b) = h.newPoint hi hi' b :=
  congrArg (h.new hi hi') (Subtype.ext (Prod.ext (exp_smul m b) rfl))

theorem isLocalHomeomorph_newPoint [T2Space S] [T2Space W] (h : IsConical ρ)
    (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') :
    IsLocalHomeomorph (h.newPoint hi.injective hi'.injective) := by
  have h1 : IsLocalHomeomorph fun b : NewCover i' ρ ↦
      (⟨(Circle.exp b.1.1, b.1.2), b.2⟩ : Off i' ρ) := by
    refine IsLocalHomeomorph.of_comp (g := (Subtype.val : Off i' ρ → Circle × S)) ?_
      (h.isOpenEmbedding_val hi'.continuous).isLocalHomeomorph
      ((continuous_unroll.comp continuous_subtypeVal).subtype_mk _)
    exact isLocalHomeomorph_exp_prod.comp
      (h.isOpen_newCover hi'.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact (h.isOpenEmbedding_new hi hi').isLocalHomeomorph.comp h1

omit [TopologicalSpace S] [TopologicalSpace W] in
theorem range_newPoint (h : IsConical ρ) (hi : Function.Injective i)
    (hi' : Function.Injective i') : range (h.newPoint hi hi') = range (h.new hi hi') := by
  apply Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨⟨⟨s, y⟩, hy⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    exact ⟨⟨(t, y), hy⟩, rfl⟩

omit [TopologicalSpace W] in
/-- In the new space a point of the common part comes from `W` and from `Circle × S`. -/
theorem newPoint_near (h : IsConical ρ) (hi : Function.Injective i) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    (w : h.Thin hi'.continuous) : h.newPoint hi hi'.injective (h.near hi' hδ w) =
      h.old hi hi'.injective (rimMap hi (h.flip (h.rim hi'.continuous w))) := by
  refine ((Glued.left_eq_right _ _).2
    ⟨h.flip (h.rim hi'.continuous w), rfl, Subtype.ext ?_⟩).symm
  change i' (h.flip (h.flip (h.rim hi'.continuous w))).1 = _
  rw [h.flip_apply_flip]
  exact (h.near_spec hi' hδ w).symm

/-- **The lift over the new piece.**  The classifying map `c'` of the new space agrees with `c`
outside of `ρ < 1`. -/
theorem exists_new_lift [T2Space S] [T2Space W] [LocallyPathConnectedSpace (ℝ × S)]
    (h : IsConical ρ) (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (hδ : ∀ x, (i' x).1 = h.angle hi'.continuous x * Circle.exp (δ x))
    [SimplyConnectedSpace (NewCover i' ρ)] [PathConnectedSpace (h.Thin hi'.continuous)]
    {Φ : C(h.Cover hi'.continuous, StepFun Q)} {μ : Multiplicative ℤ →* Q}
    (hμ : Function.Injective μ)
    (hΦ : ∀ (m : Multiplicative ℤ) (v : h.Cover hi'.continuous), Φ (m • v) = μ m • Φ v)
    (hc : ∀ v : h.Cover hi'.continuous, c (i v.1.2) = proj (Φ v))
    {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    (hcc : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
      c' (h.old hi.injective hi'.injective w) = c w.1) :
    ∃ (Φ' : C(NewCover i' ρ, StepFun Q)) (μ' : Multiplicative ℤ →* Q), Function.Injective μ' ∧
      (∀ (m : Multiplicative ℤ) (b : NewCover i' ρ), Φ' (m • b) = μ' m • Φ' b) ∧
        ∀ b, c' (h.newPoint hi.injective hi'.injective b) = proj (Φ' b) := by
  haveI : LocallyPathConnectedSpace (NewCover i' ρ) :=
    (h.isOpen_newCover hi'.continuous).locallyPathConnectedSpace
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  obtain ⟨b₀⟩ := (inferInstance : Nonempty (NewCover i' ρ))
  obtain ⟨f₀, hf₀⟩ := (isQuotientCoveringMap_proj (Q := Q)).surjective
    (c' (h.newPoint hi.injective hi'.injective b₀))
  obtain ⟨Φ', ⟨-, h1⟩, -⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts
    (c'.comp ⟨h.newPoint hi.injective hi'.injective,
      (h.isLocalHomeomorph_newPoint hi hi').continuous⟩) b₀ f₀ hf₀
  have hΦ' : ∀ b, c' (h.newPoint hi.injective hi'.injective b) = proj (Φ' b) := fun b ↦
    (congrFun h1 b).symm
  obtain ⟨μ', hμ'⟩ := exists_deck_hom (M := Multiplicative ℤ) b₀ Φ' fun m b ↦ by
    rw [← hΦ', ← hΦ', newPoint_smul]
  refine ⟨Φ', μ', (injective_iff_map_eq_one μ').2 fun m hm ↦ ?_, hμ', hΦ'⟩
  -- the two lifts on the common part
  have h2 : ∀ w, proj (Φ' (h.near hi' hδ w)) = proj (Φ (h.far hi'.continuous w)) := fun w ↦ by
    rw [← hΦ', ← hc, h.newPoint_near hi.injective hi' hδ]
    refine hcc _ ?_
    rintro ⟨y, hy, e⟩
    have h3 : y = (h.flip (h.rim hi'.continuous w)).1 := hi.injective e
    have h4 : ρ y < 1 := hy
    rw [h3] at h4
    exact absurd (h.one_lt_rho_flip (h.rim hi'.continuous w) (h.thin_spec hi'.continuous w).2.2)
      (not_lt.2 h4.le)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (h.Thin hi'.continuous))
  obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.1
    (isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 (h2 w₀))
  have h3 : (fun w ↦ Φ' (h.near hi' hδ w)) = fun w ↦ q • Φ (h.far hi'.continuous w) :=
    isCoveringMap_proj.eq_of_comp_eq (Φ'.continuous.comp (h.continuous_near hi' hδ))
      ((Φ.continuous.comp (h.continuous_far hi'.continuous)).const_smul q)
      (funext fun w ↦ (h2 w).trans (proj_smul q _).symm) w₀ hq.symm
  have h4 : q • Φ (h.far hi'.continuous (m • w₀)) = q • Φ (h.far hi'.continuous w₀) := by
    have h5 := congrFun h3 (m • w₀)
    have h6 : Φ' (h.near hi' hδ (m • w₀)) = Φ' (h.near hi' hδ w₀) := by
      rw [near_smul, hμ', hm, one_smul]
    exact h5.symm.trans (h6.trans (congrFun h3 w₀))
  have h5 : h.far hi'.continuous (m • w₀) = m • h.far hi'.continuous w₀ := rfl
  have h6 : μ m • Φ (h.far hi'.continuous w₀) = (1 : Q) • Φ (h.far hi'.continuous w₀) := by
    rw [← hΦ, ← h5, one_smul]
    exact smul_left_cancel q h4
  exact hμ ((IsCancelSMul.right_cancel _ _ _ h6).trans (map_one μ).symm)

/-- **The new piece.** -/
theorem isPiece_new [T2Space S] [T2Space W] (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    {Φ' : C(NewCover i' ρ, StepFun Q)} {μ' : Multiplicative ℤ →* Q} (hμ' : Function.Injective μ')
    (hΦ' : ∀ (m : Multiplicative ℤ) (b : NewCover i' ρ), Φ' (m • b) = μ' m • Φ' b)
    (hc' : ∀ b, c' (h.newPoint hi.injective hi'.injective b) = proj (Φ' b)) :
    IsPiece c' (range (h.new hi.injective hi'.injective))
      (h.newPoint hi.injective hi'.injective) Φ' := by
  refine isPiece_of_orbits (h.isLocalHomeomorph_newPoint hi hi')
    (h.range_newPoint hi.injective hi'.injective) (h.newPoint_smul hi.injective hi'.injective)
    (fun b b' e ↦ ?_) hμ' hΦ' hc'
  have h1 := congrArg Subtype.val ((h.isOpenEmbedding_new hi hi').injective e)
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  exact exists_smul_eq b b' h2 h3

end Pieces

/-! ## 8. The exchange -/

section Exchange

variable {W : Type} [TopologicalSpace W] {i : O → W}

/-- The part of `W` outside of `ρ ≤ 1`. -/
def outside (i : O → W) (ρ : O → ℝ≥0) : Set W := (i '' {x | ρ x ≤ 1})ᶜ

/-- The same part as a part of `W` without the core. -/
def outsideOff (w : outside i ρ) : Off i ρ :=
  ⟨w.1, fun hw ↦ w.2 (by
    obtain ⟨x, hx, hxw⟩ := hw
    have hx' : ρ x = 0 := hx
    exact ⟨x, (hx'.trans_le zero_le_one : ρ x ≤ 1), hxw⟩)⟩

/-- The same part in the new space. -/
def outsideMap (h : IsConical ρ) (hi : Function.Injective i) (hi' : Function.Injective i')
    (w : outside i ρ) : h.Exchange hi hi' := h.old hi hi' (outsideOff w)

theorem isOpen_outside [T2Space W] (h : IsConical ρ) (hi : Continuous i) :
    IsOpen (outside i ρ) := ((h.compact 1).image hi).isClosed.isOpen_compl

theorem isOpenEmbedding_outsideMap [T2Space S] [T2Space W] (h : IsConical ρ)
    (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') :
    IsOpenEmbedding (h.outsideMap hi.injective hi'.injective) := by
  have h1 : IsOpenEmbedding (outsideOff : outside i ρ → Off i ρ) :=
    IsOpenEmbedding.of_comp _ (h.isOpenEmbedding_val hi.continuous)
      (h.isOpen_outside hi.continuous).isOpenEmbedding_subtypeVal
  exact (h.isOpenEmbedding_old hi hi').comp h1

/-- **The universal covering after the exchange of a conical neighbourhood.**

* `p : E → W` is the universal covering of `W`, with group `N`, and `E` has no homology in positive
  degrees.  The homomorphism `φ : N → Q` is onto, with an acyclic kernel; `F` and `c` belong to it.
* The conical space `O` is an open part of `W` by `i` and of `Circle × S` by `i'`.  Its core is the
  space `X`, with the embedding `j` and the retraction `r`; the map `u` is the angle on the core.
* `L` is a path connected covering of `X` with group `A`, and `κ : A → ℤ` belongs to `u`.  The map
  `l : L → E` lies over the core, compatible with `α : A → N`.  The elements `a` with
  `φ (α a) = 1` are those with `κ a = 1`, and their images generate the kernel of `φ` as a normal
  subgroup.
* The infinite cyclic covering of the core has no homology in positive degrees.  That of its
  complement in `Circle × S` is simply connected and has no homology in positive degrees.
* `c'` is a map on the new space that agrees with `c` outside of `ρ < 1`.

Then the covering `Pull c'` of the new space is simply connected and has no homology in positive
degrees. -/
theorem exchange_cover {E N Q X L A : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace L] [Group N] [Group Q] [Group A] [MulAction N E] [MulAction A L] [T2Space S]
    [T2Space W] [SimplyConnectedSpace (ℝ × S)] [LocallyPathConnectedSpace (ℝ × S)]
    -- the covering of `W`
    {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}
    (hp : IsQuotientCoveringMap p N) [SimplyConnectedSpace E]
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (hφ : Function.Surjective φ)
    (hker : IsAcyclicRep (Rep.trivial ℤ φ.ker ℤ))
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    -- the conical space and its core
    (h : IsConical ρ) (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i') {j : C(X, O)}
    {r : C(O, X)} {u : C(X, Circle)} (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hrj : ∀ ξ, r (j ξ) = ξ)
    (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    -- the coverings of the core
    {π : C(L, unroll (graphOver u))} (hπ : IsQuotientMap π) {κ : A →* Multiplicative ℤ}
    (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) [PathConnectedSpace L] {α : A →* N}
    (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1) {l : C(L, E)} (hl : ∀ z, p (l z) = i (j (π z).1.2))
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z)
    (hR : φ.ker = Subgroup.normalClosure (α '' {a | κ a = 1}))
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u))))
    -- the complement of the core
    [SimplyConnectedSpace (NewCover i' ρ)]
    (hB' : ∀ i : ℕ, 0 < i → IsZero (Homology i (NewCover i' ρ)))
    -- the new space
    {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    (hcc : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
      c' (h.old hi.injective hi'.injective w) = c w.1) :
    SimplyConnectedSpace (Pull c') ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i (Pull c')) := by
  obtain ⟨δ, hδ⟩ := h.exists_shift hi'.continuous
  haveI : PathConnectedSpace (unroll (graphOver u)) :=
    hπ.surjective.pathConnectedSpace π.continuous
  obtain ⟨hV, hV'⟩ := h.acyclic_cover hi'.continuous hjr hju hrj hX
  haveI := h.pathConnectedSpace_thin hi' hδ
  -- the two lifts
  obtain ⟨Ψ, μ, hμ, hΨ, hΨc⟩ :=
    exists_core_lift (w := fun ξ ↦ i (j ξ)) hF hc hπ hκ hπA hπ' hα hl hlA
  obtain ⟨Φ, hΦ, hΦc⟩ := h.exists_cover_lift hi.continuous hi'.continuous hjr hju hΨ hΨc
  obtain ⟨Φ', μ', hμ', hΦ', hΦc'⟩ := h.exists_new_lift hi hi' hδ hμ hΦ hΦc hcc
  -- the common part of the two spaces
  have ho := h.isOpenEmbedding_outsideMap hi hi'
  obtain ⟨e, he⟩ : ∃ e : range (h.outsideMap hi.injective hi'.injective) ≃ₜ outside i ρ,
      ∀ w, e ⟨h.outsideMap hi.injective hi'.injective w, mem_range_self w⟩ = w :=
    ⟨ho.isEmbedding.toHomeomorph.symm, ho.isEmbedding.toHomeomorph.symm_apply_apply⟩
  refine SmoothAsphericalDimFour.Aspherical.exchange_cover hp hE hφ hker hF hc
    (h.isOpen_outside hi.continuous) ho.isOpen_range (W₂ := range i)
    (Y₂ := range (h.new hi.injective hi'.injective)) ?_ ?_ e ?_ ?_
    (h.isPiece_old hi hi' hδ hμ hΦ hΦc) hV' ?_ hR ?_ (h.isPiece_new hi hi' hμ' hΦ' hΦc') hB' ?_
  · refine eq_univ_of_forall fun w ↦ ?_
    by_cases hw : w ∈ i '' {x | ρ x ≤ 1}
    · exact Or.inr (image_subset_range _ _ hw)
    · exact Or.inl hw
  · refine eq_univ_of_forall fun y ↦ ?_
    rcases Glued.exists_rep _ _ y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a.1 ∈ i '' {x | ρ x ≤ 1}
      · obtain ⟨x, -, hx⟩ := ha
        have hx0 : ρ x ≠ 0 := fun h0 ↦ a.2 ⟨x, h0, hx⟩
        have h1 : rimMap hi.injective (⟨x, hx0⟩ : Rim ρ) = a := Subtype.ext hx
        have h2 : h.old hi.injective hi'.injective (rimMap hi.injective ⟨x, hx0⟩) =
            h.new hi.injective hi'.injective (rimMap hi'.injective (h.flip ⟨x, hx0⟩)) :=
          Glued.left_glue _ _ (⟨x, hx0⟩ : Rim ρ)
        rw [h1] at h2
        exact Or.inr ⟨_, h2.symm⟩
      · exact Or.inl ⟨⟨a.1, ha⟩, rfl⟩
    · exact Or.inr (mem_range_self b)
  · rintro ⟨_, w, rfl⟩
    rw [he]
    refine hcc _ fun hw ↦ w.2 ?_
    obtain ⟨x, hx, hxw⟩ := hw
    have hx' : ρ x < 1 := hx
    exact ⟨x, (hx'.le : ρ x ≤ 1), hxw⟩
  · rintro ⟨_, w, rfl⟩
    rw [he]
    constructor
    · rintro ⟨x, hx⟩
      have hx0 : ρ x ≠ 0 := fun h0 ↦ w.2 ⟨x, h0.trans_le zero_le_one, hx⟩
      have h1 : rimMap hi.injective (⟨x, hx0⟩ : Rim ρ) = outsideOff w := Subtype.ext hx
      have h2 : h.old hi.injective hi'.injective (rimMap hi.injective ⟨x, hx0⟩) =
          h.new hi.injective hi'.injective (rimMap hi'.injective (h.flip ⟨x, hx0⟩)) :=
        Glued.left_glue _ _ (⟨x, hx0⟩ : Rim ρ)
      rw [h1] at h2
      exact ⟨_, h2.symm⟩
    · rintro ⟨b, hb⟩
      have h1 : h.old hi.injective hi'.injective (outsideOff w) =
          h.new hi.injective hi'.injective b := hb.symm
      obtain ⟨x, hx, -⟩ := (Glued.left_eq_right _ _).1 h1
      have h2 := congrArg Subtype.val hx
      exact ⟨x.1, h2⟩
  · have h1 : (fun v : h.Cover hi'.continuous ↦ i v.1.2) ⁻¹' outside i ρ =
        range (h.far hi'.continuous) := by
      rw [h.range_far]
      ext v
      constructor
      · intro hv
        have h0 : 1 < ρ v.1.2 := not_le.1 fun h3 ↦ hv ⟨v.1.2, h3, rfl⟩
        exact h0
      · rintro hv ⟨x, hx, hxv⟩
        have hv' : 1 < ρ v.1.2 := hv
        have hx' : ρ x ≤ 1 := hx
        have hxv' : i x = i v.1.2 := hxv
        rw [hi.injective hxv'] at hx'
        exact absurd hv' (not_lt.2 hx')
    have h2 := isPathConnected_range (h.continuous_far hi'.continuous)
    rw [← h1] at h2
    exact h2
  · rintro _ ⟨a, -, rfl⟩
    obtain ⟨z⟩ := (inferInstance : Nonempty L)
    refine ⟨l z, ((PathConnectedSpace.somePath z (a • z)).map l.continuous).cast rfl
      (hlA a z).symm, fun t ↦ ?_⟩
    have h1 : p (l (PathConnectedSpace.somePath z (a • z) t)) ∈ range i := by
      rw [hl]
      exact mem_range_self _
    exact h1
  · have h1 : h.newPoint hi.injective hi'.injective ⁻¹'
        range (h.outsideMap hi.injective hi'.injective) = range (h.near hi' hδ) := by
      ext b
      constructor
      · rintro ⟨w, hw⟩
        have h0 : h.old hi.injective hi'.injective (outsideOff w) =
            h.new hi.injective hi'.injective ⟨(Circle.exp b.1.1, b.1.2), b.2⟩ := hw
        obtain ⟨x, hx, hx'⟩ := (Glued.left_eq_right _ _).1 h0
        have h5 := congrArg Subtype.val hx
        have h6 := congrArg Subtype.val hx'
        have h2 : i x.1 = w.1 := h5
        have h3 : i' (h.flip x).1 = (Circle.exp b.1.1, b.1.2) := h6
        have h4 : 1 < ρ x.1 := not_le.1 fun h0 ↦ w.2 ⟨x.1, h0, h2⟩
        exact h.exists_near hi' hδ b h3 (h.flip x).2 (by
          rw [h.rho_flip_val]
          exact inv_lt_one_of_one_lt₀ h4)
      · rintro ⟨w, rfl⟩
        have h2 := h.one_lt_rho_flip (h.rim hi'.continuous w) (h.thin_spec hi'.continuous w).2.2
        have h3 : i (h.flip (h.rim hi'.continuous w)).1 ∈ outside i ρ := by
          rintro ⟨x, hx, hxw⟩
          have hx' : ρ x ≤ 1 := hx
          rw [hi.injective hxw] at hx'
          exact absurd h2 (not_lt.2 hx')
        have h4 : h.outsideMap hi.injective hi'.injective ⟨_, h3⟩ =
            h.newPoint hi.injective hi'.injective (h.near hi' hδ w) :=
          (h.newPoint_near hi.injective hi' hδ w).symm
        exact ⟨_, h4⟩
    have h2 := isPathConnected_range (h.continuous_near hi' hδ)
    rw [← h1] at h2
    exact h2

end Exchange

end IsConical

end

end SmoothAsphericalDimFour.Aspherical
