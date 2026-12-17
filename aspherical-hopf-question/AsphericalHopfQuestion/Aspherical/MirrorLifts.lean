/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CyclicFibre

/-!
# Lifts of sets that shrink to a torus

Let `p : E → X` be a covering with the group `C`, on which a real vector space `L` acts by a lift of an action on `X`. Let
`A : E → L` be *angles*: the action adds to them, and an element of `C` adds a constant to them (`Angles`). Let `F` be a
subset of `X` that shrinks within itself to a set `T` whose points are told apart by their angles (`Shrinks`, `AngleSet`).

* `Angles.stab`: an element of `C` that keeps a component of the preimage of `F`, and all angles, is `1`.
* `Angles.contractible`: let `F'` be a part of `F` that also shrinks to a torus. The points over `F'` in one component of the
  preimage of `F` form a contractible space, if there are any.

Nothing is assumed about the fundamental groups: the angles are functions on all of `E`, and this is enough. The proof
moves every point to the torus and then turns its angles back to `0`. The result is a point over one fixed point of
`X`, so it does not depend on where one begins.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology
open scoped unitInterval

noncomputable section

variable {X E C L : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

/-- A map from a connected space that meets a component and stays over `F` stays in the component. -/
theorem mem_component {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {F : Set E} {x : E} {f : B → E}
    (hf : Continuous f) (h : ∀ b, f b ∈ F) {b₀ : B} (h0 : f b₀ ∈ connectedComponentIn F x) (b : B) :
    f b ∈ connectedComponentIn F x := by
  have h1 : Set.range f ⊆ connectedComponentIn F (f b₀) :=
    (isPreconnected_range hf).subset_connectedComponentIn ⟨b₀, rfl⟩ (Set.range_subset_iff.2 h)
  rw [connectedComponentIn_eq h0]
  exact h1 ⟨b, rfl⟩

/-- `F` can be moved within itself into `T`. -/
def Shrinks (F T : Set X) : Prop :=
  ∃ H : C(I × F, X), (∀ x : F, H (0, x) = x) ∧ (∀ t x, H (t, x) ∈ F) ∧ ∀ x, H (1, x) ∈ T

/-- The movement lifts to the covering, and there it commutes with the group. -/
theorem Shrinks.lift [Group C] [MulAction C E] (hp : IsQuotientCoveringMap p C) {F T : Set X} (h : Shrinks F T) :
    ∃ K : C(I × (p ⁻¹' F), E), (∀ e, K (0, e) = e) ∧ (∀ t e, p (K (t, e)) ∈ F) ∧ (∀ e, p (K (1, e)) ∈ T) ∧
      ∀ (c : C) (e e' : p ⁻¹' F), e'.1 = c • e.1 → ∀ t, K (t, e') = c • K (t, e) := by
  obtain ⟨H, h0, h1, h2⟩ := h
  haveI := hp.toContinuousConstSMul
  have cov := hp.isCoveringMap
  let H' : C(I × (p ⁻¹' F), X) := ⟨fun q ↦ H (q.1, ⟨p q.2, q.2.2⟩), H.continuous.comp (continuous_fst.prodMk
    ((cov.continuous.comp (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))⟩
  let f : C(p ⁻¹' F, E) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h0' : ∀ e, H' (0, e) = p (f e) := fun e ↦ h0 ⟨p e, e.2⟩
  let K := cov.liftHomotopy H' f h0'
  have hK : ∀ q, p (K q) = H' q := fun q ↦ congrFun (cov.liftHomotopy_lifts H' f h0') q
  have hK0 : ∀ e, K (0, e) = e := fun e ↦ cov.liftHomotopy_zero H' f h0' e
  refine ⟨K, hK0, fun t e ↦ ?_, fun e ↦ ?_, fun c e e' he t ↦ ?_⟩
  · rw [hK]
    exact h1 _ _
  · rw [hK]
    exact h2 _
  · have h3 : (fun t : I ↦ K (t, e')) = fun t ↦ c • K (t, e) := by
      refine cov.eq_of_comp_eq (K.continuous.comp (Continuous.prodMk_left _))
        ((K.continuous.comp (Continuous.prodMk_left _)).const_smul c) (funext fun t ↦ ?_) 0 ?_
      · change p (K (t, e')) = p (c • K (t, e))
        rw [hp.map_smul, hK, hK]
        have h4 : (⟨p e'.1, e'.2⟩ : F) = ⟨p e.1, e.2⟩ := Subtype.ext ((congrArg p he).trans (hp.map_smul c))
        exact congrArg (fun x : F ↦ H (t, x)) h4
      · rw [hK0, hK0, he]
    exact congrFun h3 t

variable [AddCommGroup L] [TopologicalSpace L] {φ : L → X → X} {Y : Set X} {Φ : L → E → E} {A : E → L} {n : C → L}

/-- `T` is kept by the action, and the angles tell its points apart. -/
structure AngleSet (p : E → X) (φ : L → X → X) (Y : Set X) (A : E → L) (T : Set X) : Prop where
  sub : T ⊆ Y
  maps : ∀ a, ∀ x ∈ T, φ a x ∈ T
  eq : ∀ e e', p e ∈ T → p e' ∈ T → A e = A e' → p e = p e'

/-- `A` are angles for the action `φ` of `L` on `Y`, for its lift `Φ`, and for the group `C`. -/
structure Angles [Group C] [MulAction C E] (p : E → X) (φ : L → X → X) (Y : Set X) (Φ : L → E → E) (A : E → L)
    (n : C → L) : Prop where
  acts : ActsOn φ Y
  lift : IsFlowLift p φ Y Φ
  cont : Continuous A
  turn : ∀ a e, p e ∈ Y → A (Φ a e) = A e + a
  count : ∀ c e, A (c • e) = A e + n c

namespace Angles

variable [Group C] [MulAction C E] {T T' F F' : Set X} (h : Angles p φ Y Φ A n)
include h

theorem base_mem (hT : AngleSet p φ Y A T) {e : E} (he : p e ∈ T) : p (Φ (-A e) e) ∈ T := by
  rw [h.lift.proj _ _ (hT.sub he)]
  exact hT.maps _ _ he

theorem base_angle (hT : AngleSet p φ Y A T) {e : E} (he : p e ∈ T) : A (Φ (-A e) e) = 0 := by
  rw [h.turn _ _ (hT.sub he), add_neg_cancel]

variable [IsTopologicalAddGroup L] [PreconnectedSpace L]

theorem base_eq (cov : IsCoveringMap p) (hT : AngleSet p φ Y A T) {e : E} (he : p e ∈ T) :
    Φ (A e) (Φ (-A e) e) = e := by
  rw [h.lift.add cov h.acts (hT.sub he), add_neg_cancel, h.lift.zero _ (hT.sub he)]

/-- **An element of the group that keeps a component over `F` and all angles is `1`.** -/
theorem stab (hp : IsQuotientCoveringMap p C) (hF : Shrinks F T) (hT : AngleSet p φ Y A T) {x e : E} {c : C}
    (he : e ∈ connectedComponentIn (p ⁻¹' F) x) (hce : c • e ∈ connectedComponentIn (p ⁻¹' F) x) (hc : n c = 0) :
    c = 1 := by
  obtain ⟨K, -, -, KT, Kc⟩ := hF.lift hp
  have cov := hp.isCoveringMap
  haveI : PreconnectedSpace (connectedComponentIn (p ⁻¹' F) x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have hZ : ∀ z : connectedComponentIn (p ⁻¹' F) x, z.1 ∈ p ⁻¹' F := fun z ↦ connectedComponentIn_subset _ _ z.2
  let R : connectedComponentIn (p ⁻¹' F) x → E := fun z ↦ K (1, ⟨z.1, hZ z⟩)
  have hR : Continuous R := K.continuous.comp (continuous_const.prodMk (continuous_subtypeVal.subtype_mk _))
  have hRT : ∀ z, p (R z) ∈ T := fun z ↦ KT _
  let B : connectedComponentIn (p ⁻¹' F) x → E := fun z ↦ Φ (-A (R z)) (R z)
  have hB : Continuous B := h.lift.continuous (h.cont.comp hR).neg hR fun z ↦ hT.sub (hRT z)
  have hconst : ∀ z z', B z = B z' := fun z z' ↦
    congrFun (cov.eq_of_comp_eq (g₂ := fun _ ↦ B z') hB continuous_const (funext fun w ↦
      hT.eq _ _ (h.base_mem hT (hRT w)) (h.base_mem hT (hRT z'))
        ((h.base_angle hT (hRT w)).trans (h.base_angle hT (hRT z')).symm)) z' rfl) z
  have h1 : R ⟨c • e, hce⟩ = c • R ⟨e, he⟩ := Kc c _ _ rfl 1
  have h2 : A (R ⟨c • e, hce⟩) = A (R ⟨e, he⟩) := by rw [h1, h.count, hc, add_zero]
  have h3 : R ⟨c • e, hce⟩ = R ⟨e, he⟩ :=
    calc R ⟨c • e, hce⟩ = Φ (A (R ⟨c • e, hce⟩)) (B ⟨c • e, hce⟩) := (h.base_eq cov hT (hRT _)).symm
      _ = Φ (A (R ⟨e, he⟩)) (B ⟨e, he⟩) := by rw [h2, hconst ⟨c • e, hce⟩ ⟨e, he⟩]
      _ = R ⟨e, he⟩ := h.base_eq cov hT (hRT _)
  haveI := hp.isCancelSMul
  exact IsCancelSMul.eq_one_of_smul (h1.symm.trans h3)

variable [Module ℝ L] [ContinuousSMul ℝ L]

/-- **The points over `F'` in one component over `F` form a contractible space**, if there are any. -/
theorem contractible (hp : IsQuotientCoveringMap p C) (hF : Shrinks F T) (hT : AngleSet p φ Y A T)
    (hF' : Shrinks F' T') (hT' : AngleSet p φ Y A T') (hTF : T' ⊆ F') (hsub : F' ⊆ F) {x : E}
    (hne : ∃ z ∈ connectedComponentIn (p ⁻¹' F) x, p z ∈ F') :
    ContractibleSpace {z : E | z ∈ connectedComponentIn (p ⁻¹' F) x ∧ p z ∈ F'} := by
  obtain ⟨K, K0, KF, KT, -⟩ := hF'.lift hp
  have cov := hp.isCoveringMap
  let Z : Set E := {z | z ∈ connectedComponentIn (p ⁻¹' F) x ∧ p z ∈ F'}
  let R : Z → E := fun z ↦ K (1, ⟨z.1, z.2.2⟩)
  have hR : Continuous R := K.continuous.comp (continuous_const.prodMk (continuous_subtypeVal.subtype_mk _))
  have hRT : ∀ z, p (R z) ∈ T' := fun z ↦ KT _
  have hKC : ∀ (z : Z) (t : I), K (t, ⟨z.1, z.2.2⟩) ∈ connectedComponentIn (p ⁻¹' F) x := fun z ↦
    mem_component (f := fun t : I ↦ K (t, ⟨z.1, z.2.2⟩)) (K.continuous.comp (Continuous.prodMk_left _))
      (fun t ↦ hsub (KF t _)) (b₀ := 0) (by
        rw [K0]
        exact z.2.1)
  -- turning a point over the torus stays in the component
  have hturn : ∀ (a : L) {e : E}, p e ∈ T' → p (Φ a e) ∈ T' := fun a e he ↦ by
    rw [h.lift.proj _ _ (hT'.sub he)]
    exact hT'.maps _ _ he
  have hΦC : ∀ {e : E}, p e ∈ T' → e ∈ connectedComponentIn (p ⁻¹' F) x →
      ∀ a, Φ a e ∈ connectedComponentIn (p ⁻¹' F) x := fun {e} he hC ↦
    mem_component (f := fun a : L ↦ Φ a e)
      (h.lift.continuous continuous_id continuous_const fun _ ↦ hT'.sub he) (fun a ↦ hsub (hTF (hturn a he)))
      (b₀ := 0) (by
        rw [h.lift.zero _ (hT'.sub he)]
        exact hC)
  let B : Z → E := fun z ↦ Φ (-A (R z)) (R z)
  have hBT : ∀ z, p (B z) ∈ T' := fun z ↦ h.base_mem hT' (hRT z)
  have hBC : ∀ z, B z ∈ connectedComponentIn (p ⁻¹' F) x := fun z ↦ hΦC (hRT z) (hKC z 1) _
  have hB0 : ∀ z, A (B z) = 0 := fun z ↦ h.base_angle hT' (hRT z)
  have hconst : ∀ z z', B z = B z' := by
    intro z z'
    have h1 : p (B z) = p (B z') := hT'.eq _ _ (hBT z) (hBT z') ((hB0 z).trans (hB0 z').symm)
    obtain ⟨c, hc⟩ := hp.apply_eq_iff_mem_orbit.1 h1
    have hc' : c • B z' = B z := hc
    have h2 : n c = 0 := by
      have h3 := h.count c (B z')
      rw [hc', hB0, hB0, zero_add] at h3
      exact h3.symm
    have h4 : c = 1 := h.stab hp hF hT (hBC z') (by rw [hc']; exact hBC z) h2
    rw [← hc', h4, one_smul]
  obtain ⟨z₀, hz₀, hz₀'⟩ := hne
  let o : Z := ⟨B ⟨z₀, hz₀, hz₀'⟩, hBC _, hTF (hBT _)⟩
  have ho : ∀ z, B z = o.1 := fun z ↦ hconst z _
  have hoT : p o.1 ∈ T' := hBT _
  let r : C(Z, Z) := ⟨fun z ↦ ⟨R z, hKC z 1, hTF (hRT z)⟩, hR.subtype_mk _⟩
  have h1 : (ContinuousMap.id Z).Homotopic r := by
    refine ⟨⟨⟨fun q ↦ ⟨K (q.1, ⟨q.2.1, q.2.2.2⟩), hKC q.2 q.1, KF _ _⟩, ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · exact (K.continuous.comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))).subtype_mk _
    · exact Subtype.ext (K0 _)
    · rfl
  have h2 : r.Homotopic (ContinuousMap.const Z o) := by
    refine ⟨⟨⟨fun q ↦ ⟨Φ ((1 - (q.1 : ℝ)) • A (R q.2)) o.1, hΦC hoT o.2.1 _, hTF (hturn _ hoT)⟩, ?_⟩,
      fun z ↦ Subtype.ext ?_, fun z ↦ Subtype.ext ?_⟩⟩
    · exact (h.lift.continuous (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst))).smul
        (h.cont.comp (hR.comp continuous_snd))) continuous_const fun _ ↦ hT'.sub hoT).subtype_mk _
    · change Φ ((1 - ((0 : I) : ℝ)) • A (R z)) o.1 = R z
      rw [Set.Icc.coe_zero, sub_zero, one_smul, ← ho z]
      exact h.base_eq cov hT' (hRT z)
    · change Φ ((1 - ((1 : I) : ℝ)) • A (R z)) o.1 = o.1
      rw [Set.Icc.coe_one, sub_self, zero_smul]
      exact h.lift.zero _ (hT'.sub hoT)
  exact (contractible_iff_id_nullhomotopic Z).2 ⟨o, h1.trans h2⟩

end Angles

/-- A retract of a contractible space is contractible. -/
theorem contractible_of_retract {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] [ContractibleSpace Z]
    (i : C(Z', Z)) (r : C(Z, Z')) (h : ∀ z, r (i z) = z) : ContractibleSpace Z' := by
  refine (contractible_iff_id_nullhomotopic Z').2 ?_
  have e : ContinuousMap.id Z' = (r.comp (ContinuousMap.id Z)).comp i := ContinuousMap.ext fun z ↦ (h z).symm
  rw [e]
  exact ((id_nullhomotopic Z).comp_right r).comp_left i

/-- A contractible space is simply connected and has no homology in positive degrees. -/
theorem IsWeakPoint.of_contractible (Z : Type) [TopologicalSpace Z] [ContractibleSpace Z] : IsWeakPoint Z :=
  ⟨inferInstance, fun _ hi ↦ Construction.isZero_homology_of_contractible hi⟩

end

end AsphericalHopfQuestion.Aspherical
