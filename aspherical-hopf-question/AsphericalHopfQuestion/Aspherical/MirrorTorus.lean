/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.MirrorMoves
public import AsphericalHopfQuestion.Aspherical.ThetaHeight

/-!
# The mirrors in the covering of `Theta`

Let `E` be the covering of `Theta`. The direction of each pair lifts to a function `E → ℝ` (`exists_angles`), the *angle*. For
a cell `r` let `S.mid r` be the vertices whose pair has the value `v2` in `r`. The torus of these pairs acts (`whirl`), and
together with the angles this is a system of `Angles` in the sense of `MirrorLifts.lean` (`angles_whirl`). The mirrors of a
chain of cells shrink to a set on which the angles tell the points apart (`angleSet_Ends`). So:

* `contractible_Face`: in one component of the lift of the mirror of `r`, the points in all mirrors of a chain with the
  largest cell `r` form a contractible space;
* `eq_one_of_Face`: an element of the group that keeps such a component and changes no angle is `1`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology

noncomputable section

/-! ## 1. Angles for some of the pairs -/

section Pad

variable {V : Type} {M : Set V}

open Classical in
/-- Angles for the vertices of `M`, and `0` for all others. -/
def pad (a : M → ℝ) (y : V) : ℝ := if h : y ∈ M then a ⟨y, h⟩ else 0

theorem pad_mem (a : M → ℝ) (y : M) : pad a y.1 = a y := dif_pos y.2

theorem pad_not (a : M → ℝ) {y : V} (h : y ∉ M) : pad a y = 0 := dif_neg h

theorem pad_zero : pad (0 : M → ℝ) = 0 := by
  funext y
  by_cases h : y ∈ M
  · exact pad_mem 0 ⟨y, h⟩
  · exact pad_not 0 h

theorem pad_add (a b : M → ℝ) : pad (a + b) = pad a + pad b := by
  funext y
  change pad (a + b) y = pad a y + pad b y
  by_cases h : y ∈ M
  · exact (pad_mem (a + b) ⟨y, h⟩).trans (congrArg₂ (· + ·) (pad_mem a ⟨y, h⟩) (pad_mem b ⟨y, h⟩)).symm
  · rw [pad_not _ h, pad_not _ h, pad_not _ h, add_zero]

theorem continuous_pad (y : V) : Continuous fun a : M → ℝ ↦ pad a y := by
  by_cases h : y ∈ M
  · have e : (fun a : M → ℝ ↦ pad a y) = fun a ↦ a ⟨y, h⟩ := funext fun a ↦ pad_mem a ⟨y, h⟩
    rw [e]
    exact continuous_apply _
  · have e : (fun a : M → ℝ ↦ pad a y) = fun _ ↦ 0 := funext fun a ↦ pad_not a h
    rw [e]
    exact continuous_const

end Pad

/-- Away from `2` the scale is injective. -/
theorem HalfCube.scale_inj {a b : ℝ} (h : scale a = scale b) (h2 : scale a ≠ 2) : a = b := by
  rcases lt_or_gt_of_ne h2 with e | e
  · have h3 := scale_of_lt_two e
    have h4 := scale_of_lt_two (h.symm.trans_lt e)
    linarith
  · have h3 := scale_of_two_lt e
    have h4 := scale_of_two_lt (e.trans_eq h)
    linarith

namespace Sphere

open HalfCube HalfCube.Val

variable {V J : Type} {G : SimpleGraph V} (S : Sphere G J) {r : Cell S.U}

/-! ## 2. The torus of the pairs in the middle -/

/-- The points at which all pairs of `mid r` are near the middle. -/
def MidPairs (r : Cell S.U) : Set S.Theta := {x | ∀ y ∈ S.mid r, ‖S.om y x.1‖ ≤ 1 / 2}

theorem whirl_mem (a : S.mid r → ℝ) {x : S.Theta} (hx : x ∈ S.MidPairs r) : S.rot (pad a) x.1 ∈ S.Theta :=
  S.rot_mem_Theta x.2 fun y hy ↦ hx y (not_not.1 fun h ↦ hy (pad_not a h))

open Classical in
/-- Turn the pairs of `mid r`. -/
def whirl (r : Cell S.U) (a : S.mid r → ℝ) (x : S.Theta) : S.Theta :=
  if hx : x ∈ S.MidPairs r then ⟨S.rot (pad a) x.1, S.whirl_mem a hx⟩ else x

theorem whirl_eq (a : S.mid r → ℝ) {x : S.Theta} (hx : x ∈ S.MidPairs r) :
    S.whirl r a x = ⟨S.rot (pad a) x.1, S.whirl_mem a hx⟩ := dif_pos hx

theorem whirl_val (a : S.mid r → ℝ) {x : S.Theta} (hx : x ∈ S.MidPairs r) : (S.whirl r a x).1 = S.rot (pad a) x.1 :=
  congrArg Subtype.val (S.whirl_eq a hx)

theorem whirl_maps (a : S.mid r → ℝ) {x : S.Theta} (hx : x ∈ S.MidPairs r) : S.whirl r a x ∈ S.MidPairs r := fun y hy ↦ by
  rw [S.whirl_val a hx, S.norm_om_rot]
  exact hx y hy

theorem actsOn_whirl (r : Cell S.U) : ActsOn (S.whirl r) (S.MidPairs r) where
  cont := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (Set.univ ×ˢ S.MidPairs r).domRestrict (fun q : (S.mid r → ℝ) × S.Theta ↦ S.whirl r q.1 q.2) =
        fun q : (Set.univ ×ˢ S.MidPairs r : Set ((S.mid r → ℝ) × S.Theta)) ↦
          (⟨S.rot (pad q.1.1) q.1.2.1, S.whirl_mem q.1.1 q.2.2⟩ : S.Theta) := funext fun q ↦ S.whirl_eq q.1.1 q.2.2
    rw [e]
    refine Continuous.subtype_mk ?_ _
    exact S.continuous_tw (f := fun (q : (Set.univ ×ˢ S.MidPairs r : Set ((S.mid r → ℝ) × S.Theta))) y ↦
      turn (pad q.1.1 y)) (g := fun q ↦ q.1.2.1) (fun y ↦ continuous_turn.comp ((continuous_pad y).comp
        (continuous_fst.comp continuous_subtypeVal))) (continuous_subtypeVal.comp
          (continuous_snd.comp continuous_subtypeVal))
  maps a _ hx := S.whirl_maps a hx
  zero x hx := Subtype.ext (by rw [S.whirl_val 0 hx, pad_zero, S.rot_zero])
  add a b x hx := Subtype.ext (by
    rw [S.whirl_val a (S.whirl_maps b hx), S.whirl_val b hx, S.rot_rot, S.whirl_val (a + b) hx, pad_add])

theorem om_eq_of_dir {y : V} {x : S.Theta} (h : ‖S.om y x.1‖ = 1 / 4) : S.om y x.1 = S.dir y x * (1 / 4 : ℝ) := by
  rw [dir, h]
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (by norm_num))).symm

section Mirrors

variable [Nonempty V] {σ : Finset (Cell S.U)}

/-- Turning the pairs of `mid r` keeps the end of the movement. -/
theorem whirl_Ends (h : Stack σ r) (a : S.mid r → ℝ) {x : S.Theta} (hx : x ∈ S.Ends σ r) :
    S.whirl r a x ∈ S.Ends σ r := by
  have hm : x ∈ S.MidPairs r := fun y hy ↦ (hx.2.2.1 y hy).le.trans (by norm_num)
  have e := S.whirl_val a hm
  have h01 := S.inCube_Theta x
  have hc : ∀ v, (S.whirl r a x).1 v = x.1 v ∨
      (1 / 5 ≤ x.1 v ∧ x.1 v ≤ 4 / 5) ∧ 1 / 5 ≤ (S.whirl r a x).1 v ∧ (S.whirl r a x).1 v ≤ 4 / 5 := fun v ↦ by
    rw [e]
    rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
    · by_cases hy : y ∈ S.mid r
      · have h1 : ‖S.om y x.1‖ ≤ 5 / 16 := (hx.2.2.1 y hy).le.trans (by norm_num)
        exact Or.inr ⟨S.om_near' h1 b, S.om_near' ((S.norm_om_rot _ x.1 y).le.trans h1) b⟩
      · exact Or.inl (S.rot_of_zero x.1 (pad_not a hy) b)
    · exact Or.inl (S.rot_of_ne _ x.1 hv)
  have h1 : ‖x.1‖ = 1 := by
    obtain ⟨v, hv⟩ := S.face_one h x hx.1
    exact norm_eq_of (fun v ↦ (h01 v).1) (fun v ↦ (h01 v).2) hv
  refine ⟨fun r' hr' ↦ ?_, fun v ↦ ?_, fun y hy ↦ ?_, fun v hv hfree ↦ ?_⟩
  · exact (mir_congr (fun v ↦ (h01 v).1) (fun v ↦ (S.inCube_Theta (S.whirl r a x) v).1) (by rw [h1]; norm_num) hc r').trans
      (hx.1 r' hr')
  · rcases hc v with e' | ⟨h2, h3⟩
    · rw [e']
      exact hx.2.1 v
    · rw [scale_mid h3.1 h3.2, ← hx.2.1 v, scale_mid h2.1 h2.2]
  · rw [e, S.norm_om_rot]
    exact hx.2.2.1 y hy
  · have h2 : (S.whirl r a x).1 v = x.1 v := by
      rw [e]
      rcases S.pair_or v with ⟨y, b, rfl⟩ | hv'
      · exact S.rot_of_zero x.1 (pad_not a fun hy ↦ hfree y hy b rfl) b
      · exact S.rot_of_ne _ x.1 hv'
    rw [h2]
    exact hx.2.2.2 v hv hfree

/-- **The angles tell the points at the end of the movement apart.** -/
theorem angleSet_Ends (h : Stack σ r) {E : Type} [TopologicalSpace E] {p : E → S.Theta} {A : E → S.mid r → ℝ}
    (hA : ∀ e (y : S.mid r), turn (A e y) = S.dir y.1 (p e)) :
    AngleSet p (S.whirl r) (S.MidPairs r) A (S.Ends σ r) where
  sub _ hx y hy := (hx.2.2.1 y hy).le.trans (by norm_num)
  maps a _ hx := S.whirl_Ends h a hx
  eq e e' he he' hAA := Subtype.ext (funext fun v ↦ by
    by_cases hv : r v = v2
    · rcases S.mid_or r v with ⟨y, hy, b, rfl⟩ | hfree
      · have h1 : S.dir y (p e) = S.dir y (p e') := (hA e ⟨y, hy⟩).symm.trans
          ((congrArg (fun a : S.mid r → ℝ ↦ turn (a ⟨y, hy⟩)) hAA).trans (hA e' ⟨y, hy⟩))
        have h2 : S.om y (p e).1 = S.om y (p e').1 := by
          rw [S.om_eq_of_dir (he.2.2.1 y hy), S.om_eq_of_dir (he'.2.2.1 y hy), h1]
        rw [← S.coord_om_eq y b (p e).1, ← S.coord_om_eq y b (p e').1, h2]
      · exact (he.2.2.2 v hv hfree).trans (he'.2.2.2 v hv hfree).symm
    · refine scale_inj ((he.2.1 v).trans (he'.2.1 v).symm) ?_
      rw [he.2.1 v]
      exact fun h2 ↦ hv ((h.mean_eq_two_iff v).1 h2))

end Mirrors

/-! ## 3. The angles on the covering of `Theta` -/

section Cover

variable [Fintype V] [DecidableEq V] [Nonempty V] {Γ : Type} [Group Γ] {γ : Voltage G Γ} {E : Type}
  [TopologicalSpace E] [MulAction γ.Cgrp E] {p : E → S.Theta}

/-- **The angle of each pair is a function on the covering**, and the group changes it by the number of turns. -/
theorem exists_angles (hf : γ.transport.Full) (hE : IsThetaCover S γ p) :
    ∃ (A : V → E → ℝ) (n : V → γ.Cgrp →* Multiplicative ℤ), (∀ y, Continuous (A y)) ∧
      (∀ y e, turn (A y e) = S.dir y (p e)) ∧
      (∀ y c e, A y (c • e) = A y e + (Multiplicative.toAdd (n y c) : ℤ)) ∧ (∀ y a, n y (γ.ofG a) = 1) ∧
      ∀ y z, n y (γ.t z) = Multiplicative.ofAdd ((Pi.single y 1 : V → ℤ) z) := by
  have h : ∀ y, ∃ (k : E → ℝ) (χ : γ.Cgrp →* Multiplicative ℤ), Continuous k ∧ (∀ e, turn (k e) = S.dir y (p e)) ∧
      (∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ)) ∧ (∀ a, χ (γ.ofG a) = 1) ∧
      ∀ z, χ (γ.t z) = Multiplicative.ofAdd ((Pi.single y 1 : V → ℤ) z) := fun y ↦ by
    obtain ⟨k, χ, h1, h2, h3, h4, h5, -⟩ := S.exists_level γ 1 (S.circ_dir γ y) hf hE
    exact ⟨k, χ, h1, h2, h3, h4, h5⟩
  choose A n h1 h2 h3 h4 h5 using h
  exact ⟨A, n, h1, h2, h3, h4, h5⟩

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- The angles, the torus of the pairs of `mid r`, and the group of the covering fit together. -/
theorem angles_whirl {A : V → E → ℝ} {n : V → γ.Cgrp →* Multiplicative ℤ} (h1 : ∀ y, Continuous (A y))
    (h2 : ∀ y e, turn (A y e) = S.dir y (p e))
    (h3 : ∀ y c e, A y (c • e) = A y e + (Multiplicative.toAdd (n y c) : ℤ)) (r : Cell S.U)
    {Φ : (S.mid r → ℝ) → E → E} (hΦ : IsFlowLift p (S.whirl r) (S.MidPairs r) Φ) :
    Angles p (S.whirl r) (S.MidPairs r) Φ (fun e (y : S.mid r) ↦ A y.1 e)
      fun c (y : S.mid r) ↦ ((Multiplicative.toAdd (n y.1 c) : ℤ) : ℝ) where
  acts := S.actsOn_whirl r
  lift := hΦ
  cont := continuous_pi fun y ↦ h1 y.1
  turn a e he := funext fun y ↦ by
    have hc : Continuous fun a : S.mid r → ℝ ↦ A y.1 (Φ a e) - A y.1 e - a y :=
      (((h1 y.1).comp (hΦ.continuous continuous_id continuous_const fun _ ↦ he)).sub continuous_const).sub
        (continuous_apply y)
    have ht : ∀ a : S.mid r → ℝ, Sphere.turn (A y.1 (Φ a e) - A y.1 e - a y) = 1 := fun a ↦ by
      have h4 : Sphere.turn (A y.1 (Φ a e)) = Sphere.turn (a y + A y.1 e) := by
        rw [h2, hΦ.proj a e he, S.dir_rot (S.whirl_val a he), pad_mem, turn_add, h2]
      obtain ⟨m, hm⟩ := turn_eq_turn h4
      refine turn_eq_one_iff.2 ⟨m, ?_⟩
      rw [← hm]
      ring
    have h5 : A y.1 (Φ a e) - A y.1 e - a y = A y.1 (Φ 0 e) - A y.1 e - (0 : S.mid r → ℝ) y :=
      eq_of_turn_eq_one hc ht a 0
    rw [hΦ.zero e he, Pi.zero_apply] at h5
    change A y.1 (Φ a e) = A y.1 e + a y
    linarith
  count c e := funext fun y ↦ h3 y.1 c e

variable {σ : Finset (Cell S.U)}

/-- **An element of the group that keeps a component of the lift of a mirror, and changes no angle, is `1`.** -/
theorem eq_one_of_Face (hE : IsThetaCover S γ p) {A : V → E → ℝ} {n : V → γ.Cgrp →* Multiplicative ℤ}
    (h1 : ∀ y, Continuous (A y)) (h2 : ∀ y e, turn (A y e) = S.dir y (p e))
    (h3 : ∀ y c e, A y (c • e) = A y e + (Multiplicative.toAdd (n y c) : ℤ)) {x : E} {c : γ.Cgrp}
    (hx : p x ∈ S.Face {r}) (hc : c • x ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x) (hn : ∀ y, n y c = 1) :
    c = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_lift hE.covering.isCoveringMap (S.actsOn_whirl r)
  refine (S.angles_whirl h1 h2 h3 r hΦ).stab hE.covering (S.shrinks_Face (S.stack_single r))
    (S.angleSet_Ends (S.stack_single r) fun e y ↦ h2 y.1 e) (mem_connectedComponentIn hx) hc (funext fun y ↦ ?_)
  change ((Multiplicative.toAdd (n y.1 c) : ℤ) : ℝ) = 0
  rw [hn, toAdd_one, Int.cast_zero]

/-- **The mirrors of a chain of cells, in one component of the lift of the mirror of the largest cell, form a
contractible space.** -/
theorem contractible_Face (hf : γ.transport.Full) (hE : IsThetaCover S γ p) (h : Stack σ r) {x : E}
    (hx : p x ∈ S.Face {r}) :
    ContractibleSpace {z : E | z ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x ∧ p z ∈ S.Face σ} := by
  obtain ⟨A, n, h1, h2, h3, -, -⟩ := S.exists_angles hf hE
  have cov := hE.covering.isCoveringMap
  obtain ⟨Φ, hΦ⟩ := exists_lift cov (S.actsOn_whirl r)
  have hF := S.shrinks_Face (S.stack_single r)
  have hsub : S.Face σ ⊆ S.Face {r} := fun z hz r' hr' ↦ by
    rw [Finset.mem_singleton.1 hr']
    exact hz r h.mem
  refine (S.angles_whirl h1 h2 h3 r hΦ).contractible hE.covering hF
    (S.angleSet_Ends (S.stack_single r) fun e y ↦ h2 y.1 e) (S.shrinks_Face h)
    (S.angleSet_Ends h fun e y ↦ h2 y.1 e) (fun _ hz ↦ hz.1) hsub ?_
  -- there is a point in all mirrors
  obtain ⟨K, K0, KF, KT, -⟩ := hF.lift hE.covering
  obtain ⟨c, c0, cF, c1⟩ := S.exists_path_Face h (p (K (1, ⟨x, hx⟩))) (KT _)
  obtain ⟨Q, hQ, hQ0⟩ := cov.exists_path_lifts c (K (1, ⟨x, hx⟩)) c0
  have hQ' : ∀ t, p (Q t) = c t := fun t ↦ congrFun hQ t
  have hK : K (1, ⟨x, hx⟩) ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x :=
    mem_component (f := fun t : unitInterval ↦ K (t, ⟨x, hx⟩)) (K.continuous.comp (Continuous.prodMk_left _))
      (fun t ↦ KF t _) (b₀ := 0) (by
        rw [K0]
        exact mem_connectedComponentIn hx) 1
  refine ⟨Q 1, mem_component Q.continuous (fun t ↦ ?_) (b₀ := 0) (by rw [hQ0]; exact hK) 1, ?_⟩
  · change p (Q t) ∈ S.Face {r}
    rw [hQ']
    exact cF t
  · rw [hQ']
    exact c1

end Cover

end Sphere

end

end AsphericalHopfQuestion.Aspherical
