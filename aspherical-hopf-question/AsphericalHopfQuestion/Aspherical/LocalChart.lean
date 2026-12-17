/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Local charts from formulas

`Looks x y` says that a neighbourhood of `x` is homeomorphic to a neighbourhood of `y`, with `x` going to `y`. This
relation can be composed and multiplied. `Looks.ofSets` gives it for two subsets `A`, `B` of larger spaces from a pair of
formulas `f`, `g` that are inverse to each other where both are defined. `looks_reflect` carries such a chart over to the
space reflected in the zeros of functions. `LocEuc.charted` makes a charted space from charts at all points.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology

noncomputable section

/-- Near `x` the space `X` looks like the space `Y` near `y`. -/
def Looks {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e x = y

namespace Looks

variable {X Y Z X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace X']
  [TopologicalSpace Y']

theorem trans {x : X} {y : Y} {z : Z} (h : Looks x y) (h' : Looks y z) : Looks x z := by
  obtain ⟨e, hx, rfl⟩ := h
  obtain ⟨e', hy, rfl⟩ := h'
  refine ⟨e.trans e', ?_, rfl⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, hy⟩

theorem symm {x : X} {y : Y} (h : Looks x y) : Looks y x := by
  obtain ⟨e, hx, rfl⟩ := h
  exact ⟨e.symm, e.map_source hx, e.left_inv hx⟩

theorem prod {x : X} {y : Y} {x' : X'} {y' : Y'} (h : Looks x y) (h' : Looks x' y') : Looks (x, x') (y, y') := by
  obtain ⟨e, hx, rfl⟩ := h
  obtain ⟨e', hx', rfl⟩ := h'
  exact ⟨e.prod e', ⟨hx, hx'⟩, rfl⟩

theorem ofHomeo (e : X ≃ₜ Y) (x : X) : Looks x (e x) :=
  ⟨e.toOpenPartialHomeomorph, Set.mem_univ x, rfl⟩

theorem refl (x : X) : Looks x x := ofHomeo (Homeomorph.refl X) x

/-- **A local chart between two subsets of larger spaces, from two formulas.** The formulas `f` and `g` are continuous on
the open parts `U` and `V`, and they are inverse to each other at all points for which both are defined. -/
theorem exists_ofSets {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {A : Set E} {B : Set F} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {f : E → F} {g : F → E} (hf : ContinuousOn f (A ∩ U))
    (hg : ContinuousOn g (B ∩ V)) (mf : ∀ a ∈ A, a ∈ U → f a ∈ V → f a ∈ B)
    (mg : ∀ b ∈ B, b ∈ V → g b ∈ U → g b ∈ A) (gf : ∀ a ∈ A, a ∈ U → f a ∈ V → g (f a) = a)
    (fg : ∀ b ∈ B, b ∈ V → g b ∈ U → f (g b) = b) (x : A) (hx : (x : E) ∈ U) (y : B) (hxy : f x = y)
    (hy : (y : F) ∈ V) : ∃ e : OpenPartialHomeomorph A B, x ∈ e.source ∧ e x = y ∧
      ∀ a ∈ e.source, (a : E) ∈ U ∧ (e a : F) = f a := by
  classical
  obtain ⟨f', hf'⟩ : ∃ f' : A → B, ∀ a : A, f a ∈ B → (f' a : F) = f a :=
    ⟨fun a => if h : f a ∈ B then ⟨f a, h⟩ else y, fun a h => congrArg Subtype.val
      (dif_pos h : (if h : f a ∈ B then (⟨f a, h⟩ : B) else y) = ⟨f a, h⟩)⟩
  obtain ⟨g', hg'⟩ : ∃ g' : B → A, ∀ b : B, g b ∈ A → (g' b : E) = g b :=
    ⟨fun b => if h : g b ∈ A then ⟨g b, h⟩ else x, fun b h => congrArg Subtype.val
      (dif_pos h : (if h : g b ∈ A then (⟨g b, h⟩ : A) else x) = ⟨g b, h⟩)⟩
  have ef : ∀ a : A, (a : E) ∈ U → f a ∈ V → (f' a : F) = f a := fun a h1 h2 => hf' a (mf a a.2 h1 h2)
  have eg : ∀ b : B, (b : F) ∈ V → g b ∈ U → (g' b : E) = g b := fun b h1 h2 => hg' b (mg b b.2 h1 h2)
  have cf : ContinuousOn (fun a : A => f a) {a : A | (a : E) ∈ U} :=
    hf.comp continuous_subtypeVal.continuousOn fun a ha => ⟨a.2, ha⟩
  have cg : ContinuousOn (fun b : B => g b) {b : B | (b : F) ∈ V} :=
    hg.comp continuous_subtypeVal.continuousOn fun b hb => ⟨b.2, hb⟩
  have key : ∃ e : OpenPartialHomeomorph A B, e.source = {a : A | (a : E) ∈ U ∧ f a ∈ V} ∧ ∀ a, e a = f' a := by
    refine ⟨{ toFun := f'
              invFun := g'
              source := {a : A | (a : E) ∈ U ∧ f a ∈ V}
              target := {b : B | (b : F) ∈ V ∧ g b ∈ U}
              map_source' := ?_
              map_target' := ?_
              left_inv' := ?_
              right_inv' := ?_
              continuousOn_toFun := ?_
              continuousOn_invFun := ?_
              open_source := cf.isOpen_inter_preimage (hU.preimage continuous_subtypeVal) hV
              open_target := cg.isOpen_inter_preimage (hV.preimage continuous_subtypeVal) hU }, rfl, fun _ => rfl⟩
    · rintro a ⟨h1, h2⟩
      show (f' a : F) ∈ V ∧ g (f' a) ∈ U
      rw [ef a h1 h2, gf a a.2 h1 h2]
      exact ⟨h2, h1⟩
    · rintro b ⟨h1, h2⟩
      show (g' b : E) ∈ U ∧ f (g' b) ∈ V
      rw [eg b h1 h2, fg b b.2 h1 h2]
      exact ⟨h2, h1⟩
    · rintro a ⟨h1, h2⟩
      apply Subtype.ext
      have h3 := ef a h1 h2
      have h4 := gf a a.2 h1 h2
      rw [eg (f' a) (by rw [h3]; exact h2) (by rw [h3, h4]; exact h1), h3, h4]
    · rintro b ⟨h1, h2⟩
      apply Subtype.ext
      have h3 := eg b h1 h2
      have h4 := fg b b.2 h1 h2
      rw [ef (g' b) (by rw [h3]; exact h2) (by rw [h3, h4]; exact h1), h3, h4]
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (cf.mono ?_).congr ?_
      · rintro a ⟨h1, _⟩
        exact h1
      · rintro a ⟨h1, h2⟩
        exact ef a h1 h2
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine (cg.mono ?_).congr ?_
      · rintro b ⟨h1, _⟩
        exact h1
      · rintro b ⟨h1, h2⟩
        exact eg b h1 h2
  obtain ⟨e, he, he'⟩ := key
  have h2 : f x ∈ V := by
    rw [hxy]
    exact hy
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [he]
    exact ⟨hx, h2⟩
  · rw [he']
    exact Subtype.ext ((ef x hx h2).trans hxy)
  · intro a ha
    rw [he] at ha
    obtain ⟨h3, h4⟩ := ha
    rw [he']
    exact ⟨h3, ef a h3 h4⟩

/-- The same, without the formulas in the conclusion. -/
theorem ofSets {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {A : Set E} {B : Set F} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {f : E → F} {g : F → E} (hf : ContinuousOn f (A ∩ U))
    (hg : ContinuousOn g (B ∩ V)) (mf : ∀ a ∈ A, a ∈ U → f a ∈ V → f a ∈ B)
    (mg : ∀ b ∈ B, b ∈ V → g b ∈ U → g b ∈ A) (gf : ∀ a ∈ A, a ∈ U → f a ∈ V → g (f a) = a)
    (fg : ∀ b ∈ B, b ∈ V → g b ∈ U → f (g b) = b) (x : A) (hx : (x : E) ∈ U) (y : B) (hxy : f x = y)
    (hy : (y : F) ∈ V) : Looks x y := by
  obtain ⟨e, h1, h2, _⟩ := exists_ofSets hU hV hf hg mf mg gf fg x hx y hxy hy
  exact ⟨e, h1, h2⟩

end Looks

/-! ## Reflection in the zeros of functions -/

end

end AsphericalHopfQuestion.Aspherical
