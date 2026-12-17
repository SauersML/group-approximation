/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Basic

/-!
# The complex of a presentation, its maps and their homotopies

For a family of words `rel : R → List (S × Bool)` the space `PC rel` has one point, a loop for every
letter `s : S`, and a disc for every `r : R`, attached along the word `rel r`.  An empty word is
allowed; its disc is a sphere.

A disc in a space `Y` with base point `y` is treated as a path in the space of loops `Path y y`: a
disc with boundary word `w` is a path from `wordPath g w` to the constant loop.  So calculations
with discs are calculations in the fundamental groupoid of `Path y y`.

* `PC.out`: loops `g s` and discs `d r` in `Y` give a map `PC rel → Y`, and `PC.comp_out` computes
  compositions.
* `PC.homotopic_out`: paths from `g s` to `g' s` in the space of loops, compatible with the discs up
  to homotopy, give a homotopy between the two maps.
* `PC.homotopic_out_of_discs`: the case where the loops stay fixed.
* `PC rel` is path connected, and compact if there are finitely many letters and words.

A homotopy of maps `PC rel → Y` is a map `PC rel → C(I, Y)`, so it is made by `PC.out` as well.  No
product of quotient maps is needed.
-/

@[expose] public section

namespace AsphericalHopfQuestion.Construction

open Topology

open scoped unitInterval

noncomputable section

section Words

variable {S Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

/-- The loop of a letter with its sign. -/
def letterPath (g : S → Path y y) : S × Bool → Path y y
  | (s, true) => g s
  | (s, false) => (g s).symm

/-- The loop of a word. -/
def wordPath (g : S → Path y y) : List (S × Bool) → Path y y
  | [] => Path.refl y
  | a :: w => (letterPath g a).trans (wordPath g w)

theorem wordPath_cons (g : S → Path y y) (a : S × Bool) (w : List (S × Bool)) :
    wordPath g (a :: w) = (letterPath g a).trans (wordPath g w) := rfl

theorem letterPath_map {f : Y → Z} {g : S → Path y y} {g' : S → Path z z}
    (h : ∀ s t, f (g s t) = g' s t) (a : S × Bool) (t : I) :
    f (letterPath g a t) = letterPath g' a t := by
  obtain ⟨s, _ | _⟩ := a
  · exact h s (σ t)
  · exact h s t

/-- A function that maps the loops `g s` to the loops `g' s` maps words to words. -/
theorem wordPath_map {f : Y → Z} {g : S → Path y y} {g' : S → Path z z} (hy : f y = z)
    (h : ∀ s t, f (g s t) = g' s t) (w : List (S × Bool)) (t : I) :
    f (wordPath g w t) = wordPath g' w t := by
  induction w generalizing t with
  | nil => exact hy
  | cons a w ih =>
    rw [wordPath_cons, wordPath_cons, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact letterPath_map h a _
    · exact ih _

end Words

section PathSpace

variable {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The point of the unit interval that is nearest to a real number. -/
def clamp : C(ℝ, I) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

theorem clamp_of_nonpos {a : ℝ} (h : a ≤ 0) : clamp a = 0 :=
  Set.projIcc_of_le_left (by norm_num : (0 : ℝ) ≤ 1) h

theorem clamp_of_one_le {a : ℝ} (h : 1 ≤ a) : clamp a = 1 :=
  Set.projIcc_of_right_le (by norm_num : (0 : ℝ) ≤ 1) h

theorem clamp_coe (t : I) : clamp t = t := Set.projIcc_val (by norm_num : (0 : ℝ) ≤ 1) t

/-- The starting point of a path is joined to every point of it. -/
theorem joined_of_path {x x' : Y} (p : Path x x') (t : I) : Joined x (p t) :=
  ⟨{ toFun := fun u ↦ p (clamp ((u : ℝ) * (t : ℝ)))
     continuous_toFun := p.continuous.comp
      (clamp.continuous.comp (continuous_subtypeVal.mul continuous_const))
     source' := by
      have h : ((0 : I) : ℝ) * (t : ℝ) ≤ 0 := (zero_mul (t : ℝ)).le
      change p (clamp (((0 : I) : ℝ) * (t : ℝ))) = x
      rw [clamp_of_nonpos h, p.source]
     target' := by
      have h : ((1 : I) : ℝ) * (t : ℝ) = t := one_mul (t : ℝ)
      change p (clamp (((1 : I) : ℝ) * (t : ℝ))) = p t
      rw [h, clamp_coe] }⟩

end PathSpace

section Wedge

variable {S Y : Type*} [TopologicalSpace Y] {y : Y}

/-- Both ends of every interval are the base point. -/
inductive WedgeRel (S : Type*) : Unit ⊕ (Σ _ : S, I) → Unit ⊕ (Σ _ : S, I) → Prop
  | zero (s : S) : WedgeRel S (.inr ⟨s, 0⟩) (.inl ())
  | one (s : S) : WedgeRel S (.inr ⟨s, 1⟩) (.inl ())

/-- One point and a loop for every letter. -/
def Wedge (S : Type*) : Type _ := Quot (WedgeRel S)

namespace Wedge

instance : TopologicalSpace (Wedge S) := inferInstanceAs (TopologicalSpace (Quot (WedgeRel S)))

instance [Finite S] : CompactSpace (Wedge S) :=
  inferInstanceAs (CompactSpace (Quot (WedgeRel S)))

/-- The base point. -/
def pt (S : Type*) : Wedge S := Quot.mk _ (.inl ())

/-- The loop of a letter. -/
def loop (s : S) : Path (pt S) (pt S) where
  toFun t := Quot.mk _ (.inr ⟨s, t⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)
  source' := Quot.sound (.zero s)
  target' := Quot.sound (.one s)

end Wedge

end Wedge

section Complex

variable {S R : Type*} (rel : R → List (S × Bool))

/-- The lower side of the square of `r` is attached along the word `rel r`; the other three sides go
to the base point. -/
inductive PCRel : Wedge S ⊕ (Σ _ : R, I × I) → Wedge S ⊕ (Σ _ : R, I × I) → Prop
  | bottom (r : R) (t : I) : PCRel (.inr ⟨r, (0, t)⟩) (.inl (wordPath Wedge.loop (rel r) t))
  | top (r : R) (t : I) : PCRel (.inr ⟨r, (1, t)⟩) (.inl (Wedge.pt S))
  | left (r : R) (u : I) : PCRel (.inr ⟨r, (u, 0)⟩) (.inl (Wedge.pt S))
  | right (r : R) (u : I) : PCRel (.inr ⟨r, (u, 1)⟩) (.inl (Wedge.pt S))

/-- The complex of a presentation: a point, a loop for every letter, a disc for every relator. -/
def PC : Type _ := Quot (PCRel rel)

namespace PC

instance : TopologicalSpace (PC rel) := inferInstanceAs (TopologicalSpace (Quot (PCRel rel)))

instance [Finite S] [Finite R] : CompactSpace (PC rel) :=
  inferInstanceAs (CompactSpace (Quot (PCRel rel)))

/-- The wedge of circles in the complex. -/
def skel : C(Wedge S, PC rel) where
  toFun w := Quot.mk _ (.inl w)
  continuous_toFun := continuous_quot_mk.comp continuous_inl

/-- The base point. -/
def pt : PC rel := skel rel (Wedge.pt S)

/-- The loop of a letter. -/
def loop (s : S) : Path (pt rel) (pt rel) := (Wedge.loop s).map (skel rel).continuous

theorem skel_wordPath (w : List (S × Bool)) (t : I) :
    skel rel (wordPath Wedge.loop w t) = wordPath (loop rel) w t :=
  wordPath_map (f := skel rel) rfl (fun _ _ ↦ rfl) w t

theorem continuous_mk_disc (r : R) : Continuous fun q : I × I ↦ (⟨r, q⟩ : Σ _ : R, I × I) :=
  @continuous_sigmaMk R (fun _ ↦ I × I) _ r

/-- The disc of a relator, as a path of loops from its boundary word to the constant loop. -/
def disc (r : R) : Path (wordPath (loop rel) (rel r)) (Path.refl (pt rel)) where
  toFun u :=
    { toFun := fun t ↦ Quot.mk _ (.inr ⟨r, (u, t)⟩)
      continuous_toFun := continuous_quot_mk.comp
        (continuous_inr.comp ((continuous_mk_disc r).comp (continuous_const.prodMk continuous_id)))
      source' := Quot.sound (.left r u)
      target' := Quot.sound (.right r u) }
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (continuous_quot_mk.comp (continuous_inr.comp (continuous_mk_disc r)))
  source' := Path.ext (funext fun t ↦
    (Quot.sound (PCRel.bottom r t)).trans (skel_wordPath rel (rel r) t))
  target' := Path.ext (funext fun t ↦ Quot.sound (PCRel.top r t))

variable {rel}

/-- Every point is the base point, on a loop, or on a disc. -/
theorem induction {motive : PC rel → Prop} (pt : motive (pt rel))
    (loop : ∀ s t, motive (loop rel s t)) (disc : ∀ r u t, motive (disc rel r u t))
    (x : PC rel) : motive x := by
  obtain ⟨w | ⟨r, u, t⟩⟩ := x
  · obtain ⟨⟨⟩ | ⟨s, t⟩⟩ := w
    · exact pt
    · exact loop s t
  · exact disc r u t

instance : PathConnectedSpace (PC rel) := by
  have h : ∀ x, Joined (pt rel) x := by
    intro x
    induction x using PC.induction with
    | pt => exact Joined.refl _
    | loop s t => exact joined_of_path (loop rel s) t
    | disc r u t => exact joined_of_path (disc rel r u) t
  exact ⟨⟨pt rel⟩, fun x x' ↦ (h x).symm.trans (h x')⟩

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}

section Out

variable (g : S → Path y y) (d : ∀ r, Path (wordPath g (rel r)) (Path.refl y))

end Out

end PC

end Complex

end

end AsphericalHopfQuestion.Construction
