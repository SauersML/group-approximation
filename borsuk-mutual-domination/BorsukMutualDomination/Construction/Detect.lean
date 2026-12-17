/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Complex
public import BorsukMutualDomination.Construction.StepSpace

/-!
# A loop in the complex of a presentation that is not contractible

Let `φ` map the letters of a presentation to a group `Q` so that every relator goes to `1`, and let
`w` be a word that does not go to `1`.  Then the loop of `w` in the complex `PC rel` is not
homotopic to the constant loop: `PC.wordPath_not_homotopic_refl`.  For a single letter this is
`PC.loop_not_homotopic_refl`.

The complex is mapped to the space `Detect.Cls Q` of `StepSpace.lean`, which has a contractible
covering space with group `Q`.  There the loop of a word lifts to a path from the constant function
`1` to the value of the word, and it is contractible exactly if this value is `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

noncomputable section

namespace Detect

/-! ## Words -/

section Words

variable {S Q : Type*} [Group Q] (φ : S → Q)

/-- The value of a letter with its sign. -/
def letterVal (a : S × Bool) : Q := cond a.2 (φ a.1) (φ a.1)⁻¹

/-- The loops of the letters. -/
def gens (s : S) : Path (base Q) (base Q) := loopOf (φ s)

theorem lifts_letterPath (a : Q) (l : S × Bool) :
    Lifts a (a * letterVal φ l) (letterPath (gens φ) l) := by
  obtain ⟨s, _ | _⟩ := l
  · have h := (lifts_loopOf (a * (φ s)⁻¹) (φ s)).symm
    rw [inv_mul_cancel_right] at h
    exact h
  · exact lifts_loopOf a (φ s)

/-- The loop of a word lifts to a path from `a` to `a` times the value of the word. -/
theorem lifts_wordPath (w : List (S × Bool)) (a : Q) :
    Lifts a (a * (w.map (letterVal φ)).prod) (wordPath (gens φ) w) := by
  induction w generalizing a with
  | nil =>
    rw [List.map_nil, List.prod_nil, mul_one]
    exact Lifts.refl a
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (lifts_letterPath φ a l).trans (ih _)

theorem lift_mk_eq (w : List (S × Bool)) :
    FreeGroup.lift φ (FreeGroup.mk w) = (w.map (letterVal φ)).prod := FreeGroup.lift_mk

theorem lifts_wordPath_one (w : List (S × Bool)) :
    Lifts 1 (FreeGroup.lift φ (FreeGroup.mk w)) (wordPath (gens φ) w) := by
  have h := lifts_wordPath φ w 1
  rw [← lift_mk_eq φ w, one_mul] at h
  exact h

end Words

end Detect

/-! ## The theorem -/

namespace PC

open Detect

variable {S R Q : Type*} [Group Q] {rel : R → List (S × Bool)}

/-- **Detection.**  If `φ` takes every relator to `1` and the word `w` not to `1`, then the loop of
`w` in the complex of the presentation is not contractible. -/
theorem wordPath_not_homotopic_refl (φ : S → Q)
    (hrel : ∀ r, FreeGroup.lift φ (FreeGroup.mk (rel r)) = 1) {w : List (S × Bool)}
    (hw : FreeGroup.lift φ (FreeGroup.mk w) ≠ 1) :
    ¬ (wordPath (loop rel) w).Homotopic (Path.refl (pt rel)) := by
  intro h
  have hd : ∀ r, (wordPath (gens φ) (rel r)).Homotopic (Path.refl (base Q)) := fun r ↦ by
    have h1 := lifts_wordPath_one φ (rel r)
    rw [hrel] at h1
    exact h1.homotopic_refl
  let F : C(PC rel, Cls Q) := out (gens φ) fun r ↦ pathOfHomotopy (hd r).some
  have e : ((wordPath (loop rel) w).map F.continuous : Path (base Q) (base Q)) =
      wordPath (gens φ) w :=
    Path.ext (funext fun t ↦ out_wordPath (gens φ) (fun r ↦ pathOfHomotopy (hd r).some) w t)
  have h2 : (wordPath (gens φ) w).Homotopic (Path.refl (base Q)) :=
    (congrArg (fun p : Path (base Q) (base Q) ↦ p.Homotopic (Path.refl (base Q))) e).mp (h.map F)
  exact hw ((lifts_wordPath_one φ w).eq_of_homotopic h2).symm

/-- The case of one letter. -/
theorem loop_not_homotopic_refl (φ : S → Q)
    (hrel : ∀ r, FreeGroup.lift φ (FreeGroup.mk (rel r)) = 1) {s : S} (hs : φ s ≠ 1) :
    ¬ (loop rel s).Homotopic (Path.refl (pt rel)) := by
  intro h
  have hw : FreeGroup.lift φ (FreeGroup.mk [(s, true)]) ≠ 1 := by
    rw [lift_mk_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact hs
  have h1 : (wordPath (loop rel) [(s, true)]).Homotopic (loop rel s) :=
    ⟨Path.Homotopy.transRefl (loop rel s)⟩
  exact wordPath_not_homotopic_refl φ hrel hw (h1.trans h)

end PC

end

end BorsukMutualDomination.Construction
