/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Filling

/-!
# Words in spheres

A sphere in `Z` is a loop, at the constant loop, in the space of loops at a point `z`.

* `side a b`: at every time the loop `a u` followed by the loop `b u`.  This is homotopic to `a`
  followed by `b`, and also to `b` followed by `a` (`class_side`, `class_side_comm`).
* `rev a`: at every time the reversed loop.  It is the inverse of `a` (`class_rev`).
* `wordHomotopy_homotopic_letter`: a word in spheres that has exponent sum `1` in the letter `i` and
  `0` in all other letters is homotopic to the sphere of `i`.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open Topology CommSphere
open scoped unitInterval

noncomputable section

namespace LoopSpace

variable {Z : Type*} [TopologicalSpace Z] {z : Z}

/-- Two spheres side by side. -/
def side (a b : Path (Path.refl z) (Path.refl z)) : Path (Path.refl z) (Path.refl z) :=
  (beside a b).cast Path.refl_trans_refl.symm Path.refl_trans_refl.symm

/-- At every time the reversed loop. -/
def rev (a : Path (Path.refl z) (Path.refl z)) : Path (Path.refl z) (Path.refl z) :=
  (a.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm

/-- A square with two constant sides is a homotopy between the other two. -/
theorem homotopic_of_square {W : Type*} [TopologicalSpace W] {c : W} {P P' : Path c c}
    (F : C(I × I, W)) (h0 : ∀ u, F (0, u) = P u) (h1 : ∀ u, F (1, u) = P' u)
    (h2 : ∀ s, F (s, 0) = c) (h3 : ∀ s, F (s, 1) = c) : P.Homotopic P' :=
  ⟨{ toFun := F
     continuous_toFun := F.continuous
     map_zero_left := h0
     map_one_left := h1
     prop' := by
      rintro s u (rfl | rfl)
      · exact (h2 s).trans P.source.symm
      · exact (h3 s).trans P.target.symm }⟩

theorem side_refl_right (a : Path (Path.refl z) (Path.refl z)) :
    (side a (Path.refl _)).Homotopic a := by
  have hc : Continuous fun x : I × I ↦ slide early early_zero early_one (a x.2) x.1 :=
    continuous_slide early early_zero early_one (a.continuous.comp continuous_snd) continuous_fst
  refine homotopic_of_square ⟨_, hc⟩ (fun u ↦ ?_) (fun u ↦ ?_) (fun s ↦ ?_) fun s ↦ ?_
  · refine Path.ext (funext fun t ↦ ?_)
    change a u (between (early t) t 0) = ((a u).trans (Path.refl z)) t
    rw [between_left, trans_refl_apply]
  · refine Path.ext (funext fun t ↦ ?_)
    change a u (between (early t) t 1) = a u t
    rw [between_right]
  · exact Path.ext (funext fun t ↦
      congrArg (fun p : Path z z ↦ p (between (early t) t s)) a.source)
  · exact Path.ext (funext fun t ↦
      congrArg (fun p : Path z z ↦ p (between (early t) t s)) a.target)

theorem side_refl_left (a : Path (Path.refl z) (Path.refl z)) :
    (side (Path.refl _) a).Homotopic a := by
  have hc : Continuous fun x : I × I ↦ slide late late_zero late_one (a x.2) x.1 :=
    continuous_slide late late_zero late_one (a.continuous.comp continuous_snd) continuous_fst
  refine homotopic_of_square ⟨_, hc⟩ (fun u ↦ ?_) (fun u ↦ ?_) (fun s ↦ ?_) fun s ↦ ?_
  · refine Path.ext (funext fun t ↦ ?_)
    change a u (between (late t) t 0) = ((Path.refl z).trans (a u)) t
    rw [between_left, refl_trans_apply]
  · refine Path.ext (funext fun t ↦ ?_)
    change a u (between (late t) t 1) = a u t
    rw [between_right]
  · exact Path.ext (funext fun t ↦
      congrArg (fun p : Path z z ↦ p (between (late t) t s)) a.source)
  · exact Path.ext (funext fun t ↦
      congrArg (fun p : Path z z ↦ p (between (late t) t s)) a.target)

theorem side_congr {a a' b b' : Path (Path.refl z) (Path.refl z)} (ha : a.Homotopic a')
    (hb : b.Homotopic b') : (side a b).Homotopic (side a' b') := by
  obtain ⟨H⟩ := ha
  obtain ⟨H'⟩ := hb
  have h : (a.prod b).Homotopic (a'.prod b') := ⟨Path.Homotopic.prodHomotopy H H'⟩
  exact homotopic_congr
    (h.map ⟨fun c : Path z z × Path z z ↦ c.1.trans c.2, Path.continuous_trans⟩)
    (fun _ ↦ rfl) fun _ ↦ rfl

theorem side_trans (a a' b b' : Path (Path.refl z) (Path.refl z)) :
    side (a.trans a') (b.trans b') = (side a b).trans (side a' b') := by
  refine Path.ext (funext fun u ↦ ?_)
  change ((a.trans a') u).trans ((b.trans b') u) = ((side a b).trans (side a' b')) u
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · rfl

/-- Side by side is the same as one after the other. -/
theorem class_side (a b : Path (Path.refl z) (Path.refl z)) :
    loopClass (side a b) = loopClass a * loopClass b := by
  have h1 : (side (a.trans (Path.refl _)) ((Path.refl _).trans b)).Homotopic (side a b) :=
    side_congr ⟨Path.Homotopy.transRefl a⟩ ⟨Path.Homotopy.reflTrans b⟩
  rw [side_trans] at h1
  have h2 := (side_refl_right a).hcomp (side_refl_left b)
  exact (loopClass_eq_of_homotopic (h1.symm.trans h2)).trans (loopClass_trans a b)

/-- The order does not matter. -/
theorem class_side_comm (a b : Path (Path.refl z) (Path.refl z)) :
    loopClass (side a b) = loopClass b * loopClass a := by
  have h1 : (side ((Path.refl _).trans a) (b.trans (Path.refl _))).Homotopic (side a b) :=
    side_congr ⟨Path.Homotopy.reflTrans a⟩ ⟨Path.Homotopy.transRefl b⟩
  rw [side_trans] at h1
  have h2 := (side_refl_left b).hcomp (side_refl_right a)
  exact (loopClass_eq_of_homotopic (h1.symm.trans h2)).trans (loopClass_trans b a)

/-- The reversed loops give the inverse. -/
theorem class_rev (a : Path (Path.refl z) (Path.refl z)) :
    loopClass (rev a) = (loopClass a)⁻¹ := by
  have h1 : IsTriv (side (Path.refl _) (side a (side (Path.refl _) (rev a)))) :=
    isTriv_there_and_back a rfl rfl fun _ ↦ rfl
  obtain ⟨_, h2⟩ := h1
  have h3 : (side (Path.refl _) (side a (side (Path.refl _) (rev a)))).Homotopic
      (Path.refl (Path.refl z)) := h2
  have h4 := loopClass_eq_of_homotopic h3
  rw [class_side, class_side, class_side, loopClass_refl, one_mul, one_mul] at h4
  exact eq_inv_of_mul_eq_one_right h4

theorem exists_loopClass {Y : Type*} [TopologicalSpace Y] {y : Y}
    (a : (FundamentalGroup Y y)ᵐᵒᵖ) : ∃ p : Path y y, loopClass p = a := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.unop)
  exact ⟨p, congrArg (fun q ↦ MulOpposite.op (FundamentalGroup.fromPath q)) hp⟩

theorem class_mul_comm (a b : (FundamentalGroup (Path z z) (Path.refl z))ᵐᵒᵖ) :
    a * b = b * a := by
  obtain ⟨p, rfl⟩ := exists_loopClass a
  obtain ⟨q, rfl⟩ := exists_loopClass b
  exact (class_side p q).symm.trans (class_side_comm p q)

/-- The word in the spheres `e k`. -/
def wordSphere {T : Type*} (e : T → Path (Path.refl z) (Path.refl z)) (w : List (T × Bool)) :
    Path (Path.refl z) (Path.refl z) :=
  (wordHomotopy e w).cast (wordPath_const w).symm (wordPath_const w).symm

theorem class_wordSphere {T : Type*} (e : T → Path (Path.refl z) (Path.refl z))
    (w : List (T × Bool)) : loopClass (wordSphere e w) =
      (w.map fun a ↦ cond a.2 (loopClass (e a.1)) (loopClass (e a.1))⁻¹).prod := by
  induction w with
  | nil =>
    have h : wordSphere e [] = Path.refl (Path.refl z) := Path.ext (funext fun _ ↦ rfl)
    exact (congrArg loopClass h).trans loopClass_refl
  | cons a w ih =>
    have h : wordSphere e (a :: w) =
        side (cond a.2 (e a.1) (rev (e a.1))) (wordSphere e w) := by
      obtain ⟨k, _ | _⟩ := a
      · exact Path.ext (funext fun _ ↦ rfl)
      · exact Path.ext (funext fun _ ↦ rfl)
    rw [h, class_side, ih, List.map_cons, List.prod_cons]
    obtain ⟨k, _ | _⟩ := a
    · exact congrArg (· * _) (class_rev (e k))
    · rfl

end LoopSpace

open BorsukMutualDomination.Construction.LoopSpace

/-- **A word in spheres.**  If the word `w` has exponent sum `1` in the letter `i` and `0` in all
other letters, then the word `w` in the spheres `e k` is homotopic to `e i`. -/
theorem wordHomotopy_homotopic_letter {Z T : Type} [TopologicalSpace Z] {z : Z}
    (e : T → Path (Path.refl z) (Path.refl z)) (w : List (T × Bool)) (i : T)
    (hw : ∀ (M : Type) [CommGroup M] (c : T → M),
      (w.map fun a ↦ cond a.2 (c a.1) (c a.1)⁻¹).prod = c i) :
    ((wordHomotopy e w).cast (wordPath_const w).symm (wordPath_const w).symm).Homotopic (e i) := by
  let G : CommGroup (FundamentalGroup (Path z z) (Path.refl z))ᵐᵒᵖ :=
    { (inferInstance : Group (FundamentalGroup (Path z z) (Path.refl z))ᵐᵒᵖ) with
      mul_comm := class_mul_comm }
  exact homotopic_of_loopClass_eq
    ((class_wordSphere e w).trans (@hw _ G fun k ↦ loopClass (e k)))

end

end BorsukMutualDomination.Construction
