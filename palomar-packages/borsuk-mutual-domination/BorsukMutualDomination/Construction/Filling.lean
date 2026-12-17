/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.CommutingSphere

/-!
# Fillings that a map forgets

* `IsTriv P`: the path `P` is homotopic to a constant path, with fixed ends.  In particular its two
  ends are equal.
* `loopMap G y`: what a map `G` does to the loops at the point `y`.
* `Fills G h w`: the loop of the word `w` in the loops `h` has a filling that becomes trivial under
  `G`.
* `fills_commWord`: if `G` sends the loops `h` to the base point, then every product of commutators
  `f n f⁻¹ n⁻¹` for which the loop of `n` is contractible has such a filling.

For one commutator let `D` be a contraction of the loop of `n`.  Then `f (D u) f⁻¹ (D u)⁻¹` leads
from the commutator to `f f⁻¹`.  Under `G` the loops of `f` disappear, and what remains is the image
of `D u` followed by its own reverse, which is contracted by going less and less far.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open Topology CommSphere
open scoped unitInterval

noncomputable section

/-! ## Trivial paths -/

section IsTriv

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

/-- Homotopic paths stay homotopic if their ends get other names. -/
theorem homotopic_congr {p q p' q' : Z} {P Q : Path p q} {P' Q' : Path p' q'} (h : P.Homotopic Q)
    (hP : ∀ u, P' u = P u) (hQ : ∀ u, Q' u = Q u) : P'.Homotopic Q' := by
  have hp : p' = p := P'.source.symm.trans ((hP 0).trans P.source)
  have hq : q' = q := P'.target.symm.trans ((hP 1).trans P.target)
  subst hp
  subst hq
  have h1 : P' = P := Path.ext (funext hP)
  have h2 : Q' = Q := Path.ext (funext hQ)
  rw [h1, h2]
  exact h

/-- Paths with the same values are homotopic. -/
theorem homotopic_of_apply_eq {p q : Z} {P Q : Path p q} (h : ∀ u, P u = Q u) : P.Homotopic Q :=
  homotopic_congr (Path.Homotopic.refl Q) h fun _ ↦ rfl

/-- The path is homotopic to a constant path, with fixed ends. -/
def IsTriv {p q : Z} (P : Path p q) : Prop :=
  ∃ h : p = q, P.Homotopic ((Path.refl p).cast rfl h.symm)

theorem isTriv_of_homotopic_refl {p : Z} {P : Path p p} (h : P.Homotopic (Path.refl p)) :
    IsTriv P :=
  ⟨rfl, h⟩

/-- Only the values count, not the names of the ends. -/
theorem IsTriv.congr {p q p' q' : Z} {P : Path p q} {P' : Path p' q'} (hP : IsTriv P)
    (h : ∀ u, P' u = P u) : IsTriv P' := by
  have hp : p' = p := P'.source.symm.trans ((h 0).trans P.source)
  have hq : q' = q := P'.target.symm.trans ((h 1).trans P.target)
  subst hp
  subst hq
  have h' : P' = P := Path.ext (funext h)
  rw [h']
  exact hP

theorem isTriv_of_const {p q c : Z} {P : Path p q} (h : ∀ u, P u = c) : IsTriv P :=
  (isTriv_of_homotopic_refl (Path.Homotopic.refl (Path.refl c))).congr h

theorem IsTriv.trans {p q r : Z} {P : Path p q} {P' : Path q r} (hP : IsTriv P)
    (hP' : IsTriv P') : IsTriv (P.trans P') := by
  obtain ⟨rfl, h⟩ := hP
  obtain ⟨rfl, h'⟩ := hP'
  have h1 : P.Homotopic (Path.refl p) := h
  have h2 : P'.Homotopic (Path.refl p) := h'
  exact isTriv_of_homotopic_refl
    ((h1.hcomp h2).trans ⟨Path.Homotopy.reflTrans (Path.refl p)⟩)

/-- A square with three constant sides shows that the fourth side is trivial. -/
theorem isTriv_of_square {p q c : Z} {P : Path p q} (K : C(I × I, Z)) (h1 : ∀ u, K (1, u) = P u)
    (h0 : ∀ u, K (0, u) = c) (hs : ∀ v, K (v, 0) = c) (ht : ∀ v, K (v, 1) = c) : IsTriv P := by
  let P' : Path c c :=
    { toFun := fun u ↦ K (1, u)
      continuous_toFun := K.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hs 1
      target' := ht 1 }
  have h : (Path.refl c).Homotopic P' :=
    ⟨{ toFun := K
       continuous_toFun := K.continuous
       map_zero_left := h0
       map_one_left := fun _ ↦ rfl
       prop' := by
        rintro v u (rfl | rfl)
        · exact hs v
        · exact ht v }⟩
  exact (isTriv_of_homotopic_refl h.symm).congr fun u ↦ (h1 u).symm

/-- Going back along a trivial path first changes nothing. -/
theorem IsTriv.symm_trans_homotopic {p q r : Z} {P : Path p q} (hP : IsTriv P) (E : Path q r)
    (E' : Path p r) (h : ∀ u, E' u = E u) : (P.symm.trans E').Homotopic E := by
  obtain ⟨rfl, h1⟩ := hP
  have h2 : P.Homotopic (Path.refl p) := h1
  have h3 : E' = E := Path.ext (funext h)
  rw [h3]
  have h4 := Path.Homotopic.Quotient.eq.mpr h2
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h4,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, Path.refl_symm]
  exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.reflTrans E⟩

end IsTriv

/-! ## Loops under maps -/

section LoopMap

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}

/-- What a map does to the loops at a point. -/
def loopMap (G : C(Y, Z)) (y : Y) : C(Path y y, Path (G y) (G y)) where
  toFun p := p.map G.continuous
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (G.continuous.comp (continuous_uncurry_path (g := fun p : Path y y ↦ p) continuous_id))

/-- The image of two trivial paths of loops side by side is trivial. -/
theorem isTriv_map_beside (G : C(Y, Z)) {p q p' q' : Path y y} {A : Path p q} {B : Path p' q'}
    (hA : IsTriv (A.map (loopMap G y).continuous)) (hB : IsTriv (B.map (loopMap G y).continuous)) :
    IsTriv ((beside A B).map (loopMap G y).continuous) := by
  have h : ∀ {a a' b b' : Path (G y) (G y)} {P : Path a a'} {Q : Path b b'}, IsTriv P →
      IsTriv Q → IsTriv (beside P Q) := by
    rintro a _ b _ P Q ⟨rfl, ⟨H⟩⟩ ⟨rfl, ⟨H'⟩⟩
    have h1 : (P.prod Q).Homotopic ((Path.refl a).prod (Path.refl b)) :=
      ⟨Path.Homotopic.prodHomotopy H H'⟩
    exact isTriv_of_homotopic_refl (h1.map
      ⟨fun c : Path (G y) (G y) × Path (G y) (G y) ↦ c.1.trans c.2, Path.continuous_trans⟩)
  exact (h hA hB).congr fun u ↦ Path.map_trans (A u) (B u) G.continuous

theorem isTriv_map_trans (G : C(Y, Z)) {p q r : Path y y} {A : Path p q} {B : Path q r}
    (hA : IsTriv (A.map (loopMap G y).continuous)) (hB : IsTriv (B.map (loopMap G y).continuous)) :
    IsTriv ((A.trans B).map (loopMap G y).continuous) := by
  rw [Path.map_trans]
  exact hA.trans hB

end LoopMap

/-! ## There and back -/

section ThereAndBack

/-- A map takes a composition of paths to the composition of the images. -/
theorem apply_trans {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {p q r : Y}
    {p' q' r' : Z} (Φ : Y → Z) {a : Path p q} {b : Path q r} {a' : Path p' q'} {b' : Path q' r'}
    (ha : ∀ t, Φ (a t) = a' t) (hb : ∀ t, Φ (b t) = b' t) (t : I) :
    Φ ((a.trans b) t) = (a'.trans b') t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

theorem continuous_between {A : Type*} [TopologicalSpace A] {a b s : A → I} (ha : Continuous a)
    (hb : Continuous b) (hs : Continuous s) : Continuous fun x ↦ between (a x) (b x) (s x) := by
  have h1 : Continuous fun x ↦ (a x : ℝ) := continuous_subtypeVal.comp ha
  have h2 : Continuous fun x ↦ (b x : ℝ) := continuous_subtypeVal.comp hb
  have h3 : Continuous fun x ↦ (s x : ℝ) := continuous_subtypeVal.comp hs
  exact clamp.continuous.comp (((continuous_const.sub h3).mul h1).add (h3.mul h2))

/-- The whole interval as a path. -/
def wholePath : Path (0 : I) 1 where
  toFun t := t
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

/-- Wait, go to the end, wait, go back. -/
def thereAndBack : Path (0 : I) 0 :=
  (Path.refl 0).trans (wholePath.trans ((Path.refl 1).trans wholePath.symm))

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

theorem apply_thereAndBack (q : Path y y) (t : I) :
    q (thereAndBack t) = ((Path.refl y).trans (q.trans ((Path.refl y).trans q.symm))) t := by
  unfold thereAndBack
  exact apply_trans q (fun _ ↦ q.source) (apply_trans q (fun _ ↦ rfl)
    (apply_trans q (fun _ ↦ q.target) fun _ ↦ rfl)) t

/-- Let `d` be a path of loops from the constant loop to itself.  Every loop `d u`, followed by its
own reverse, is contracted by going less and less far. -/
theorem isTriv_there_and_back {p q r r' : Path y y} (d : Path p q) (hp : p = Path.refl y)
    (hq : q = Path.refl y) {P : Path r r'}
    (hP : ∀ u, P u = (Path.refl y).trans ((d u).trans ((Path.refl y).trans (d u).symm))) :
    IsTriv P := by
  subst hp
  subst hq
  let K : C(I × I, Path y y) :=
    { toFun := fun a ↦
        { toFun := fun t ↦ d a.2 (between 0 (thereAndBack t) a.1)
          continuous_toFun := (d a.2).continuous.comp
            (continuous_between continuous_const thereAndBack.continuous continuous_const)
          source' := by
            rw [thereAndBack.source, between_self, (d a.2).source]
          target' := by
            rw [thereAndBack.target, between_self, (d a.2).source] }
      continuous_toFun := Path.continuous_uncurry_iff.mp
        ((continuous_uncurry_path d.continuous).comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_between continuous_const
            (thereAndBack.continuous.comp continuous_snd)
            (continuous_fst.comp continuous_fst)))) }
  refine isTriv_of_square (c := Path.refl y) K (fun u ↦ ?_) (fun u ↦ ?_) (fun v ↦ ?_) fun v ↦ ?_
  · refine (Path.ext (funext fun t ↦ ?_)).trans (hP u).symm
    change d u (between 0 (thereAndBack t) 1) = _
    rw [between_right]
    exact apply_thereAndBack (d u) t
  · refine Path.ext (funext fun t ↦ ?_)
    change d u (between 0 (thereAndBack t) 0) = y
    rw [between_left, (d u).source]
  · exact Path.ext (funext fun t ↦
      congrArg (fun p : Path y y ↦ p (between 0 (thereAndBack t) v)) d.source)
  · exact Path.ext (funext fun t ↦
      congrArg (fun p : Path y y ↦ p (between 0 (thereAndBack t) v)) d.target)

end ThereAndBack

/-! ## Fillings that a map forgets -/

section Fills

variable {Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} (G : C(Y, Z))
  (h : T → Path y y)

/-- The loop of the word has a filling that becomes trivial under `G`. -/
def Fills (w : List (T × Bool)) : Prop :=
  ∃ F : Path (wordPath h w) (Path.refl y), IsTriv (F.map (loopMap G y).continuous)

variable {G h}

/-- If `G` sends the loops `h` to the base point, it sends all words in them to the base point. -/
theorem map_wordPath_apply (hh : ∀ k t, G (h k t) = G y) (w : List (T × Bool)) (t : I) :
    G (wordPath h w t) = G y :=
  (wordPath_map (f := G) (g := h) (g' := fun _ : T ↦ Path.refl (G y)) rfl hh w t).trans
    (wordPath_apply_const (fun _ _ ↦ rfl) w t)

theorem wedgeOut_const (z : Z) (x : Wedge T) : Wedge.out (fun _ ↦ Path.refl z) x = z := by
  obtain ⟨⟨⟩ | ⟨_, _⟩⟩ := x
  · rfl
  · rfl

/-- Two loops that are given by formulas in the loops `h`, with the same value in the group, are
joined by a path of loops that `G` sends to the constant loop. -/
theorem exists_flat_path (hh : ∀ k t, G (h k t) = G y) {P P' : Path (Wedge.pt T) (Wedge.pt T)}
    (hP : loopClass P = loopClass P') {p p' : Path y y} (hp : ∀ t, Wedge.out h (P t) = p t)
    (hp' : ∀ t, Wedge.out h (P' t) = p' t) :
    ∃ β : Path p p', IsTriv (β.map (loopMap G y).continuous) :=
  ⟨imagePath (Wedge.out h) (pathOfClass hP) hp hp',
    isTriv_of_const (c := Path.refl (G y)) fun u ↦ Path.ext (funext fun t ↦
      (map_wedgeOut G rfl (f' := fun _ : T ↦ Path.refl (G y)) hh (pathOfClass hP u t)).trans
        (wedgeOut_const (G y) _))⟩

/-- If the loop of `n` is contractible and `G` forgets a filling of `v`, then `G` forgets a filling
of `f n f⁻¹ n⁻¹ v`. -/
theorem Fills.comm_append (hh : ∀ k t, G (h k t) = G y) (f n : List (T × Bool))
    {v : List (T × Bool)} (hn : (wordPath h n).Homotopic (Path.refl y)) (hv : Fills G h v) :
    Fills G h (f ++ (n ++ (FreeGroup.invRev f ++ (FreeGroup.invRev n ++ v)))) := by
  obtain ⟨H⟩ := hn
  obtain ⟨V, hV⟩ := hv
  let D : Path (wordPath h n) (Path.refl y) := pathOfHomotopy H
  let a : Path y y := wordPath h f
  let b : Path y y := wordPath h n
  let a₀ : Path (Wedge.pt T) (Wedge.pt T) := wordPath Wedge.loop f
  let b₀ : Path (Wedge.pt T) (Wedge.pt T) := wordPath Wedge.loop n
  let v₀ : Path (Wedge.pt T) (Wedge.pt T) := wordPath Wedge.loop v
  have hword : ∀ (w : List (T × Bool)) (t : I),
      Wedge.out h (wordPath Wedge.loop w t) = wordPath h w t :=
    wordPath_map (f := Wedge.out h) rfl fun _ _ ↦ rfl
  -- other brackets
  obtain ⟨β₁, hβ₁⟩ := exists_flat_path hh
    (P := wordPath Wedge.loop (f ++ (n ++ (FreeGroup.invRev f ++ (FreeGroup.invRev n ++ v)))))
    (P' := (a₀.trans (b₀.trans (a₀.symm.trans b₀.symm))).trans v₀)
    (by
      have e : FreeGroup.mk (f ++ (n ++ (FreeGroup.invRev f ++ (FreeGroup.invRev n ++ v)))) =
          FreeGroup.mk f * (FreeGroup.mk n * ((FreeGroup.mk f)⁻¹ *
            ((FreeGroup.mk n)⁻¹ * FreeGroup.mk v))) := by
        simp only [FreeGroup.inv_mk, FreeGroup.mul_mk]
      rw [← lift_loopClass, e]
      simp only [a₀, b₀, v₀, map_mul, map_inv, lift_loopClass, loopClass_trans, loopClass_symm,
        mul_assoc])
    (hword _)
    (p' := (a.trans (b.trans (a.symm.trans b.symm))).trans (wordPath h v))
    (map_trans_apply (map_trans_apply (hword f) (map_trans_apply (hword n)
      (map_trans_apply (fun t ↦ hword f (σ t)) fun t ↦ hword n (σ t)))) (hword v))
  obtain ⟨β₂, hβ₂⟩ := exists_flat_path hh
    (P := a₀.trans ((Path.refl _).trans (a₀.symm.trans (Path.refl _).symm)))
    (P' := Path.refl _)
    (by
      simp only [loopClass_trans, loopClass_symm, loopClass_refl, inv_one, mul_one, one_mul,
        mul_inv_cancel])
    (p := a.trans ((Path.refl y).trans (a.symm.trans (Path.refl y).symm)))
    (p' := Path.refl y)
    (map_trans_apply (hword f) (map_trans_apply (fun _ ↦ rfl)
      (map_trans_apply (fun t ↦ hword f (σ t)) fun _ ↦ rfl)))
    fun _ ↦ rfl
  -- the contraction of `n` and its reverse at the same time
  let E : Path (a.trans (b.trans (a.symm.trans b.symm)))
      (a.trans ((Path.refl y).trans (a.symm.trans (Path.refl y).symm))) :=
    beside (Path.refl a) (beside D (beside (Path.refl a.symm) (D.map Path.continuous_symm)))
  have hE : IsTriv (E.map (loopMap G y).continuous) := by
    refine isTriv_there_and_back (D.map (loopMap G y).continuous)
      (Path.ext (funext (map_wordPath_apply hh n))) (Path.ext (funext fun _ ↦ rfl))
      fun u ↦ Path.ext (funext fun t ↦ ?_)
    change G ((a.trans ((D u).trans (a.symm.trans (D u).symm))) t) = _
    exact map_trans_apply (G := G) (map_wordPath_apply hh f) (map_trans_apply (fun _ ↦ rfl)
      (map_trans_apply (fun t ↦ map_wordPath_apply hh f (σ t)) fun _ ↦ rfl)) t
  have hF := isTriv_map_trans G hβ₁
    (isTriv_map_beside G (isTriv_map_trans G hE hβ₂) hV)
  exact ⟨(β₁.trans (beside (E.trans β₂) V)).cast rfl Path.refl_trans_refl.symm,
    hF.congr fun _ ↦ rfl⟩

/-- Every product of commutators `f n f⁻¹ n⁻¹` for which the loop of `n` is contractible has a
filling that `G` forgets. -/
theorem fills_commWord (hh : ∀ k t, G (h k t) = G y) :
    ∀ l : List (List (T × Bool) × List (T × Bool)),
      (∀ p ∈ l, (wordPath h p.2).Homotopic (Path.refl y)) → Fills G h (commWord l)
  | [], _ => ⟨Path.refl _, isTriv_of_const (c := Path.refl (G y)) fun _ ↦ rfl⟩
  | p :: l, hl => Fills.comm_append hh p.1 p.2 (hl p List.mem_cons_self)
      (fills_commWord hh l fun p' hp' ↦ hl p' (List.mem_cons_of_mem _ hp'))

end Fills

end

end BorsukMutualDomination.Construction
