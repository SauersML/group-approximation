/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Defs
public import BorsukMutualDomination.Construction.Spheres

/-!
# Letters that commute with some words can be killed

Start from a presentation `A` and the letters `h_i` with relators `Q_i` and `R_k` of a
`ProductData`.  Let `g j` be finitely many words in the letters of `A` and the letters `h_i`.  The
presentation `killPres D g` has the letters and relators of `A`, the letters `h_i`, the relators
`Q_i` and `R_k`, and a relator `g h_i g⁻¹ h_i⁻¹` for each `g = g j` and each `h_i`.

* `dominates_killPres`: the complex of `killPres D g`, with some more spheres, dominates the complex
  of `A` with a sphere for every `R_k`, a sphere for every pair `(j, i)`, and the same additional
  spheres.

If the words `g j` are the letters of `A`, this is `productSplits`, and `killPres D g` presents the
product of the two groups.  The proof is the same.  The map `proj` sends the letters `h_i` to the
base point.  Every sphere of the target is the image of a sphere, because `Q_i` has exponent sum `1`
in `h_i` and `0` in the other letters.  Two things are new.

* The relator of `(j, i)` is a longer word.  `bracketPath` leads from it to the loop `commLoop`.
* The image of its disc is only homotopic to the filling `commNull` followed by a sphere.  So
  `exists_commuting_sphere` is needed in the form `exists_commuting_sphere_of_homotopic`.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Topology Construction Construction.CommSphere
open scoped unitInterval

noncomputable section

/-! ## The sphere of a word, up to homotopy -/

section SphereCongr

variable {T Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

/-- Homotopic discs give homotopic spheres. -/
theorem sphere_congr (g : Path y y) (h : T → Path y y)
    {c c' : ∀ k, Path (commLoop g (h k)) (Path.refl y)} (hc : ∀ k, (c k).Homotopic (c' k))
    (w : List (T × Bool)) (q : Path (wordPath h w) (Path.refl y)) :
    (sphere g h c w q).Homotopic (sphere g h c' w q) := by
  have hL : ∀ k, (pathL g h c k).Homotopic (pathL g h c' k) := by
    intro k
    obtain ⟨H⟩ := hc k
    have h1 : ((c k).prod (Path.refl (h k))).Homotopic ((c' k).prod (Path.refl (h k))) :=
      ⟨Path.Homotopic.prodHomotopy H (Path.Homotopy.refl _)⟩
    have h2 : (beside (c k) (Path.refl (h k))).Homotopic (beside (c' k) (Path.refl (h k))) :=
      h1.map (⟨fun p ↦ p.1.trans p.2, Path.continuous_trans⟩ : C(Path y y × Path y y, Path y y))
    exact (Path.Homotopic.refl _).hcomp (h2.hcomp (Path.Homotopic.refl _))
  exact (Path.Homotopic.refl _).hcomp ((Path.Homotopic.refl _).hcomp
    ((Path.Homotopic.refl _).hcomp
      ((wordHomotopy_homotopic hL w).hcomp (Path.Homotopic.refl _))))

/-- **The sphere of a word whose letters commute with `g`.**  As `exists_commuting_sphere`, but the
image of the disc `c k` is only homotopic to the filling `commNull` followed by the sphere `e k`. -/
theorem exists_commuting_sphere_of_homotopic (G : C(Y, Z)) (hy : G y = z) {g : Path y y}
    {g' : Path z z} (hg : ∀ t, G (g t) = g' t) {h : T → Path y y} (hh : ∀ k t, G (h k t) = z)
    (c : ∀ k, Path (commLoop g (h k)) (Path.refl y)) (e : T → Path (Path.refl z) (Path.refl z))
    (c' : T → Path (commLoop g' (Path.refl z)) (Path.refl z))
    (hc : ∀ k u t, G (c k u t) = c' k u t)
    (hc' : ∀ k, (c' k).Homotopic ((commNull g').trans (e k)))
    (w : List (T × Bool)) (q : Path (wordPath h w) (Path.refl y)) (hq : ∀ u t, G (q u t) = z) :
    ∃ (s : Path (Path.refl y) (Path.refl y)) (s' : Path (Path.refl z) (Path.refl z)),
      (∀ u t, G (s u t) = s' u t) ∧
      s'.Homotopic ((wordHomotopy e w).cast (wordPath_const w).symm (wordPath_const w).symm) := by
  let S : Path (Path.refl y) (Path.refl y) :=
    sphere g (fun _ : T ↦ Path.refl y) (fun _ ↦ commNull g) w (constDisc y w)
  let S' : Path (Path.refl z) (Path.refl z) :=
    sphere g' (fun _ : T ↦ Path.refl z) (fun _ ↦ commNull g') w (constDisc z w)
  let R' : Path (Path.refl z) (Path.refl z) :=
    sphere g' (fun _ : T ↦ Path.refl z) c' w (constDisc z w)
  have h1 : ∀ u t, G (S u t) = S' u t :=
    map_sphere G hy hg (h := fun _ : T ↦ Path.refl y) (h' := fun _ : T ↦ Path.refl z)
      (fun _ _ ↦ hy) (c := fun _ ↦ commNull g) (c' := fun _ ↦ commNull g')
      (fun _ ↦ map_commNull G hy hg) w (q := constDisc y w) (q' := constDisc z w) fun _ _ ↦ hy
  have h2 : ∀ u t, G (sphere g h c w q u t) = R' u t :=
    map_sphere G hy hg (h' := fun _ : T ↦ Path.refl z) hh (c' := c') hc w
      (q' := constDisc z w) hq
  have h3 : (S'.symm.trans R').Homotopic (S'.symm.trans
      (sphere g' (fun _ : T ↦ Path.refl z) (fun k ↦ (commNull g').trans (e k)) w
        (constDisc z w))) :=
    (Path.Homotopic.refl _).hcomp (sphere_congr g' (fun _ : T ↦ Path.refl z) hc' w _)
  exact ⟨S.symm.trans (sphere g h c w q), S'.symm.trans R',
    apply_trans_apply G S.symm (sphere g h c w q) S'.symm R' (fun u t ↦ h1 (σ u) t) h2,
    h3.trans (sphere_homotopic g' e w)⟩

/-- Going back along `P` and forth again changes nothing. -/
theorem symm_trans_trans_homotopic {W : Type*} [TopologicalSpace W] {a b c : W} (P : Path a b)
    (Q : Path b c) : (P.symm.trans (P.trans Q)).Homotopic Q := by
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end SphereCongr

/-! ## The relator `g h g⁻¹ h⁻¹` for a word `g` -/

section CommRel

variable {S T : Type*}

/-- The word `g h_i g⁻¹ h_i⁻¹`, not reduced. -/
def commRel (g : List ((S ⊕ T) × Bool)) (i : T) : List ((S ⊕ T) × Bool) :=
  g ++ ([(Sum.inr i, true)] ++ (FreeGroup.invRev g ++ [(Sum.inr i, false)]))

theorem mk_commRel (g : List ((S ⊕ T) × Bool)) (i : T) :
    FreeGroup.mk (commRel g i) = FreeGroup.mk g * (FreeGroup.mk [(Sum.inr i, true)] *
      ((FreeGroup.mk g)⁻¹ * FreeGroup.mk [(Sum.inr i, false)])) := by
  simp only [commRel, FreeGroup.inv_mk, FreeGroup.mul_mk]

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

theorem class_commRel (f : S ⊕ T → Path y y) (g : List ((S ⊕ T) × Bool)) (i : T) :
    loopClass (wordPath f (commRel g i)) =
      loopClass (commLoop (wordPath f g) (f (Sum.inr i))) := by
  have h1 : loopClass (wordPath f [(Sum.inr i, true)]) = loopClass (f (Sum.inr i)) :=
    (loopClass_trans (f (Sum.inr i)) (Path.refl y)).trans (mul_one _)
  have h2 : loopClass (wordPath f [(Sum.inr i, false)]) = (loopClass (f (Sum.inr i)))⁻¹ :=
    ((loopClass_trans (f (Sum.inr i)).symm (Path.refl y)).trans (mul_one _)).trans
      (loopClass_symm _)
  rw [← lift_loopClass, mk_commRel, map_mul, map_mul, map_mul, map_inv, lift_loopClass,
    lift_loopClass, lift_loopClass, h1, h2]
  simp only [commLoop, loopClass_trans, loopClass_symm, loopClass_refl, mul_one]

/-- From the loop of the word `g h_i g⁻¹ h_i⁻¹` to the loop with the brackets of `commLoop`. -/
def bracketPath (f : S ⊕ T → Path y y) (g : List ((S ⊕ T) × Bool)) (i : T) :
    Path (wordPath f (commRel g i)) (commLoop (wordPath f g) (f (Sum.inr i))) :=
  imagePath (Wedge.out f) (pathOfClass (class_commRel Wedge.loop g i))
    (wordPath_map (f := Wedge.out f) rfl (fun _ _ ↦ rfl) (commRel g i))
    (map_commLoop_apply rfl (wordPath_map (f := Wedge.out f) rfl (fun _ _ ↦ rfl) g) fun _ ↦ rfl)

theorem map_bracketPath (G : C(Y, Z)) (hy : G y = z) {f : S ⊕ T → Path y y}
    {f' : S ⊕ T → Path z z} (hf : ∀ s t, G (f s t) = f' s t) (g : List ((S ⊕ T) × Bool)) (i : T)
    (u t : I) : G (bracketPath f g i u t) = bracketPath f' g i u t :=
  map_wedgeOut G hy hf (pathOfClass (class_commRel Wedge.loop g i) u t)

end CommRel

/-! ## The presentation -/

/-- The letters and relators of `A`, the letters `h_i` with the relators `Q_i` and `R_k`, and the
relators `g h_i g⁻¹ h_i⁻¹` for the words `g = g j`. -/
def killPres (D : ProductData) {J : Type} [Fintype J] (g : J → List ((D.A.S ⊕ D.T) × Bool)) :
    PresData where
  S := D.A.S ⊕ D.T
  R := (D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (J × D.T)
  rel := Sum.elim
    (Sum.elim (fun r ↦ (D.A.rel r).map fun x ↦ (Sum.inl x.1, x.2))
      fun r ↦ (Sum.elim D.Q D.R r).map fun x ↦ (Sum.inr x.1, x.2))
    fun x ↦ commRel (g x.1) x.2

namespace Kill

variable (D : ProductData) {J : Type} (g : J → List ((D.A.S ⊕ D.T) × Bool)) (κ : Type)

/-! ## The target -/

/-- The spheres of the target. -/
abbrev Sph (J : Type) : Type := (D.K ⊕ (J × D.T)) ⊕ κ

/-- The relators of `A` and the spheres of the target. -/
abbrev relA (J : Type) : D.A.R ⊕ Sph D κ J → List (D.A.S × Bool) := PC.sph D.A.rel (Sph D κ J)

/-- The letters of `A` keep their loops, and the letters `h_i` go to the constant loop. -/
def projLoop (J : Type) : D.A.S ⊕ D.T → Path (PC.pt (relA D κ J)) (PC.pt (relA D κ J)) :=
  Sum.elim (PC.loop (relA D κ J)) fun _ ↦ Path.refl _

theorem wordPath_projLoop_inr (J : Type) (w : List (D.T × Bool)) :
    wordPath (projLoop D κ J) (mapWord Sum.inr w) = Path.refl (PC.pt (relA D κ J)) :=
  (wordPath_mapWord Sum.inr (projLoop D κ J) w).trans (wordPath_const w)

/-- The image of the loop of the word `g j`. -/
def loopW (j : J) : Path (PC.pt (relA D κ J)) (PC.pt (relA D κ J)) :=
  wordPath (projLoop D κ J) (g j)

/-- The sphere of a pair `(j, i)` in the target. -/
def pairSphere (x : J × D.T) :
    Path (Path.refl (PC.pt (relA D κ J))) (Path.refl (PC.pt (relA D κ J))) :=
  PC.sphere D.A.rel (Sum.inl (Sum.inr x) : Sph D κ J)

/-- The image of the disc of a pair `(j, i)`. -/
def pairDisc (x : J × D.T) : Path (wordPath (projLoop D κ J) (commRel (g x.1) x.2))
    (Path.refl (PC.pt (relA D κ J))) :=
  (bracketPath (projLoop D κ J) (g x.1) x.2).trans
    ((commNull (loopW D g κ x.1)).trans (pairSphere D κ x))

/-! ## The map -/

variable [Fintype J]

/-- The relators of `killPres` and the additional spheres. -/
abbrev relL : (killPres D g).R ⊕ κ → List ((killPres D g).S × Bool) := PC.sph (killPres D g).rel κ

/-- The loops of all letters in the first complex. -/
def loops (s : D.A.S ⊕ D.T) : Path (PC.pt (relL D g κ)) (PC.pt (relL D g κ)) :=
  PC.loop (relL D g κ) s

/-- The loop of a letter of `A` in the first complex. -/
def loopG (s : D.A.S) : Path (PC.pt (relL D g κ)) (PC.pt (relL D g κ)) :=
  loops D g κ (Sum.inl s)

/-- The loop of the letter `h_i` in the first complex. -/
def loopH (i : D.T) : Path (PC.pt (relL D g κ)) (PC.pt (relL D g κ)) :=
  loops D g κ (Sum.inr i)

/-- The images of the discs. -/
def projDisc : ∀ r : ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (J × D.T)) ⊕ κ,
    Path (wordPath (projLoop D κ J) (relL D g κ r)) (Path.refl (PC.pt (relA D κ J)))
  | Sum.inl (Sum.inl (Sum.inl r)) => (PC.disc (relA D κ J) (Sum.inl r)).cast
      (wordPath_mapWord Sum.inl (projLoop D κ J) (D.A.rel r)) rfl
  | Sum.inl (Sum.inl (Sum.inr (Sum.inl i))) =>
      (Path.refl (Path.refl _)).cast (wordPath_projLoop_inr D κ J (D.Q i)) rfl
  | Sum.inl (Sum.inl (Sum.inr (Sum.inr k))) =>
      (PC.sphere D.A.rel (Sum.inl (Sum.inl k) : Sph D κ J)).cast
        (wordPath_projLoop_inr D κ J (D.R k)) rfl
  | Sum.inl (Sum.inr x) => pairDisc D g κ x
  | Sum.inr j => PC.sphere D.A.rel (Sum.inr j : Sph D κ J)

/-- The map from the first complex to the complex of `A` with more spheres. -/
def proj : C(PC (relL D g κ), PC (relA D κ J)) :=
  PC.out (rel := relL D g κ) (projLoop D κ J) (projDisc D g κ)

/-- The map on the spaces of loops at the base points. -/
abbrev projMap : C(Path (PC.pt (relL D g κ)) (PC.pt (relL D g κ)),
    Path (proj D g κ (PC.pt (relL D g κ))) (proj D g κ (PC.pt (relL D g κ)))) :=
  loopMap (proj D g κ) (PC.pt (relL D g κ))

/-! ## The first complex -/

/-- The disc of `Q_i` or `R_k`, with boundary written in the letters `h_i`. -/
def discH (r : D.T ⊕ D.K) :
    Path (wordPath (loopH D g κ) (Sum.elim D.Q D.R r)) (Path.refl (PC.pt (relL D g κ))) :=
  (PC.disc (relL D g κ) (Sum.inl (Sum.inl (Sum.inr r)) :
    ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (J × D.T)) ⊕ κ)).cast
      (wordPath_mapWord Sum.inr (loops D g κ) (Sum.elim D.Q D.R r)).symm rfl

/-- A word in the letters `h_i` that is trivial in the group gives a contractible loop. -/
theorem wordPath_loopH_homotopic (w : List (D.T × Bool)) (hw : FreeGroup.mk w ∈
    Subgroup.normalClosure (Set.range fun r : D.T ⊕ D.K ↦ FreeGroup.mk (Sum.elim D.Q D.R r))) :
    (wordPath (loopH D g κ) w).Homotopic (Path.refl (PC.pt (relL D g κ))) := by
  let G : C(PC (Sum.elim D.Q D.R), PC (relL D g κ)) := PC.out (loopH D g κ) (discH D g κ)
  have h1 := (wordPath_homotopic_refl (Sum.elim D.Q D.R) w hw).map G
  exact homotopic_congr h1
    (fun t ↦ (PC.out_wordPath (loopH D g κ) (discH D g κ) w t).symm) fun _ ↦ rfl

/-- The loop of `R_k` has a filling that the map forgets. -/
theorem fills_R (k : D.K) : Fills (proj D g κ) (loopH D g κ) (D.R k) :=
  fills_commWord (fun _ _ ↦ rfl) (D.pairs k) fun p hp ↦
    wordPath_loopH_homotopic D g κ p.2 (D.pairs_spec k p hp)

/-- The disc of a pair `(j, i)`, with the brackets of `commLoop`. -/
def pairDiscL (x : J × D.T) :
    Path (commLoop (wordPath (loops D g κ) (g x.1)) (loopH D g κ x.2))
      (Path.refl (PC.pt (relL D g κ))) :=
  (bracketPath (loops D g κ) (g x.1) x.2).symm.trans
    (PC.disc (relL D g κ) (Sum.inl (Sum.inr x) : ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (J × D.T)) ⊕ κ))

/-- The image of this disc. -/
def pairDiscA (x : J × D.T) :
    Path (commLoop (loopW D g κ x.1) (Path.refl (PC.pt (relA D κ J))))
      (Path.refl (PC.pt (relA D κ J))) :=
  (bracketPath (projLoop D κ J) (g x.1) x.2).symm.trans (pairDisc D g κ x)

theorem proj_pairDiscL (x : J × D.T) (u t : I) :
    proj D g κ (pairDiscL D g κ x u t) = pairDiscA D g κ x u t := by
  unfold pairDiscL pairDiscA
  exact apply_trans_apply (proj D g κ) (bracketPath (loops D g κ) (g x.1) x.2).symm
    (PC.disc (relL D g κ) (Sum.inl (Sum.inr x) : ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (J × D.T)) ⊕ κ))
    (bracketPath (projLoop D κ J) (g x.1) x.2).symm (pairDisc D g κ x)
    (fun u t ↦ map_bracketPath (proj D g κ) rfl (f := loops D g κ) (f' := projLoop D κ J)
      (fun _ _ ↦ rfl) (g x.1) x.2 (σ u) t)
    (fun _ _ ↦ rfl) u t

omit [Fintype J] in
theorem pairDiscA_homotopic (x : J × D.T) : (pairDiscA D g κ x).Homotopic
    ((commNull (loopW D g κ x.1)).trans (pairSphere D κ x)) :=
  symm_trans_trans_homotopic (bracketPath (projLoop D κ J) (g x.1) x.2) _

/-- The sphere of a pair `(j, i)` is the image of a sphere. -/
theorem exists_sphere (x : J × D.T) :
    ∃ s : Path (Path.refl (PC.pt (relL D g κ))) (Path.refl (PC.pt (relL D g κ))),
      (s.map (projMap D g κ).continuous).Homotopic (pairSphere D κ x) := by
  obtain ⟨s, s', h1, h2⟩ := exists_commuting_sphere_of_homotopic (proj D g κ)
    (z := PC.pt (relA D κ J)) rfl
    (g := wordPath (loops D g κ) (g x.1)) (g' := loopW D g κ x.1)
    (PC.out_wordPath (projLoop D κ J) (projDisc D g κ) (g x.1)) (h := loopH D g κ)
    (fun _ _ ↦ rfl) (fun i ↦ pairDiscL D g κ (x.1, i)) (fun i ↦ pairSphere D κ (x.1, i))
    (fun i ↦ pairDiscA D g κ (x.1, i)) (fun i ↦ proj_pairDiscL D g κ (x.1, i))
    (fun i ↦ pairDiscA_homotopic D g κ (x.1, i)) (D.Q x.2) (discH D g κ (Sum.inl x.2))
    fun _ _ ↦ rfl
  have h3 := h2.trans (wordHomotopy_homotopic_letter (fun i ↦ pairSphere D κ (x.1, i)) (D.Q x.2)
    x.2 fun _ _ c ↦ D.prod_letters_Q c x.2)
  exact ⟨s, homotopic_congr h3 (fun u ↦ Path.ext (funext fun t ↦ h1 u t)) fun _ ↦ rfl⟩

/-! ## The right inverse -/

theorem exists_section : ∃ τ : C(PC (relA D κ J), PC (relL D g κ)),
    ((proj D g κ).comp τ).Homotopic (.id _) := by
  have h0 : ∀ k, ∃ F : Path (wordPath (loopH D g κ) (D.R k)) (Path.refl (PC.pt (relL D g κ))),
      IsTriv (F.map (projMap D g κ).continuous) := fills_R D g κ
  choose F hF using h0
  choose s hs using exists_sphere D g κ
  let d : ∀ r : D.A.R ⊕ ((D.K ⊕ (J × D.T)) ⊕ κ),
      Path (wordPath (loopG D g κ) (relA D κ J r)) (Path.refl (PC.pt (relL D g κ))) := fun r ↦
    match r with
    | Sum.inl r => (PC.disc (relL D g κ) (Sum.inl (Sum.inl (Sum.inl r)) :
        ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (J × D.T)) ⊕ κ)).cast
          (wordPath_mapWord Sum.inl (loops D g κ) (D.A.rel r)).symm rfl
    | Sum.inr (Sum.inl (Sum.inl k)) => (F k).symm.trans (discH D g κ (Sum.inr k))
    | Sum.inr (Sum.inl (Sum.inr x)) => s x
    | Sum.inr (Sum.inr j) => PC.sphere (killPres D g).rel j
  have hw : ∀ w : List (D.A.S × Bool), wordPath (PC.loop (relA D κ J)) w =
      projMap D g κ (wordPath (loopG D g κ) w) := fun w ↦ Path.ext (funext fun t ↦
    (wordPath_map (f := proj D g κ) (g := loopG D g κ) (g' := PC.loop (relA D κ J)) rfl
      (fun _ _ ↦ rfl) w t).symm)
  let d' : ∀ r : D.A.R ⊕ Sph D κ J,
      Path (wordPath (PC.loop (relA D κ J)) (relA D κ J r)) (Path.refl (PC.pt (relA D κ J))) :=
    fun r ↦ ((d r).map (projMap D g κ).continuous).cast (hw _) (Path.ext (funext fun _ ↦ rfl))
  refine ⟨PC.out (loopG D g κ) d, ?_⟩
  have h1 : (proj D g κ).comp (PC.out (loopG D g κ) d) = PC.out (PC.loop (relA D κ J)) d' :=
    PC.hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  rw [h1, ← PC.out_loop_disc]
  refine PC.homotopic_out_of_discs ?_
  rintro (r | (k | x) | j)
  · exact homotopic_of_apply_eq fun u ↦ Path.ext (funext fun t ↦ rfl)
  · -- the disc of `R_k` and the filling that is forgotten
    let E : Path (projMap D g κ (Path.refl _)) (projMap D g κ (Path.refl _)) :=
      PC.sphere D.A.rel (Sum.inl (Sum.inl k) : Sph D κ J)
    let E' : Path (projMap D g κ (wordPath (loopH D g κ) (D.R k)))
        (projMap D g κ (Path.refl _)) := (discH D g κ (Sum.inr k)).map (projMap D g κ).continuous
    have h2 : (((F k).map (projMap D g κ).continuous).symm.trans E').Homotopic E :=
      (hF k).symm_trans_homotopic E E' fun u ↦ Path.ext (funext fun t ↦ rfl)
    exact homotopic_congr h2 (fun u ↦ DFunLike.congr_fun (Path.map_trans (F k).symm
      (discH D g κ (Sum.inr k)) (projMap D g κ).continuous) u) fun _ ↦ rfl
  · exact homotopic_congr (hs x) (fun _ ↦ rfl) fun _ ↦ rfl
  · exact homotopic_of_apply_eq fun u ↦ Path.ext (funext fun t ↦ rfl)

end Kill

/-- **Killing the letters `h_i`.**  The complex of `killPres D g`, with some more spheres, dominates
the complex of `A` with a sphere for each `R_k`, for each pair `(j, i)`, and the same additional
spheres. -/
theorem dominates_killPres (D : ProductData) {J : Type} [Fintype J]
    (g : J → List ((D.A.S ⊕ D.T) × Bool)) (κ : Type) :
    Dominates (PC (PC.sph (killPres D g).rel κ))
      (PC (PC.sph D.A.rel ((D.K ⊕ (J × D.T)) ⊕ κ))) := by
  obtain ⟨τ, hτ⟩ := Kill.exists_section D g κ
  exact ⟨Kill.proj D g κ, τ, hτ⟩

end

end BorsukMutualDomination
