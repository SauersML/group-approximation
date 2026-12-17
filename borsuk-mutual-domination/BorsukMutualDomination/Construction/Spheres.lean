/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Filling
public import BorsukMutualDomination.Construction.Group
public import BorsukMutualDomination.Construction.LoopSpace
public import BorsukMutualDomination.Construction.Relabel

/-!
# The complex of a product maps onto the complex of a factor with more spheres

Let `L` be the presentation of a product from `ProductData`: the letters and relators of `A`, the
letters `h_i` with relators `Q_i` and `R_k`, and the commutators of the letters of `A` with the
`h_i`.  The complex of `L`, with some more spheres, is mapped to the complex of `A` with a sphere
for every `R_k`, a sphere for every commutator, and the same additional spheres.

* `proj D κ` is this map.  It sends the loops `h_i` and the discs of the `Q_i` to the base point,
  the disc of `R_k` to a sphere, and the disc of a commutator to the filling `commNull` of
  `g 1 g⁻¹ 1⁻¹` followed by a sphere.
* `productSplits`: the map has a right inverse up to homotopy.  So the first complex dominates the
  second one.

For the right inverse every sphere must be the image of a sphere of the first complex.  For the
sphere of `R_k` one takes the disc of `R_k` and a second filling of the same loop that `proj`
forgets.  It exists because `R_k` is a product of commutators `f n f⁻¹ n⁻¹` with `n` trivial in the
group (`fills_commWord`).  For the sphere of a letter `g` of `A` and `h_i` one uses that `Q_i` has
exponent sum `1` in `h_i` and `0` in the other letters (`exists_commuting_sphere`).
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open Topology CommSphere
open scoped unitInterval

noncomputable section

/-- The sphere of an additional empty relator. -/
def PC.sphere {S R : Type} (rel : R → List (S × Bool)) {κ : Type} (j : κ) :
    Path (Path.refl (PC.pt (PC.sph rel κ))) (Path.refl (PC.pt (PC.sph rel κ))) :=
  PC.disc (PC.sph rel κ) (Sum.inr j)

namespace ProductData

variable (D : ProductData) (κ : Type)

/-- The relators of the product and the additional spheres. -/
abbrev relL : D.L.R ⊕ κ → List (D.L.S × Bool) := PC.sph D.L.rel κ

/-- The spheres of the target. -/
abbrev Sph : Type := (D.K ⊕ (D.A.S × D.T)) ⊕ κ

/-- The relators of `A` and the spheres of the target. -/
abbrev relA : D.A.R ⊕ D.Sph κ → List (D.A.S × Bool) := PC.sph D.A.rel (D.Sph κ)

/-- The loop of a letter of `A` in the complex of the product. -/
def loopG (s : D.A.S) : Path (PC.pt (D.relL κ)) (PC.pt (D.relL κ)) :=
  PC.loop (D.relL κ) (Sum.inl s : D.A.S ⊕ D.T)

/-- The loop of the letter `h_i` in the complex of the product. -/
def loopH (i : D.T) : Path (PC.pt (D.relL κ)) (PC.pt (D.relL κ)) :=
  PC.loop (D.relL κ) (Sum.inr i : D.A.S ⊕ D.T)

/-! ## The map -/

/-- The letters of `A` keep their loops, and the letters `h_i` go to the constant loop. -/
def projLoop : D.A.S ⊕ D.T → Path (PC.pt (D.relA κ)) (PC.pt (D.relA κ)) :=
  Sum.elim (PC.loop (D.relA κ)) fun _ ↦ Path.refl _

theorem wordPath_projLoop_inr (w : List (D.T × Bool)) :
    wordPath (D.projLoop κ) (mapWord Sum.inr w) = Path.refl (PC.pt (D.relA κ)) :=
  (wordPath_mapWord Sum.inr (D.projLoop κ) w).trans (wordPath_const w)

/-- The images of the discs. -/
def projDisc : ∀ r : ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ κ,
    Path (wordPath (D.projLoop κ) (D.relL κ r)) (Path.refl (PC.pt (D.relA κ)))
  | Sum.inl (Sum.inl (Sum.inl r)) => (PC.disc (D.relA κ) (Sum.inl r)).cast
      (wordPath_mapWord Sum.inl (D.projLoop κ) (D.A.rel r)) rfl
  | Sum.inl (Sum.inl (Sum.inr (Sum.inl i))) =>
      (Path.refl (Path.refl _)).cast (D.wordPath_projLoop_inr κ (D.Q i)) rfl
  | Sum.inl (Sum.inl (Sum.inr (Sum.inr k))) =>
      (PC.sphere D.A.rel (Sum.inl (Sum.inl k) : D.Sph κ)).cast
        (D.wordPath_projLoop_inr κ (D.R k)) rfl
  | Sum.inl (Sum.inr x) => (commNull (PC.loop (D.relA κ) x.1)).trans
      (PC.sphere D.A.rel (Sum.inl (Sum.inr x) : D.Sph κ))
  | Sum.inr j => PC.sphere D.A.rel (Sum.inr j : D.Sph κ)

/-- The map from the complex of the product to the complex of `A` with more spheres. -/
def proj : C(PC (D.relL κ), PC (D.relA κ)) :=
  PC.out (rel := D.relL κ) (D.projLoop κ) (D.projDisc κ)

/-- The map on the spaces of loops at the base points. -/
abbrev projMap : C(Path (PC.pt (D.relL κ)) (PC.pt (D.relL κ)),
    Path (D.proj κ (PC.pt (D.relL κ))) (D.proj κ (PC.pt (D.relL κ)))) :=
  loopMap (D.proj κ) (PC.pt (D.relL κ))

/-! ## The first complex -/

/-- The disc of `Q_i` or `R_k`, with boundary written in the letters `h_i`. -/
def discH (r : D.T ⊕ D.K) :
    Path (wordPath (D.loopH κ) (Sum.elim D.Q D.R r)) (Path.refl (PC.pt (D.relL κ))) :=
  (PC.disc (D.relL κ) (Sum.inl (Sum.inl (Sum.inr r)) :
    ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ κ)).cast
      (wordPath_mapWord Sum.inr (PC.loop (D.relL κ)) (Sum.elim D.Q D.R r)).symm rfl

/-- A word in the letters `h_i` that is trivial in the group gives a contractible loop. -/
theorem wordPath_loopH_homotopic (w : List (D.T × Bool)) (hw : FreeGroup.mk w ∈
    Subgroup.normalClosure (Set.range fun r : D.T ⊕ D.K ↦ FreeGroup.mk (Sum.elim D.Q D.R r))) :
    (wordPath (D.loopH κ) w).Homotopic (Path.refl (PC.pt (D.relL κ))) := by
  let G : C(PC (Sum.elim D.Q D.R), PC (D.relL κ)) := PC.out (D.loopH κ) (D.discH κ)
  have h1 := (wordPath_homotopic_refl (Sum.elim D.Q D.R) w hw).map G
  exact homotopic_congr h1
    (fun t ↦ (PC.out_wordPath (D.loopH κ) (D.discH κ) w t).symm) fun _ ↦ rfl

/-- The loop of `R_k` has a filling that the map forgets. -/
theorem fills_R (k : D.K) : Fills (D.proj κ) (D.loopH κ) (D.R k) :=
  fills_commWord (fun _ _ ↦ rfl) (D.pairs k) fun p hp ↦
    D.wordPath_loopH_homotopic κ p.2 (D.pairs_spec k p hp)

/-- The sphere of a letter of `A` and a letter `h_i` is the image of a sphere. -/
theorem exists_sphere (x : D.A.S × D.T) :
    ∃ s : Path (Path.refl (PC.pt (D.relL κ))) (Path.refl (PC.pt (D.relL κ))),
      (s.map (D.projMap κ).continuous).Homotopic
        (PC.sphere D.A.rel (Sum.inl (Sum.inr x) : D.Sph κ)) := by
  obtain ⟨s, s', h1, h2⟩ := exists_commuting_sphere (D.proj κ) (z := PC.pt (D.relA κ)) rfl
    (g := D.loopG κ x.1) (g' := PC.loop (D.relA κ) x.1) (fun _ ↦ rfl) (h := D.loopH κ)
    (fun _ _ ↦ rfl)
    (fun i ↦ PC.disc (D.relL κ) (Sum.inl (Sum.inr (x.1, i)) :
      ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ κ))
    (fun i ↦ PC.sphere D.A.rel (Sum.inl (Sum.inr (x.1, i)) : D.Sph κ)) (fun _ _ _ ↦ rfl)
    (D.Q x.2) (D.discH κ (Sum.inl x.2)) fun _ _ ↦ rfl
  have h3 := h2.trans (wordHomotopy_homotopic_letter
    (fun i ↦ PC.sphere D.A.rel (Sum.inl (Sum.inr (x.1, i)) : D.Sph κ)) (D.Q x.2) x.2
    fun _ _ c ↦ D.prod_letters_Q c x.2)
  exact ⟨s, homotopic_congr h3 (fun u ↦ Path.ext (funext fun t ↦ h1 u t)) fun _ ↦ rfl⟩

/-! ## The right inverse -/

theorem exists_section : ∃ τ : C(PC (D.relA κ), PC (D.relL κ)),
    ((D.proj κ).comp τ).Homotopic (.id _) := by
  have h0 : ∀ k, ∃ F : Path (wordPath (D.loopH κ) (D.R k)) (Path.refl (PC.pt (D.relL κ))),
      IsTriv (F.map (D.projMap κ).continuous) := D.fills_R κ
  choose F hF using h0
  choose s hs using D.exists_sphere κ
  let d : ∀ r : D.A.R ⊕ ((D.K ⊕ (D.A.S × D.T)) ⊕ κ),
      Path (wordPath (D.loopG κ) (D.relA κ r)) (Path.refl (PC.pt (D.relL κ))) := fun r ↦
    match r with
    | Sum.inl r => (PC.disc (D.relL κ) (Sum.inl (Sum.inl (Sum.inl r)) :
        ((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ κ)).cast
          (wordPath_mapWord Sum.inl (PC.loop (D.relL κ)) (D.A.rel r)).symm rfl
    | Sum.inr (Sum.inl (Sum.inl k)) => (F k).symm.trans (D.discH κ (Sum.inr k))
    | Sum.inr (Sum.inl (Sum.inr x)) => s x
    | Sum.inr (Sum.inr j) => PC.sphere D.L.rel j
  have hw : ∀ w : List (D.A.S × Bool), wordPath (PC.loop (D.relA κ)) w =
      D.projMap κ (wordPath (D.loopG κ) w) := fun w ↦ Path.ext (funext fun t ↦
    (wordPath_map (f := D.proj κ) (g := D.loopG κ) (g' := PC.loop (D.relA κ)) rfl
      (fun _ _ ↦ rfl) w t).symm)
  let d' : ∀ r : D.A.R ⊕ D.Sph κ,
      Path (wordPath (PC.loop (D.relA κ)) (D.relA κ r)) (Path.refl (PC.pt (D.relA κ))) := fun r ↦
    ((d r).map (D.projMap κ).continuous).cast (hw _) (Path.ext (funext fun _ ↦ rfl))
  refine ⟨PC.out (D.loopG κ) d, ?_⟩
  have h1 : (D.proj κ).comp (PC.out (D.loopG κ) d) = PC.out (PC.loop (D.relA κ)) d' :=
    PC.hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  rw [h1, ← PC.out_loop_disc]
  refine PC.homotopic_out_of_discs ?_
  rintro (r | (k | x) | j)
  · exact homotopic_of_apply_eq fun u ↦ Path.ext (funext fun t ↦ rfl)
  · -- the disc of `R_k` and the filling that is forgotten
    let E : Path (D.projMap κ (Path.refl _)) (D.projMap κ (Path.refl _)) :=
      PC.sphere D.A.rel (Sum.inl (Sum.inl k) : D.Sph κ)
    let E' : Path (D.projMap κ (wordPath (D.loopH κ) (D.R k))) (D.projMap κ (Path.refl _)) :=
      (D.discH κ (Sum.inr k)).map (D.projMap κ).continuous
    have h2 : (((F k).map (D.projMap κ).continuous).symm.trans E').Homotopic E :=
      (hF k).symm_trans_homotopic E E' fun u ↦ Path.ext (funext fun t ↦ rfl)
    exact homotopic_congr h2 (fun u ↦ DFunLike.congr_fun (Path.map_trans (F k).symm
      (D.discH κ (Sum.inr k)) (D.projMap κ).continuous) u) fun _ ↦ rfl
  · exact homotopic_congr (hs x) (fun _ ↦ rfl) fun _ ↦ rfl
  · exact homotopic_of_apply_eq fun u ↦ Path.ext (funext fun t ↦ rfl)

end ProductData

/-- **The complex of the product dominates the complex of `A` with more spheres.**  The map sends
the loops of the letters `h_i` to the constant loop. -/
theorem productSplits (D : ProductData) (κ : Type) :
    ∃ (ρ : C(PC (PC.sph D.L.rel κ), PC (PC.sph D.A.rel ((D.K ⊕ (D.A.S × D.T)) ⊕ κ))))
      (τ : C(PC (PC.sph D.A.rel ((D.K ⊕ (D.A.S × D.T)) ⊕ κ)), PC (PC.sph D.L.rel κ))),
      (ρ.comp τ).Homotopic (.id _) ∧ ∀ i : D.T,
        ((PC.loop (PC.sph D.L.rel κ) (Sum.inr i)).map ρ.continuous).Homotopic (Path.refl _) := by
  obtain ⟨τ, hτ⟩ := D.exists_section κ
  exact ⟨D.proj κ, τ, hτ, fun _ ↦ homotopic_of_apply_eq fun _ ↦ rfl⟩

end

end BorsukMutualDomination.Construction
