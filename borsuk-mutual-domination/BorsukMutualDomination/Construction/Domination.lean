/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Transport
public import BorsukMutualDomination.Construction.Group
public import BorsukMutualDomination.Construction.Loops
public import BorsukMutualDomination.Construction.Relabel

/-!
# A finite complex that dominates itself by a map that kills a loop

`SelfDominationExists` follows from four statements on complexes of presentations, each proved in a
file of its own, and from the groups of `exists_productData`.  They are propositions here, so that
one sees how the parts fit together.  The file `DominationParts` puts the proofs in.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap

/-! ## The four statements -/

/-- The complex of the product presentation, with spheres, maps onto the complex of `A` with more
spheres.  The map has a right inverse up to homotopy and kills the loops of the letters `h_i`. -/
def ProductSplits : Prop :=
  ∀ (D : ProductData) (κ : Type) [Fintype κ],
    ∃ (ρ : C(PC (PC.sph D.L.rel κ), PC (PC.sph D.A.rel ((D.K ⊕ (D.A.S × D.T)) ⊕ κ))))
      (σ : C(PC (PC.sph D.A.rel ((D.K ⊕ (D.A.S × D.T)) ⊕ κ)), PC (PC.sph D.L.rel κ))),
      (ρ.comp σ).Homotopic (.id _) ∧ ∀ i : D.T,
        ((PC.loop (PC.sph D.L.rel κ) (Sum.inr i)).map ρ.continuous).Homotopic (Path.refl _)

/-- Two finite presentations of the same group have homotopy equivalent complexes after adding
spheres. -/
def TietzeEquivalence : Prop :=
  ∀ P P' : PresData, Nonempty (P.group ≃* P'.group) →
    Nonempty (PC (PC.sph P.rel (P'.R ⊕ P.S)) ≃ₕ PC (PC.sph P'.rel (P.R ⊕ P'.S)))

/-- The complex of a finite presentation is homotopy equivalent to a finite simplicial complex. -/
def Triangulable : Prop :=
  ∀ P : PresData, ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), Nonempty (PC P.rel ≃ₕ L.space)

/-- A letter that is not trivial in some group in which the relators hold gives a loop that is not
homotopic to the constant one. -/
def LetterDetected : Prop :=
  ∀ (S R Q : Type) [Group Q] (rel : R → List (S × Bool)) (φ : S → Q),
    (∀ r, FreeGroup.lift φ (FreeGroup.mk (rel r)) = 1) → ∀ s, φ s ≠ 1 →
      ¬ (PC.loop rel s).Homotopic (Path.refl _)

/-! ## The complex from the four statements -/

/-- The complex of some finite presentation dominates itself by a map that kills a loop. -/
theorem exists_presData_selfDomination (h1 : ProductSplits) (h2 : TietzeEquivalence)
    (h4 : LetterDetected) : ∃ (P : PresData) (r s : C(PC P.rel, PC P.rel)),
      (r.comp s).Homotopic (.id (PC P.rel)) ∧ KillsLoop r := by
  obtain ⟨D, hD, i, hi⟩ := exists_productData
  obtain ⟨ρ, σ, hρσ, hρ⟩ := h1 D (D.A.R ⊕ D.L.S)
  obtain ⟨E⟩ := h2 D.L D.A hD
  have hcard : Fintype.card ((D.K ⊕ (D.A.S × D.T)) ⊕ (D.A.R ⊕ D.L.S)) =
      Fintype.card (D.L.R ⊕ D.A.S) := by
    change Fintype.card ((D.K ⊕ (D.A.S × D.T)) ⊕ (D.A.R ⊕ (D.A.S ⊕ D.T))) =
      Fintype.card (((D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)) ⊕ D.A.S)
    simp only [Fintype.card_sum, Fintype.card_prod]
    ring
  let G := E.trans (PC.relabelEquiv D.A.rel (Fintype.equivOfCardEq hcard)).symm
  -- the letter `h_i` is a loop that is not trivial, and `ρ` kills it
  have hloop : ¬ (PC.loop (PC.sph D.L.rel (D.A.R ⊕ D.L.S)) (Sum.inr i)).Homotopic
      (Path.refl _) := by
    refine h4 _ _ D.L.group _ D.L.letter ?_ _ hi
    have hlift : FreeGroup.lift D.L.letter = D.L.proj :=
      FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
    rintro (r | _)
    · rw [hlift]
      exact D.L.proj_rel r
    · change FreeGroup.lift D.L.letter 1 = 1
      exact map_one _
  have hkill : KillsLoop ρ := killsLoop_of_path _ hloop (hρ i)
  have hrs : ((G.invFun.comp ρ).comp (σ.comp G.toFun)).Homotopic (.id _) := by
    have h5 : (G.invFun.comp ((ρ.comp σ).comp G.toFun)).Homotopic
        (G.invFun.comp ((ContinuousMap.id _).comp G.toFun)) :=
      (Homotopic.refl G.invFun).comp (hρσ.comp (Homotopic.refl G.toFun))
    exact h5.trans G.left_inv
  exact ⟨D.L.withSpheres (D.A.R ⊕ D.L.S), G.invFun.comp ρ, σ.comp G.toFun, hrs,
    hkill.comp_left G.invFun⟩

theorem selfDominationExists_of_parts (h1 : ProductSplits) (h2 : TietzeEquivalence)
    (h3 : Triangulable) (h4 : LetterDetected) : SelfDominationExists := by
  obtain ⟨P, r₀, s₀, hrs, hkill⟩ := exists_presData_selfDomination h1 h2 h4
  obtain ⟨V, _, L, ⟨e⟩⟩ := h3 P
  have hconn : ConnectedSpace L.space := connectedSpace_of_homotopyEquiv e inferInstance
  have hV : Nonempty V := by
    obtain ⟨x⟩ := hconn.toNonempty
    obtain ⟨v, -⟩ := x.2.2.1
    exact ⟨v⟩
  obtain ⟨r, s, h6, h7⟩ := exists_transport e _ _ hrs hkill
  exact ⟨V, inferInstance, hV, L, r, s, hconn, h6, h7⟩

end BorsukMutualDomination.Construction
