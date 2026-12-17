/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Reflection
public import AsphericalHopfQuestion.Aspherical.Thick

/-!
# Open pieces of a reflected space

Let `w : W × P → B` be an open embedding, where `W` and `B` have mirrors, finitely many in `B`.  To each
mirror of `W` belongs one of `B`, and different ones to different ones.  Suppose that `w (x, p)` lies in
such a mirror of `B` exactly if `x` lies in the mirror of `W`, and that the image of `w` meets no other
mirror of `B`.  Then the reflected space of `W`, times `P`, is an open piece of the reflected space of `B`
(`Reflected.exists_piece`).

Two uses.  For a one-point space `P` this compares two spaces with mirrors that share an open piece.
For `P = ℝ × ℝ` it gives a product neighbourhood of `W` reflected in the ball reflected
(`Sphere.exists_thick_reflected`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

section Piece

variable {W B P J J' : Type*} [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace P]
  {F : J → Set W} {F' : J' → Set B}

/-- The map of the reflected spaces.  A mirror of `B` that does not come from `W` gets the sign `1`. -/
def Reflected.piece (w : W × P → B) (κ : J ↪ J') (h1 : ∀ q j, w q ∈ F' (κ j) ↔ q.1 ∈ F j)
    (a : Reflected F × P) : Reflected F' :=
  ⟨(w (a.1.1.1, a.2), Function.extend κ a.1.1.2 1), fun j' ↦ by
    by_cases hj : ∃ j, κ j = j'
    · obtain ⟨j, rfl⟩ := hj
      have e := congrArg abs (κ.injective.extend_apply a.1.1.2 (1 : J' → ℝ) j)
      exact (a.1.2 j).imp (fun h ↦ ⟨(h1 _ j).2 h.1, e.trans_le h.2⟩) fun h ↦ e.trans h
    · exact Or.inr ((congrArg abs (Function.extend_apply' a.1.1.2 (1 : J' → ℝ) j' hj)).trans abs_one)⟩

/-- **An open piece with matching mirrors gives an open piece of the reflected space**, if `B` has finitely
many mirrors, and the piece meets only those that belong to mirrors of `W` (`h2`). -/
theorem Reflected.exists_piece [Finite J'] {w : W × P → B} (hw : IsOpenEmbedding w) (κ : J ↪ J')
    (h1 : ∀ q j, w q ∈ F' (κ j) ↔ q.1 ∈ F j) (h2 : ∀ q j', (∀ j, κ j ≠ j') → w q ∉ F' j') :
    ∃ e : Reflected F × P → Reflected F', IsOpenEmbedding e ∧
      (∀ m p, (e (m, p)).1.1 = w (m.1.1, p)) ∧
      ∀ z : Reflected F', z.1.1 ∈ range w → (∀ j', (∀ j, κ j ≠ j') → 0 < z.1.2 j') → z ∈ range e := by
  let O : Set (Reflected F') := {z | z.1.1 ∈ range w ∧ ∀ j', (∀ j, κ j ≠ j') → 0 < z.1.2 j'}
  have hO : IsOpen O := by
    have e : {z : Reflected F' | ∀ j', (∀ j, κ j ≠ j') → 0 < z.1.2 j'} =
        ⋂ (j' : J') (_ : ∀ j, κ j ≠ j'), {z : Reflected F' | 0 < z.1.2 j'} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
    have h3 : IsOpen {z : Reflected F' | ∀ j', (∀ j, κ j ≠ j') → 0 < z.1.2 j'} := by
      rw [e]
      exact isOpen_iInter_of_finite fun j' ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const ((continuous_apply j').comp (continuous_snd.comp continuous_subtypeVal))
    exact (hw.isOpen_range.preimage (continuous_fst.comp continuous_subtypeVal)).inter h3
  let q : O → W × P := fun z ↦ hw.isEmbedding.toHomeomorph.symm ⟨z.1.1.1, z.2.1⟩
  have hq : ∀ z, w (q z) = z.1.1.1 := fun z ↦
    congrArg Subtype.val (hw.isEmbedding.toHomeomorph.apply_symm_apply ⟨z.1.1.1, z.2.1⟩)
  have hqc : Continuous q := hw.isEmbedding.toHomeomorph.symm.continuous.comp
    ((continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
  have hmem : ∀ z : O, ((q z).1, fun j ↦ z.1.1.2 (κ j)) ∈ Reflected F := fun z j ↦
    (z.1.2 (κ j)).imp (fun h ↦ ⟨(h1 (q z) j).1 (by rw [hq z]; exact h.1), h.2⟩) id
  let g : O → Reflected F × P := fun z ↦ (⟨_, hmem z⟩, (q z).2)
  have hpO : ∀ a, Reflected.piece w κ h1 a ∈ O := fun a ↦ by
    refine ⟨mem_range_self _, fun j' hj ↦ ?_⟩
    exact one_pos.trans_eq (Function.extend_apply' a.1.1.2 (1 : J' → ℝ) j' fun ⟨j, e⟩ ↦ hj j e).symm
  have hgf : ∀ a, g ⟨Reflected.piece w κ h1 a, hpO a⟩ = a := fun a ↦ by
    have e : q ⟨Reflected.piece w κ h1 a, hpO a⟩ = (a.1.1.1, a.2) := hw.injective (hq _)
    have e1 := congrArg (fun c : W × P ↦ c.1) e
    have e2 := congrArg (fun c : W × P ↦ c.2) e
    exact Prod.ext (Subtype.ext (Prod.ext e1
      (funext fun j ↦ κ.injective.extend_apply a.1.1.2 (1 : J' → ℝ) j))) e2
  have hfg : ∀ z : O, Reflected.piece w κ h1 (g z) = z := fun z ↦ by
    refine Subtype.ext (Prod.ext (hq z) (funext fun j' ↦ ?_))
    by_cases hj : ∃ j, κ j = j'
    · obtain ⟨j, rfl⟩ := hj
      exact κ.injective.extend_apply (fun j ↦ z.1.1.2 (κ j)) (1 : J' → ℝ) j
    · refine (Function.extend_apply' (fun j ↦ z.1.1.2 (κ j)) (1 : J' → ℝ) j' hj).trans ?_
      have h3 : ∀ j, κ j ≠ j' := fun j e ↦ hj ⟨j, e⟩
      rcases z.1.2 j' with h | h
      · exact absurd (by rw [hq z]; exact h.1) (h2 (q z) j' h3)
      · exact h.symm.trans (abs_of_pos (z.2.2 j' h3))
  refine ⟨Reflected.piece w κ h1, isOpenEmbedding_of_inverse hO ?_ hpO g ?_ hgf hfg, fun _ _ ↦ rfl,
    fun z hz hp ↦ ⟨g ⟨z, hz, hp⟩, hfg ⟨z, hz, hp⟩⟩⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (hw.continuous.comp
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd))
      (continuous_pi fun j' ↦ ?_)) _
    by_cases hj : ∃ j, κ j = j'
    · obtain ⟨j, rfl⟩ := hj
      have e : (fun a : Reflected F × P ↦ Function.extend κ a.1.1.2 1 (κ j)) = fun a ↦ a.1.1.2 j :=
        funext fun a ↦ κ.injective.extend_apply a.1.1.2 (1 : J' → ℝ) j
      rw [e]
      exact (continuous_apply j).comp (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))
    · have e : (fun a : Reflected F × P ↦ Function.extend κ a.1.1.2 1 j') = fun _ ↦ (1 : ℝ) :=
        funext fun a ↦ Function.extend_apply' a.1.1.2 (1 : J' → ℝ) j' hj
      rw [e]
      exact continuous_const
  · refine Continuous.prodMk (Continuous.subtype_mk ((continuous_fst.comp hqc).prodMk
      (continuous_pi fun j ↦ ?_)) _) (continuous_snd.comp hqc)
    exact (continuous_apply (κ j)).comp
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))

end Piece

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) [Nonempty V]

/-- The cells whose mirror meets the ball. -/
def BallMirror : Type := {r : HalfCube.Cell S.U // ∃ x ∈ S.Ball, S.mir r x = 0}

instance : Finite S.BallMirror :=
  inferInstanceAs (Finite {r : HalfCube.Cell S.U // ∃ x ∈ S.Ball, S.mir r x = 0})

variable [Fintype V] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- **`W` reflected, times the plane, is an open piece of the ball reflected.** -/
theorem exists_thick_reflected :
    ∃ e : Reflected (fun (r : S.Mirror γ l) ↦ {x : S.W γ l | S.mir r.1 x.1 = 0}) × (ℝ × ℝ) →
        Reflected (fun (r : S.BallMirror) ↦ {x : S.Ball | S.mir r.1 x.1 = 0}), IsOpenEmbedding e := by
  obtain ⟨w, hw, hm⟩ := S.exists_thick γ l
  let κ : S.Mirror γ l ↪ S.BallMirror :=
    ⟨fun r ↦ ⟨r.1, r.2.imp fun _ hx ↦ ⟨hx.1.1.1, hx.2⟩⟩, fun r r' e ↦ by
      have h := congrArg (fun s : S.BallMirror ↦ s.1) e
      exact Subtype.ext h⟩
  obtain ⟨e, he, -, -⟩ := Reflected.exists_piece
    (F := fun (r : S.Mirror γ l) ↦ {x : S.W γ l | S.mir r.1 x.1 = 0})
    (F' := fun (r : S.BallMirror) ↦ {x : S.Ball | S.mir r.1 x.1 = 0}) hw κ (fun q j ↦ hm q j.1)
    fun q r hr h ↦ hr ⟨r.1, q.1.1, q.1.2, (hm q r.1).1 h⟩ (Subtype.ext rfl)
  exact ⟨e, he⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical
