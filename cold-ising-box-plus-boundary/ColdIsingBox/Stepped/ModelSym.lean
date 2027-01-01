/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Model

/-!
# The mirror symmetry of the strip model (P7 S5)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

namespace Par

variable {P : Par} {l : ℕ}

theorem room1 : 1 ≤ P.r := le_trans (by norm_num) P.room

/-- The mirror image of a decorated defect, with the canonical path. -/
noncomputable def flipD (p : P.DBlock) (h : p.1.SymNormal) : P.DBlock :=
  ({ p.1.mirror with
      σ := p.1.mirror.canon
      good := Block.good_canon (h.mirror P.room1) }, p.2.image (image mirrorCell))

theorem flipD_symNormal (p : P.DBlock) (h : p.1.SymNormal) : (flipD p h).1.SymNormal := by
  rcases h.mirror P.room1 with ⟨e, n⟩ | ⟨e, n⟩
  · exact Or.inl ⟨e, n.left, n.right⟩
  · exact Or.inr ⟨e, n.left, n.right⟩

theorem clear_of_mirror {B : Block P.r P.N₀ P.s} {D : Finset (Finset (Cell 2))} {j : ℤ}
    (h : Clear P.r P.N₀ P.s B.mirror.b (D.image (image mirrorCell)) j) :
    Clear P.r P.N₀ P.s B.b D j := by
  have c : Clear P.r P.N₀ P.s B.mirror.b ∅ j :=
    ⟨h.straight, h.quiet, fun R hR ↦ absurd hR (notMem_empty R)⟩
  have d := clear_mir c
  have m : mir.map B.mirror.b = B.b := mir_mir B.b
  rw [m] at d
  refine ⟨d.straight, d.quiet, fun R hR w hw ↦ ?_⟩
  have := h.apart _ (mem_image_of_mem _ hR) _ (mem_image_of_mem _ hw)
  rwa [tm_mirrorCell] at this

theorem size_flipD (p : P.DBlock) (h : p.1.SymNormal) : P.size (flipD p h) = P.size p := by
  have a : (flipD p h).1.exc = p.1.exc := p.1.exc_mirror
  have b : ∑ R ∈ (flipD p h).2, R.card = ∑ R ∈ p.2, R.card := by
    change ∑ R ∈ p.2.image (image mirrorCell), R.card = _
    rw [sum_image (image_injective mirrorCell.injective).injOn]
    exact sum_congr rfl fun R _ ↦ card_mirrorSet R
  unfold size Block.ex
  rw [a, b]

theorem defect_flipD {p : P.DBlock} (h : P.Defect p) : P.Defect (flipD p h.sym) := by
  refine ⟨flipD_symNormal p h.sym, ?_, rfl, h.long, fun R hR ↦ ?_, fun j j0 jn c ↦ ?_⟩
  · change -p.1.u = 0
    rw [h.u0, neg_zero]
  · change R ∈ p.2.image (image mirrorCell) at hR
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hR
    have x := h.dec A hA
    refine ⟨footLinked_map mir x.linked, card_image_le.trans x.small, ?_, fun w hw ↦ ?_, ?_⟩
    · have e : nR P.rm P.N₀ (flipD p h.sym).1.b (A.image mirrorCell) =
          nR P.rm P.N₀ p.1.b A := nR_mirror p.1 A
      rw [e]
      exact x.relevant
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
      rw [tm_mirrorCell]
      exact x.inside z hz
    · have e : (flipD p h.sym).1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c (A.image mirrorCell) =
          p.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c A := p.1.qR_mirror A
      rw [e]
      exact x.pos
  · exact h.nc j j0 jn (clear_of_mirror c)

theorem flipD_flipD {p : P.DBlock} (h : P.Defect p) :
    flipD (flipD p h.sym) (defect_flipD h).sym = p := by
  have d := defect_flipD (defect_flipD h)
  have b : (flipD (flipD p h.sym) (defect_flipD h).sym).1.b = p.1.b := mir_mir p.1.b
  have v : (flipD (flipD p h.sym) (defect_flipD h).sym).1.v = p.1.v := neg_neg p.1.v
  refine Prod.ext (d.ext h rfl v b) ?_
  change (p.2.image (image mirrorCell)).image (image mirrorCell) = p.2
  rw [image_image]
  have e : (image mirrorCell ∘ image mirrorCell :
      Finset (Cell 2) → Finset (Cell 2)) = id := funext mirrorSet_mirrorSet
  rw [e, image_id]

/-- The mirror image of a small defect. -/
noncomputable def Small.flip (x : P.Small l) : P.Small l :=
  ⟨flipD x.1 x.spec.1.sym, (P.finite_small l).mem_toFinset.2
    ⟨defect_flipD x.spec.1, (size_flipD _ _).trans_le x.spec.2⟩⟩

theorem Small.flip_flip (x : P.Small l) : x.flip.flip = x :=
  Subtype.ext (flipD_flipD x.spec.1)

theorem Small.e_flip (x : P.Small l) : x.flip.1.1.e = -x.1.1.e :=
  x.1.1.e_mirror P.room1

theorem e₂_flip (x : P.Small l) : P.e₂ x.flip.1.1 = -P.e₂ x.1.1 := by
  have n3 := three_le x.spec.1
  have room := P.room
  have z : texc P.s x.1.1.b (x.1.1.n - 1) = 0 :=
    x.1.1.clear_end.straight _ (by omega) (by omega)
  obtain ⟨u, v, step, a, b⟩ := straight_of_texc x.1.1.good.near z
  rw [sub_add_cancel] at b
  have ev : v = x.1.1.v := b.unique x.1.1.at_end
  have cases : AtTime P.s x.1.1.b (x.1.1.n - 1) (x.1.1.v - 1) ∨
      AtTime P.s x.1.1.b (x.1.1.n - 1) (x.1.1.v + 1) := by
    rcases step with h | h
    · refine Or.inl ?_
      rwa [show x.1.1.v - 1 = u by omega]
    · refine Or.inr ?_
      rwa [show x.1.1.v + 1 = u by omega]
  have iff : AtTime P.s x.flip.1.1.b (x.flip.1.1.n - 1) (x.flip.1.1.v - 1) ↔
      AtTime P.s x.1.1.b (x.1.1.n - 1) (x.1.1.v + 1) := by
    change AtTime P.s (mir.map x.1.1.b) (x.1.1.n - 1) (-x.1.1.v - 1) ↔ _
    constructor
    · intro h
      have c := atTime_mir h
      rw [mir_mir] at c
      rwa [show -(-x.1.1.v - 1) = x.1.1.v + 1 by ring] at c
    · intro h
      have c := atTime_mir h
      rwa [show -(x.1.1.v + 1) = -x.1.1.v - 1 by ring] at c
  have not : AtTime P.s x.1.1.b (x.1.1.n - 1) (x.1.1.v - 1) →
      ¬AtTime P.s x.1.1.b (x.1.1.n - 1) (x.1.1.v + 1) := fun p q ↦ by
    have := p.unique q
    omega
  unfold e₂
  rcases cases with h | h
  · rw [if_pos h, if_neg fun q ↦ not h (iff.1 q)]
  · rw [if_neg fun q ↦ not q h, if_pos (iff.2 h), neg_neg]

/-- The symmetry of the inner strips. -/
noncomputable def phi (t : P.Tau l) : P.Tau l := (t.1.flip, t.2)

theorem phi_involutive : Function.Involutive (phi : P.Tau l → P.Tau l) := fun t ↦
  Prod.ext t.1.flip_flip rfl

theorem code_flip (x : P.Small l) : code x.flip = (code x).map (Strips.flipS phi) := by
  have not : ∀ e f : ℤ, (e = 1 ∨ e = -1) → f = -e → decide (f = 1) = !decide (e = 1) := by
    intro e f h g
    subst g
    rcases h with rfl | rfl <;> rfl
  have mid : inner x.flip = (inner x).map (Strips.flipS phi) := by
    unfold inner
    rw [List.map_map]
    rfl
  unfold code
  rw [List.map_cons, List.map_append, List.map_cons, List.map_nil, mid,
    not _ _ x.1.1.e_cases x.e_flip, not _ _ (P.e₂_cases x.1.1) (e₂_flip x)]
  rfl

theorem q_phi (t : P.Tau l) : (P.strips l).q (phi t) = (P.strips l).q t := by
  have e : t.1.flip.1.1.wt t.1.flip.1.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c =
      t.1.1.1.wt t.1.1.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c :=
    t.1.1.1.wt_mirror t.1.1.2
  change ite _ _ _ = ite _ _ _
  rw [show (phi t).2 = t.2 from rfl, show (phi t).1 = t.1.flip from rfl, e]

theorem sz_phi (t : P.Tau l) : (P.strips l).sz (phi t) = (P.strips l).sz t := by
  have e : P.size t.1.flip.1 = P.size t.1.1 := size_flipD t.1.1 t.1.spec.1.sym
  change ite _ _ _ = ite _ _ _
  rw [show (phi t).2 = t.2 from rfl, show (phi t).1 = t.1.flip from rfl, e]
  rfl

theorem d_phi (t : P.Tau l) : (P.strips l).d (phi t) = -(P.strips l).d t := by
  have v : t.1.flip.1.1.v = -t.1.1.1.v := rfl
  change ite _ _ _ = -ite _ _ _
  rw [show (phi t).2 = t.2 from rfl, show (phi t).1 = t.1.flip from rfl, v, t.1.e_flip,
    e₂_flip]
  split_ifs <;> ring

theorem ok_flip (b : List (Bool ⊕ P.Tau l)) (h : (P.strips l).ok b) :
    (P.strips l).ok (b.map (Strips.flipS phi)) := by
  obtain ⟨x, rfl⟩ : ∃ x : P.Small l, b = code x := h
  exact ⟨x.flip, (code_flip x).symm⟩

/-- **S5.**  The kinds of the defects are symmetric. -/
theorem symm_kinds (l T : ℕ) (Y : ℤ) (l₁ : ℕ) : ((P.strips l).kinds 1 l T Y l₁).Symm :=
  Strips.symm (good_strips l) phi phi_involutive q_phi sz_phi d_phi ok_flip

end Par

end ColdIsing.Stepped
