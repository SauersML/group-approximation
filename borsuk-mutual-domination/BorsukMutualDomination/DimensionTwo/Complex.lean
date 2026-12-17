/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.DimensionTwo.Cells
public import BorsukMutualDomination.DimensionTwo.Collapse
public import BorsukMutualDomination.DimensionTwo.Nerve

/-!
# The complex of a finite presentation is a finite complex of dimension two

`exists_finComplex_card_le_three`: for finitely many letters and words, `PC rel` is homotopy
equivalent to a finite simplicial complex whose faces have at most three vertices.

The cells of `Cells.lean` are simplices with at most four corners, and for every point of their
union one corner lies in all cells through it.  So the union is homotopy equivalent to the complex
of these corners (`Nerve.lean`).  The only faces with four corners are the joins of a segment `f` on
the boundary of a square with an edge `a` of a letter.  The two ends of `f` lie together in no other
join, so the side with the corners `f.1`, `f.2`, `a.2` is free, and each of these tetrahedra can be
pushed in from there (`Collapse.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open BorsukMutualDomination.Construction BorsukMutualDomination.Construction.Triangulate
open scoped ContinuousMap

/-- **The complex of a finite presentation is homotopy equivalent to a finite simplicial complex
whose faces have at most three vertices.** -/
theorem exists_finComplex_card_le_three {S R : Type} [Fintype S] [Fintype R]
    (rel : R → List (S × Bool)) :
    ∃ (V : Type) (_ : Fintype V) (L : FinComplex V), (∀ s ∈ L.faces, s.card ≤ 3) ∧
      Nonempty (PC rel ≃ₕ L.space) := by
  classical
  obtain ⟨F⟩ := exists_frame rel
  obtain ⟨e⟩ := F.nonempty_homotopyEquiv
  obtain ⟨hW, L, hL, ⟨e'⟩⟩ := exists_homotopyEquiv_nerve F.finite_cells
    (fun q hq ↦ (F.isCompact_convex hq).1.isClosed) (fun q hq ↦ (F.isCompact_convex hq).2)
    (fun q hq ↦ F.nonempty_of_mem_cells hq) F.finite_verts (fun w hw ↦ F.exists_cell hw)
    fun x hx ↦ F.exists_vert hx
  -- the joins with four corners
  let T : Set (Σ _ : R, (ℝ × ℝ) × (ℝ × ℝ)) :=
    {k | k.2 ∈ F.G k.1 ∧ F.lab k.1 k.2 ∈ loopEdges S}
  have hTfin : T.Finite := by
    refine (Set.finite_iUnion fun r ↦ (F.finite_G r).image
      fun f ↦ (⟨r, f⟩ : Σ _ : R, (ℝ × ℝ) × (ℝ × ℝ))).subset ?_
    rintro ⟨r, f⟩ hk
    exact Set.mem_iUnion.mpr ⟨r, f, hk.1, rfl⟩
  have : Finite T := hTfin.to_subtype
  have hdisc : ∀ r, ∀ v ∈ F.V r, (join r 0 0 v : Ambient S R) ∈ F.verts := fun r v hv ↦
    Or.inr ⟨r, v, Or.inr hv, rfl⟩
  have hflat : ∀ v ∈ loopVerts S, ((v, 0) : Ambient S R) ∈ F.verts := fun v hv ↦
    Or.inl ⟨v, hv, rfl⟩
  -- the four corners of such a join
  let p : T → F.verts := fun k ↦
    ⟨join k.1.1 0 0 k.1.2.1, hdisc _ _ ((F.isGraph _).fst_mem _ k.2.1)⟩
  let q : T → F.verts := fun k ↦
    ⟨join k.1.1 0 0 k.1.2.2, hdisc _ _ ((F.isGraph _).snd_mem _ k.2.1)⟩
  let a : T → F.verts := fun k ↦
    ⟨((F.lab k.1.1 k.1.2).1, 0), hflat _ (isGraph_loop.fst_mem _ k.2.2)⟩
  let b : T → F.verts := fun k ↦
    ⟨((F.lab k.1.1 k.1.2).2, 0), hflat _ (isGraph_loop.snd_mem _ k.2.2)⟩
  have hne : ∀ {r : R} {v : ℝ × ℝ} {x : S → ℝ × ℝ}, (join r 0 0 v : Ambient S R) ≠ (x, 0) :=
    fun h ↦ zero_ne_one (join_eq_flat h).1
  have hpq : ∀ k, p k ≠ q k := fun k h ↦
    (F.isGraph _).ne _ k.2.1 (join_inj (congrArg Subtype.val h) zero_lt_one).2.2
  have hab : ∀ k, a k ≠ b k := fun k h ↦
    isGraph_loop.ne _ k.2.2 (congrArg Prod.fst (congrArg Subtype.val h))
  -- a face with the corners `p`, `q`, `b` lies in the join
  have hface : ∀ k, ∀ s ∈ L.faces, p k ∈ s → q k ∈ s → b k ∈ s →
      ∀ v ∈ s, (v : Ambient S R) ∈ F.joint k.1.1 k.1.2 := by
    rintro ⟨⟨r, f⟩, hf, hl⟩ s hs h1 h2 h3
    obtain ⟨c, hc, hsc⟩ := (hL s).mp hs
    have h1' : (join r 0 0 f.1 : Ambient S R) ∈ c := hsc _ h1
    have h2' : (join r 0 0 f.2 : Ambient S R) ∈ c := hsc _ h2
    have h3' : (((F.lab r f).2, 0) : Ambient S R) ∈ c := hsc _ h3
    rcases hc with ⟨d, -, rfl⟩ | ⟨r', g, -, rfl⟩ | ⟨r', g, hg, rfl⟩
    · exact absurd h1' (join_notMem_edge zero_lt_one)
    · exact absurd h3' flat_notMem_plate
    · obtain ⟨hr, h4⟩ := Frame.join_mem_joint zero_lt_one h1'
      obtain ⟨-, h5⟩ := Frame.join_mem_joint zero_lt_one h2'
      subst hr
      have hfg : f = g := (F.isGraph r).eq_of_ends hf hg h4 h5
      subst hfg
      exact hsc
  refine Exists.elim (exists_collapse L p q a b hpq
    (fun k h ↦ hne (congrArg Subtype.val h)) (fun k h ↦ hne (congrArg Subtype.val h))
    (fun k ↦ ⟨fun h ↦ hne (congrArg Subtype.val h).symm, fun h ↦ hne (congrArg Subtype.val h).symm,
      hab k⟩) ?_ ?_ ?_ ?_) ?_
  · -- the four corners form a face
    intro k
    refine ⟨{p k, q k, a k, b k}, (hL _).mpr
      ⟨F.joint k.1.1 k.1.2, Or.inr (Or.inr ⟨_, _, k.2.1, rfl⟩), fun v hv ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv | hv
      · rw [hv]
        exact Frame.disc_mem_joint (left_mem_segment ℝ _ _)
      · rw [hv]
        exact Frame.disc_mem_joint (right_mem_segment ℝ _ _)
      · rw [hv]
        exact Frame.flat_mem_joint.mpr (left_mem_segment ℝ _ _)
      · rw [hv]
        exact Frame.flat_mem_joint.mpr (right_mem_segment ℝ _ _)
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · -- the side `p`, `q`, `b` is free
    intro k s hs h1 h2 h3 v hv
    rcases Frame.vert_joint k.2.1 v.2 (hface k s hs h1 h2 h3 v hv) with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  · -- and it belongs to one join only
    intro k l s hs h1 h2 h3 h1' h2' _
    obtain ⟨hr, h4⟩ := Frame.join_mem_joint zero_lt_one (hface k s hs h1 h2 h3 _ h1')
    obtain ⟨-, h5⟩ := Frame.join_mem_joint zero_lt_one (hface k s hs h1 h2 h3 _ h2')
    obtain ⟨⟨r, f⟩, hf, hl⟩ := k
    obtain ⟨⟨r', g⟩, hg, hl'⟩ := l
    have hr' : r' = r := hr
    subst hr'
    have hfg : g = f := (F.isGraph r').eq_of_ends hg hf h4 h5
    subst hfg
    rfl
  · -- every other face has at most three corners
    intro s hs
    have hcard : ∀ x y z : Ambient S R,
        (∀ v ∈ s, (v : Ambient S R) = x ∨ (v : Ambient S R) = y ∨ (v : Ambient S R) = z) →
        s.card ≤ 3 := by
      intro x y z h
      rw [← Finset.card_image_of_injective s Subtype.val_injective]
      refine (Finset.card_le_card (t := {x, y, z}) fun w hw ↦ ?_).trans Finset.card_le_three
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_insert.mpr ((h v hv).imp_right fun h' ↦
        Finset.mem_insert.mpr (h'.imp_right Finset.mem_singleton.mpr))
    obtain ⟨c, hc, hsc⟩ := (hL s).mp hs
    rcases hc with ⟨d, hd, rfl⟩ | ⟨r, f, hf, rfl⟩ | ⟨r, f, hf, rfl⟩
    · exact Or.inl (hcard (d.1, 0) (d.2, 0) (d.2, 0) fun v hv ↦
        (Frame.vert_edge hd v.2 (hsc v hv)).imp_right Or.inl)
    · exact Or.inl (hcard _ _ _ fun v hv ↦ Frame.vert_plate hf v.2 (hsc v hv))
    · rcases F.lab_mem r f hf with hl | hl
      · refine Or.inl (hcard (join r 0 0 f.1) (join r 0 0 f.2) (0, 0) fun v hv ↦ ?_)
        have h := Frame.vert_joint hf v.2 (hsc v hv)
        rw [hl] at h
        exact h.imp_right fun h' ↦ h'.imp_right fun h'' ↦ h''.elim id id
      · let k : T := ⟨⟨r, f⟩, hf, hl⟩
        have hv4 := fun (v : F.verts) (hv : v ∈ s) ↦ Frame.vert_joint hf v.2 (hsc v hv)
        by_cases h1 : p k ∈ s
        · by_cases h2 : q k ∈ s
          · by_cases h3 : b k ∈ s
            · exact Or.inr ⟨k, h1, h2, h3⟩
            · refine Or.inl (hcard (join r 0 0 f.1) (join r 0 0 f.2) ((F.lab r f).1, 0)
                fun v hv ↦ ?_)
              rcases hv4 v hv with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · have hvb : v = b k := Subtype.ext h
                exact (h3 (hvb ▸ hv)).elim
          · refine Or.inl (hcard (join r 0 0 f.1) ((F.lab r f).1, 0) ((F.lab r f).2, 0)
              fun v hv ↦ ?_)
            rcases hv4 v hv with h | h | h | h
            · exact Or.inl h
            · have hvq : v = q k := Subtype.ext h
              exact (h2 (hvq ▸ hv)).elim
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
        · refine Or.inl (hcard (join r 0 0 f.2) ((F.lab r f).1, 0) ((F.lab r f).2, 0)
            fun v hv ↦ ?_)
          rcases hv4 v hv with h | h | h | h
          · have hvp : v = p k := Subtype.ext h
            exact (h1 (hvp ▸ hv)).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
  · rintro L' ⟨hL', ⟨e''⟩⟩
    exact ⟨F.verts, hW, L', hL', ⟨e.trans (e'.trans e'')⟩⟩

end BorsukMutualDomination
