/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Cells

/-!
# The complex of a finite presentation is a union of the pieces, up to homotopy

This file proves what `Cells` announces.

* `exists_sides`: the boundary of the square can be cut into finitely many boxes, so that the
  boundary word maps each box into one of the five segments of a letter or to the base point.  This
  property of a path passes to products and inverses (`Splits`), and the loop of a letter has it.
* `isClosed_piece` and `convex_piece`: every piece is closed and convex.
* `nonempty_homotopyEquiv`: the complex is homotopy equivalent to the union of the pieces.  The
  embedding `emb` and the retraction `retr` are the ones of `Triangulate`.  On `flat e` the
  retraction goes to the segment `e`.  On `inner q k` it stays in the full join, and the full join
  lies in the union of `inner q k` and `flat (q.target k)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DegreeOneSelfMap.Construction.Cells

open Triangulate ContinuousMap
open scoped unitInterval

variable {S R : Type}

namespace PiecesOfComplex

/-! ## Paths that run along the segments -/

/-- Finitely many intervals `[C.1, C.2.1]` cover the unit interval, and the path maps each of them
into the piece `C.2.2` of the wedge. -/
def Splits [DecidableEq S] (γ : Path (0 : S → ℝ × ℝ) 0) : Prop :=
  ∃ 𝒞 : Set (ℝ × ℝ × Arm S), 𝒞.Finite ∧ (∀ C ∈ 𝒞, 0 ≤ C.1 ∧ C.1 ≤ C.2.1 ∧ C.2.1 ≤ 1) ∧
    (∀ t : I, ∃ C ∈ 𝒞, C.1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ C.2.1) ∧
    ∀ C ∈ 𝒞, ∀ t : I, C.1 ≤ (t : ℝ) → (t : ℝ) ≤ C.2.1 → γ t ∈ arm C.2.2

theorem splits_refl [DecidableEq S] : Splits (Path.refl (0 : S → ℝ × ℝ)) := by
  refine ⟨{(0, 1, none)}, Set.finite_singleton _, ?_, fun t ↦ ⟨_, rfl, t.2.1, t.2.2⟩, ?_⟩
  · rintro C rfl
    have h : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one, le_rfl⟩
    exact h
  · rintro C rfl t - -
    exact Set.mem_singleton (0 : S → ℝ × ℝ)

theorem Splits.symm [DecidableEq S] {γ : Path (0 : S → ℝ × ℝ) 0} (h : Splits γ) :
    Splits γ.symm := by
  obtain ⟨𝒞, hfin, hC, hcov, harm⟩ := h
  refine ⟨(fun C : ℝ × ℝ × Arm S ↦ (1 - C.2.1, 1 - C.1, C.2.2)) '' 𝒞, hfin.image _, ?_,
    fun t ↦ ?_, ?_⟩
  · rintro _ ⟨C, hCm, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hC C hCm
    exact ⟨(by linarith : 0 ≤ 1 - C.2.1), (by linarith : 1 - C.2.1 ≤ 1 - C.1),
      (by linarith : 1 - C.1 ≤ 1)⟩
  · obtain ⟨C, hCm, h1, h2⟩ := hcov (σ t)
    rw [unitInterval.coe_symm_eq] at h1 h2
    exact ⟨_, ⟨C, hCm, rfl⟩, (by linarith : 1 - C.2.1 ≤ (t : ℝ)),
      (by linarith : (t : ℝ) ≤ 1 - C.1)⟩
  · rintro _ ⟨C, hCm, rfl⟩ t h1 h2
    have h1' : 1 - C.2.1 ≤ (t : ℝ) := h1
    have h2' : (t : ℝ) ≤ 1 - C.1 := h2
    have h3 : C.1 ≤ ((σ t : I) : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      linarith
    have h4 : ((σ t : I) : ℝ) ≤ C.2.1 := by
      rw [unitInterval.coe_symm_eq]
      linarith
    exact harm C hCm (σ t) h3 h4

theorem Splits.trans [DecidableEq S] {γ γ' : Path (0 : S → ℝ × ℝ) 0} (h : Splits γ)
    (h' : Splits γ') : Splits (γ.trans γ') := by
  obtain ⟨𝒞, hfin, hC, hcov, harm⟩ := h
  obtain ⟨𝒞', hfin', hC', hcov', harm'⟩ := h'
  -- the two halves of the path
  have hlow : ∀ t : I, (t : ℝ) ≤ 1 / 2 → ∃ s : I, (s : ℝ) = 2 * t ∧ (γ.trans γ') t = γ s := by
    intro t ht
    have hs : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
    refine ⟨⟨_, hs⟩, rfl, ?_⟩
    rw [← Path.extend_extends' (γ.trans γ') t, Path.extend_trans_of_le_half _ _ ht,
      Path.extend_apply γ hs]
  have hhigh : ∀ t : I, 1 / 2 ≤ (t : ℝ) →
      ∃ s : I, (s : ℝ) = 2 * t - 1 ∧ (γ.trans γ') t = γ' s := by
    intro t ht
    have hs : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
    refine ⟨⟨_, hs⟩, rfl, ?_⟩
    rw [← Path.extend_extends' (γ.trans γ') t, Path.extend_trans_of_half_le _ _ ht,
      Path.extend_apply γ' hs]
  refine ⟨(fun C : ℝ × ℝ × Arm S ↦ (C.1 / 2, C.2.1 / 2, C.2.2)) '' 𝒞 ∪
    (fun C : ℝ × ℝ × Arm S ↦ ((C.1 + 1) / 2, (C.2.1 + 1) / 2, C.2.2)) '' 𝒞',
    (hfin.image _).union (hfin'.image _), ?_, fun t ↦ ?_, ?_⟩
  · rintro _ (⟨C, hCm, rfl⟩ | ⟨C, hCm, rfl⟩)
    · obtain ⟨h0, h1, h2⟩ := hC C hCm
      exact ⟨(by linarith : 0 ≤ C.1 / 2), (by linarith : C.1 / 2 ≤ C.2.1 / 2),
        (by linarith : C.2.1 / 2 ≤ 1)⟩
    · obtain ⟨h0, h1, h2⟩ := hC' C hCm
      exact ⟨(by linarith : 0 ≤ (C.1 + 1) / 2), (by linarith : (C.1 + 1) / 2 ≤ (C.2.1 + 1) / 2),
        (by linarith : (C.2.1 + 1) / 2 ≤ 1)⟩
  · rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · obtain ⟨s, hs, -⟩ := hlow t ht
      obtain ⟨C, hCm, h1, h2⟩ := hcov s
      exact ⟨_, Or.inl ⟨C, hCm, rfl⟩, (by linarith : C.1 / 2 ≤ (t : ℝ)),
        (by linarith : (t : ℝ) ≤ C.2.1 / 2)⟩
    · obtain ⟨s, hs, -⟩ := hhigh t ht
      obtain ⟨C, hCm, h1, h2⟩ := hcov' s
      exact ⟨_, Or.inr ⟨C, hCm, rfl⟩, (by linarith : (C.1 + 1) / 2 ≤ (t : ℝ)),
        (by linarith : (t : ℝ) ≤ (C.2.1 + 1) / 2)⟩
  · rintro _ (⟨C, hCm, rfl⟩ | ⟨C, hCm, rfl⟩) t h1 h2
    · have h1' : C.1 / 2 ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ C.2.1 / 2 := h2
      have h3 : C.2.1 ≤ 1 := (hC C hCm).2.2
      obtain ⟨s, hs, hts⟩ := hlow t (by linarith)
      rw [hts]
      exact harm C hCm s (by linarith) (by linarith)
    · have h1' : (C.1 + 1) / 2 ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ (C.2.1 + 1) / 2 := h2
      have h3 : 0 ≤ C.1 := (hC' C hCm).1
      obtain ⟨s, hs, hts⟩ := hhigh t (by linarith)
      rw [hts]
      exact harm' C hCm s (by linarith) (by linarith)

/-- A point of the loop of `s` that divides a segment in the ratio `c` lies in that segment. -/
theorem triLoop_mem_arm [DecidableEq S] (s : S) (t : I) (i : Fin 5) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : knot i.castSucc = (x₁, x₂)) (hy : knot i.succ = (y₁, y₂)) (c : ℝ) (h0 : 0 ≤ c)
    (h1 : c ≤ 1) (hX : planeX (t : ℝ) = (1 - c) * x₁ + c * y₁)
    (hY : planeY (t : ℝ) = (1 - c) * x₂ + c * y₂) : triLoop s t ∈ arm (some (s, i)) := by
  have h : (planeX (t : ℝ), planeY (t : ℝ)) ∈ segment ℝ (knot i.castSucc) (knot i.succ) := by
    rw [hx, hy]
    exact ⟨1 - c, c, sub_nonneg.mpr h1, h0, sub_add_cancel 1 c, Prod.ext hX.symm hY.symm⟩
  exact ⟨_, h, rfl⟩

theorem splits_triLoop [DecidableEq S] (s : S) : Splits (triLoop s) := by
  refine ⟨{(0, 1 / 4, some (s, 0)), (1 / 4, 1 / 2, some (s, 1)), (1 / 2, 3 / 4, some (s, 2)),
    (3 / 4, 7 / 8, some (s, 3)), (7 / 8, 1, some (s, 4))}, Set.toFinite _, ?_, fun t ↦ ?_, ?_⟩
  · rintro C (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 0), (by norm_num : (0 : ℝ) ≤ 1 / 4),
        (by norm_num : (1 / 4 : ℝ) ≤ 1)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4), (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
        (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
        (by norm_num : (3 / 4 : ℝ) ≤ 1)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4), (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8),
        (by norm_num : (7 / 8 : ℝ) ≤ 1)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 7 / 8), (by norm_num : (7 / 8 : ℝ) ≤ 1),
        (by norm_num : (1 : ℝ) ≤ 1)⟩
  · rcases le_total (t : ℝ) (1 / 4) with h1 | h1
    · exact ⟨_, Or.inl rfl, t.2.1, h1⟩
    rcases le_total (t : ℝ) (1 / 2) with h2 | h2
    · exact ⟨_, Or.inr (Or.inl rfl), h1, h2⟩
    rcases le_total (t : ℝ) (3 / 4) with h3 | h3
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h2, h3⟩
    rcases le_total (t : ℝ) (7 / 8) with h4 | h4
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h3, h4⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), h4, t.2.2⟩
  · rintro C (rfl | rfl | rfl | rfl | rfl) t h1 h2
    · have h1' : (0 : ℝ) ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ 1 / 4 := h2
      have h3 : (t : ℝ) ≤ 1 / 2 := by linarith
      refine triLoop_mem_arm s t 0 (x₁ := 0) (x₂ := 0) (y₁ := 1 / 4) (y₂ := 0) rfl rfl
        (4 * (t : ℝ)) (by linarith) (by linarith) ?_ ?_
      · rw [planeX_low h3]
        ring
      · rw [planeY_low h3]
        ring
    · have h1' : 1 / 4 ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ 1 / 2 := h2
      refine triLoop_mem_arm s t 1 (x₁ := 1 / 4) (x₂ := 0) (y₁ := 1 / 2) (y₂ := 0) rfl rfl
        (4 * (t : ℝ) - 1) (by linarith) (by linarith) ?_ ?_
      · rw [planeX_low h2']
        ring
      · rw [planeY_low h2']
        ring
    · have h1' : 1 / 2 ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ 3 / 4 := h2
      refine triLoop_mem_arm s t 2 (x₁ := 1 / 2) (x₂ := 0) (y₁ := 1 / 4) (y₂ := 1 / 2) rfl rfl
        (4 * (t : ℝ) - 2) (by linarith) (by linarith) ?_ ?_
      · rw [planeX_high h1']
        ring
      · rw [planeY_mid h1' h2']
        ring
    · have h1' : 3 / 4 ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ 7 / 8 := h2
      have h3 : 1 / 2 ≤ (t : ℝ) := by linarith
      refine triLoop_mem_arm s t 3 (x₁ := 1 / 4) (x₂ := 1 / 2) (y₁ := 1 / 8) (y₂ := 1 / 4) rfl rfl
        (8 * (t : ℝ) - 6) (by linarith) (by linarith) ?_ ?_
      · rw [planeX_high h3]
        ring
      · rw [planeY_high h1' t.2.2]
        ring
    · have h1' : 7 / 8 ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ 1 := h2
      have h3 : 1 / 2 ≤ (t : ℝ) := by linarith
      have h4 : 3 / 4 ≤ (t : ℝ) := by linarith
      refine triLoop_mem_arm s t 4 (x₁ := 1 / 8) (x₂ := 1 / 4) (y₁ := 0) (y₂ := 0) rfl rfl
        (8 * (t : ℝ) - 7) (by linarith) (by linarith) ?_ ?_
      · rw [planeX_high h3]
        ring
      · rw [planeY_high h4 h2']
        ring

theorem splits_wordPath [DecidableEq S] (w : List (S × Bool)) : Splits (wordPath triLoop w) := by
  induction w with
  | nil => exact splits_refl
  | cons a w ih =>
    obtain ⟨s, _ | _⟩ := a
    · exact (splits_triLoop s).symm.trans ih
    · exact (splits_triLoop s).trans ih

/-! ## Boxes on the boundary of the square -/

/-- The box `[q.1, q.2.1]` lies on the boundary of the square of `r`, and the boundary word maps it
into the piece `q.2.2` of the wedge. -/
structure IsBox [DecidableEq S] (rel : R → List (S × Bool)) (r : R)
    (q : (ℝ × ℝ) × (ℝ × ℝ) × Arm S) : Prop where
  le : q.1 ≤ q.2.1
  norm_eq : ∀ p ∈ Set.Icc q.1 q.2.1, ‖p‖ = 1
  bdry_mem : ∀ p ∈ Set.Icc q.1 q.2.1, bdry rel r p ∈ arm q.2.2

/-- A box on which the boundary word is zero. -/
theorem isBox_zero [DecidableEq S] (rel : R → List (S × Bool)) {r : R} {a b : ℝ × ℝ} (h : a ≤ b)
    (h' : ∀ p ∈ Set.Icc a b, ‖p‖ = 1 ∧ bdry rel r p = 0) : IsBox rel r (a, b, none) where
  le := h
  norm_eq p hp := (h' p hp).1
  bdry_mem p hp := (h' p hp).2

theorem exists_boxes [DecidableEq S] (rel : R → List (S × Bool)) (r : R) :
    ∃ 𝒮 : Set ((ℝ × ℝ) × (ℝ × ℝ) × Arm S), 𝒮.Finite ∧ (∀ q ∈ 𝒮, IsBox rel r q) ∧
      ∀ p, ‖p‖ = 1 → ∃ q ∈ 𝒮, p ∈ Set.Icc q.1 q.2.1 := by
  obtain ⟨𝒞, hfin, hC, hcov, harm⟩ := splits_wordPath (rel r)
  refine ⟨({((1, -1), (1, 1), none), ((-1, -1), (1, -1), none), ((-1, 1), (1, 1), none)} :
      Set ((ℝ × ℝ) × (ℝ × ℝ) × Arm S)) ∪
    (fun C : ℝ × ℝ × Arm S ↦ (((-1 : ℝ), 2 * C.1 - 1), ((-1 : ℝ), 2 * C.2.1 - 1), C.2.2)) '' 𝒞,
    (Set.toFinite _).union (hfin.image _), ?_, ?_⟩
  · rintro _ ((rfl | rfl | rfl) | ⟨C, hCm, rfl⟩)
    · refine isBox_zero rel ⟨le_rfl, (by norm_num : (-1 : ℝ) ≤ 1)⟩ fun p hp ↦ ?_
      have hp' : ((1 : ℝ) ≤ p.1 ∧ (-1 : ℝ) ≤ p.2) ∧ (p.1 ≤ (1 : ℝ) ∧ p.2 ≤ (1 : ℝ)) := hp
      have h1 : p.1 = 1 := le_antisymm hp'.2.1 hp'.1.1
      have h2 : |p.1| = 1 := by rw [h1, abs_one]
      have h3 : |p.2| ≤ 1 := abs_le.mpr ⟨hp'.1.2, hp'.2.2⟩
      exact ⟨norm_eq_one_of_fst (norm_le_one h2.le h3) h2, bdry_right rel r h1⟩
    · refine isBox_zero rel ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩ fun p hp ↦ ?_
      have hp' : ((-1 : ℝ) ≤ p.1 ∧ (-1 : ℝ) ≤ p.2) ∧ (p.1 ≤ (1 : ℝ) ∧ p.2 ≤ (-1 : ℝ)) := hp
      have h1 : p.2 = -1 := le_antisymm hp'.2.2 hp'.1.2
      have h2 : |p.2| = 1 := by rw [h1, abs_neg, abs_one]
      have h3 : |p.1| ≤ 1 := abs_le.mpr ⟨hp'.1.1, hp'.2.1⟩
      exact ⟨norm_eq_one_of_snd (norm_le_one h3 h2.le) h2, bdry_bottom rel r h1⟩
    · refine isBox_zero rel ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩ fun p hp ↦ ?_
      have hp' : ((-1 : ℝ) ≤ p.1 ∧ (1 : ℝ) ≤ p.2) ∧ (p.1 ≤ (1 : ℝ) ∧ p.2 ≤ (1 : ℝ)) := hp
      have h1 : p.2 = 1 := le_antisymm hp'.2.2 hp'.1.2
      have h2 : |p.2| = 1 := by rw [h1, abs_one]
      have h3 : |p.1| ≤ 1 := abs_le.mpr ⟨hp'.1.1, hp'.2.1⟩
      exact ⟨norm_eq_one_of_snd (norm_le_one h3 h2.le) h2, bdry_top rel r h1⟩
    · obtain ⟨h0, h1, h2⟩ := hC C hCm
      have hle : 2 * C.1 - 1 ≤ 2 * C.2.1 - 1 := by linarith
      refine ⟨⟨le_rfl, hle⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · have hp' : ((-1 : ℝ) ≤ p.1 ∧ 2 * C.1 - 1 ≤ p.2) ∧
          (p.1 ≤ (-1 : ℝ) ∧ p.2 ≤ 2 * C.2.1 - 1) := hp
        have h3 : p.1 = -1 := le_antisymm hp'.2.1 hp'.1.1
        have h4 : |p.1| = 1 := by rw [h3, abs_neg, abs_one]
        have h5 : |p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp'.1.2], by linarith [hp'.2.2]⟩
        exact norm_eq_one_of_fst (norm_le_one h4.le h5) h4
      · have hp' : ((-1 : ℝ) ≤ p.1 ∧ 2 * C.1 - 1 ≤ p.2) ∧
          (p.1 ≤ (-1 : ℝ) ∧ p.2 ≤ 2 * C.2.1 - 1) := hp
        obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hp'
        have h7 : (clamp ((p.2 + 1) / 2) : ℝ) = (p.2 + 1) / 2 :=
          clamp_val (by linarith) (by linarith)
        have h8 : C.1 ≤ (clamp ((p.2 + 1) / 2) : ℝ) := by
          rw [h7]
          linarith
        have h9 : (clamp ((p.2 + 1) / 2) : ℝ) ≤ C.2.1 := by
          rw [h7]
          linarith
        rw [bdry_left rel r (le_antisymm h5 h3)]
        exact harm C hCm (clamp ((p.2 + 1) / 2)) h8 h9
  · intro p hp
    have ha : -1 ≤ p.1 ∧ p.1 ≤ 1 := abs_le.mp (abs_fst_le hp.le)
    have hb : -1 ≤ p.2 ∧ p.2 ≤ 1 := abs_le.mp (abs_snd_le hp.le)
    have hmax : max |p.1| |p.2| = 1 := (Prod.norm_def p).symm.trans hp
    rcases max_choice |p.1| |p.2| with h | h
    · rw [h] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
      · exact ⟨_, Or.inl (Or.inl rfl), ⟨h1.symm.le, hb.1⟩, h1.le, hb.2⟩
      · obtain ⟨C, hCm, h2, h3⟩ :=
          hcov ⟨(p.2 + 1) / 2, by linarith [hb.1], by linarith [hb.2]⟩
        have h2' : C.1 ≤ (p.2 + 1) / 2 := h2
        have h3' : (p.2 + 1) / 2 ≤ C.2.1 := h3
        exact ⟨_, Or.inr ⟨C, hCm, rfl⟩, ⟨h1.symm.le, (by linarith : 2 * C.1 - 1 ≤ p.2)⟩, h1.le,
          (by linarith : p.2 ≤ 2 * C.2.1 - 1)⟩
    · rw [h] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
      · exact ⟨_, Or.inl (Or.inr (Or.inr rfl)), ⟨ha.1, h1.symm.le⟩, ha.2, h1.le⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), ⟨ha.1, h1.symm.le⟩, ha.2, h1.le⟩

/-! ## The segments -/

theorem convex_arm [DecidableEq S] (e : Arm S) : Convex ℝ (arm e) := by
  obtain _ | ⟨s, i⟩ := e
  · exact convex_singleton (0 : S → ℝ × ℝ)
  · exact (convex_segment (knot i.castSucc) (knot i.succ)).linear_image
      (LinearMap.single ℝ (fun _ : S ↦ ℝ × ℝ) s)

theorem isCompact_arm [DecidableEq S] (e : Arm S) : IsCompact (arm e) := by
  obtain _ | ⟨s, i⟩ := e
  · exact (isCompact_singleton : IsCompact ({0} : Set (S → ℝ × ℝ)))
  · have h : IsCompact (segment ℝ (knot i.castSucc) (knot i.succ)) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact h.image (continuous_single (A := fun _ : S ↦ ℝ × ℝ) s)

theorem time_aux {u v : ℝ × ℝ} {x₁ x₂ y₁ y₂ a b : ℝ} (hu : u = (x₁, x₂)) (hv : v = (y₁, y₂))
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hX : planeX t = a * x₁ + b * y₁)
    (hY : planeY t = a * x₂ + b * y₂) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (planeX t, planeY t) = a • u + b • v := by
  rw [hu, hv]
  exact ⟨t, h0, h1, Prod.ext hX hY⟩

/-- Every point of the five segments is a point of the loop around the triangle. -/
theorem exists_time (i : Fin 5) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (planeX t, planeY t) = a • knot i.castSucc + b • knot i.succ := by
  obtain rfl : a = 1 - b := by linarith
  match i with
  | 0 =>
    have h : b / 4 ≤ 1 / 2 := by linarith
    refine time_aux (x₁ := 0) (x₂ := 0) (y₁ := 1 / 4) (y₂ := 0) rfl rfl (b / 4) (by linarith)
      (by linarith) ?_ ?_
    · rw [planeX_low h]
      ring
    · rw [planeY_low h]
      ring
  | 1 =>
    have h : 1 / 4 + b / 4 ≤ 1 / 2 := by linarith
    refine time_aux (x₁ := 1 / 4) (x₂ := 0) (y₁ := 1 / 2) (y₂ := 0) rfl rfl (1 / 4 + b / 4)
      (by linarith) (by linarith) ?_ ?_
    · rw [planeX_low h]
      ring
    · rw [planeY_low h]
      ring
  | 2 =>
    have h : 1 / 2 ≤ 1 / 2 + b / 4 := by linarith
    have h' : 1 / 2 + b / 4 ≤ 3 / 4 := by linarith
    refine time_aux (x₁ := 1 / 2) (x₂ := 0) (y₁ := 1 / 4) (y₂ := 1 / 2) rfl rfl (1 / 2 + b / 4)
      (by linarith) (by linarith) ?_ ?_
    · rw [planeX_high h]
      ring
    · rw [planeY_mid h h']
      ring
  | 3 =>
    have h : 1 / 2 ≤ 3 / 4 + b / 8 := by linarith
    have h' : 3 / 4 ≤ 3 / 4 + b / 8 := by linarith
    have h1 : 3 / 4 + b / 8 ≤ 1 := by linarith
    refine time_aux (x₁ := 1 / 4) (x₂ := 1 / 2) (y₁ := 1 / 8) (y₂ := 1 / 4) rfl rfl
      (3 / 4 + b / 8) (by linarith) h1 ?_ ?_
    · rw [planeX_high h]
      ring
    · rw [planeY_high h' h1]
      ring
  | 4 =>
    have h : 1 / 2 ≤ 7 / 8 + b / 8 := by linarith
    have h' : 3 / 4 ≤ 7 / 8 + b / 8 := by linarith
    have h1 : 7 / 8 + b / 8 ≤ 1 := by linarith
    refine time_aux (x₁ := 1 / 8) (x₂ := 1 / 4) (y₁ := 0) (y₂ := 0) rfl rfl
      (7 / 8 + b / 8) (by linarith) h1 ?_ ?_
    · rw [planeX_high h]
      ring
    · rw [planeY_high h' h1]
      ring

theorem arm_subset_range [DecidableEq S] (e : Arm S) :
    arm e ⊆ Set.range (wedgeEmb (S := S)) := by
  obtain _ | ⟨s, i⟩ := e
  · rintro _ rfl
    exact ⟨Wedge.pt S, wedgeEmb_pt⟩
  · rintro _ ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    obtain ⟨t, h0, h1, ht⟩ := exists_time i ha hb hab
    refine ⟨Wedge.loop s ⟨t, h0, h1⟩, ?_⟩
    rw [wedgeEmb_loop, triLoop_apply]
    exact congrArg (fun v ↦ (Pi.single s v : S → ℝ × ℝ)) ht

/-- Every point of the wedge lies in one of the segments. -/
theorem exists_mem_arm [DecidableEq S] (w : Wedge S) : ∃ e : Arm S, wedgeEmb w ∈ arm e := by
  rcases wedge_cases w with rfl | ⟨s, t, rfl, -, -⟩
  · exact ⟨none, wedgeEmb_pt⟩
  · obtain ⟨𝒞, -, -, hcov, harm⟩ := splits_triLoop s
    obtain ⟨C, hCm, h1, h2⟩ := hcov t
    rw [wedgeEmb_loop]
    exact ⟨C.2.2, harm C hCm t h1 h2⟩

/-! ## The thick segments -/

theorem isClosed_flat [DecidableEq S] [Fintype R] (e : Arm S) : IsClosed (flat (R := R) e) := by
  have hk : ∀ r, Continuous fun z : Ambient S R ↦ z.2 r := fun r ↦
    (continuous_apply r).comp continuous_snd
  have hh : ∀ r, Continuous fun z : Ambient S R ↦ (z.2 r).1 := fun r ↦ continuous_fst.comp (hk r)
  have hn : ∀ r, Continuous fun z : Ambient S R ↦ ‖(z.2 r).2‖ := fun r ↦
    continuous_norm.comp (continuous_snd.comp (hk r))
  have hs : Continuous fun z : Ambient S R ↦ ∑ r, (z.2 r).1 :=
    continuous_finsetSum _ fun r _ ↦ hh r
  have hm : Continuous fun z : Ambient S R ↦ max (1 - ∑ r, (z.2 r).1) (1 / 2) :=
    (continuous_const.sub hs).max continuous_const
  have hq : Continuous fun z : Ambient S R ↦ (max (1 - ∑ r, (z.2 r).1) (1 / 2))⁻¹ • z.1 :=
    (hm.inv₀ fun _ ↦ (lt_max_of_lt_right (by norm_num)).ne').smul continuous_fst
  -- the height is at most `1 / 4`, so we may divide by `1 - height`
  have h : flat (R := R) e = (⋂ r, {z : Ambient S R | ‖(z.2 r).2‖ ≤ (z.2 r).1}) ∩
      ({z : Ambient S R | ∑ r, (z.2 r).1 ≤ 1 / 4} ∩
        (fun z : Ambient S R ↦ (max (1 - ∑ r, (z.2 r).1) (1 / 2))⁻¹ • z.1) ⁻¹' arm e) := by
    ext z
    have key : ∑ r, (z.2 r).1 ≤ 1 / 4 → ((∃ x ∈ arm e, z.1 = (1 - ∑ r, (z.2 r).1) • x) ↔
        (max (1 - ∑ r, (z.2 r).1) (1 / 2))⁻¹ • z.1 ∈ arm e) := by
      intro hz
      have h1 : max (1 - ∑ r, (z.2 r).1) (1 / 2) = 1 - ∑ r, (z.2 r).1 :=
        max_eq_left (by linarith)
      have h2 : 0 < 1 - ∑ r, (z.2 r).1 := by linarith
      rw [h1]
      constructor
      · rintro ⟨x, hx, hz1⟩
        rw [hz1, inv_smul_smul₀ h2.ne']
        exact hx
      · intro hx
        exact ⟨_, hx, (smul_inv_smul₀ h2.ne' z.1).symm⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Set.mem_iInter.mpr h1, h2, (key h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Set.mem_iInter.mp h1, h2, (key h2).mpr h3⟩
  rw [h]
  exact (isClosed_iInter fun r ↦ isClosed_le (hn r) (hh r)).inter
    ((isClosed_le hs continuous_const).inter ((isCompact_arm e).isClosed.preimage hq))

/-- In a convex set a sum with nonnegative coefficients is a multiple of a point of the set. -/
theorem exists_smul_eq {A : Set (S → ℝ × ℝ)} (hA : Convex ℝ A) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 < c) (h : a + b = c) {x y : S → ℝ × ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ v ∈ A, a • x + b • y = c • v := by
  have h1 : c * (a / c) = a := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have h2 : c * (b / c) = b := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have h3 : a / c + b / c = 1 := by rw [← add_div, h, div_self hc.ne']
  refine ⟨(a / c) • x + (b / c) • y,
    hA hx hy (div_nonneg ha hc.le) (div_nonneg hb hc.le) h3, ?_⟩
  rw [smul_add, smul_smul, smul_smul, h1, h2]

theorem convex_flat [DecidableEq S] [Fintype R] (e : Arm S) : Convex ℝ (flat (R := R) e) := by
  rintro z ⟨hz1, hz2, x, hx, hz3⟩ w ⟨hw1, hw2, y, hy, hw3⟩ α β hα hβ hαβ
  have h1 : ∀ r, ((α • z + β • w).2 r).1 = α * (z.2 r).1 + β * (w.2 r).1 := fun _ ↦ rfl
  have hsum : ∑ r, ((α • z + β • w).2 r).1 = α * ∑ r, (z.2 r).1 + β * ∑ r, (w.2 r).1 := by
    calc ∑ r, ((α • z + β • w).2 r).1 = ∑ r, (α * (z.2 r).1 + β * (w.2 r).1) :=
          Finset.sum_congr rfl fun r _ ↦ h1 r
      _ = α * ∑ r, (z.2 r).1 + β * ∑ r, (w.2 r).1 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hle : α * ∑ r, (z.2 r).1 + β * ∑ r, (w.2 r).1 ≤ 1 / 4 := by
    calc α * ∑ r, (z.2 r).1 + β * ∑ r, (w.2 r).1 ≤ α * (1 / 4) + β * (1 / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hz2 hα) (mul_le_mul_of_nonneg_left hw2 hβ)
      _ = 1 / 4 := by rw [← add_mul, hαβ, one_mul]
  refine ⟨fun r ↦ ?_, ?_, ?_⟩
  · change ‖α • (z.2 r).2 + β • (w.2 r).2‖ ≤ α * (z.2 r).1 + β * (w.2 r).1
    calc ‖α • (z.2 r).2 + β • (w.2 r).2‖ ≤ ‖α • (z.2 r).2‖ + ‖β • (w.2 r).2‖ := norm_add_le _ _
      _ = α * ‖(z.2 r).2‖ + β * ‖(w.2 r).2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ ≤ α * (z.2 r).1 + β * (w.2 r).1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hz1 r) hα) (mul_le_mul_of_nonneg_left (hw1 r) hβ)
  · exact hsum.le.trans hle
  · obtain ⟨v, hv, hvc⟩ := exists_smul_eq (convex_arm e)
      (a := α * (1 - ∑ r, (z.2 r).1)) (b := β * (1 - ∑ r, (w.2 r).1))
      (c := 1 - (α * ∑ r, (z.2 r).1 + β * ∑ r, (w.2 r).1))
      (mul_nonneg hα (by linarith)) (mul_nonneg hβ (by linarith)) (by linarith)
      (by linear_combination hαβ) hx hy
    refine ⟨v, hv, ?_⟩
    change α • z.1 + β • w.1 = (1 - ∑ r, ((α • z + β • w).2 r).1) • v
    rw [hsum, ← hvc, hz3, hw3, smul_smul, smul_smul]

theorem mem_flat_of_mem_arm [DecidableEq S] [Fintype R] {e : Arm S} {x : S → ℝ × ℝ}
    (hx : x ∈ arm e) : ((x, 0) : Ambient S R) ∈ flat e := by
  have h0 : ∑ _r : R, (0 : ℝ) = 0 := Finset.sum_const_zero
  refine ⟨fun _ ↦ ?_, ?_, x, hx, ?_⟩
  · change ‖(0 : ℝ × ℝ)‖ ≤ (0 : ℝ)
    exact (norm_zero : ‖(0 : ℝ × ℝ)‖ = 0).le
  · change ∑ _r : R, (0 : ℝ) ≤ 1 / 4
    rw [h0]
    norm_num
  · change x = (1 - ∑ _r : R, (0 : ℝ)) • x
    rw [h0, sub_zero, one_smul]

theorem join_height [DecidableEq R] (r : R) (s : ℝ) (x : S → ℝ × ℝ) (p : ℝ × ℝ) :
    ((join r s x p).2 r).1 = 1 - s :=
  congrArg Prod.fst (single_same r (1 - s, (1 - s) • p))

/-- The end of the join near the wedge lies in the thick segment. -/
theorem join_mem_flat [DecidableEq S] [DecidableEq R] [Fintype R] (r : R) {e : Arm S} {s : ℝ}
    {x : S → ℝ × ℝ} {p : ℝ × ℝ} (h0 : 3 / 4 ≤ s) (h1 : s ≤ 1) (hx : x ∈ arm e) (hp : ‖p‖ ≤ 1) :
    join r s x p ∈ flat e := by
  have hsum : ∑ r', ((join r s x p).2 r').1 = 1 - s := by
    rw [Finset.sum_eq_single r]
    · exact join_height r s x p
    · intro r' _ hr'
      exact congrArg Prod.fst (single_ne hr' (1 - s, (1 - s) • p))
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have h2 : (join r s x p).2 r = (1 - s, (1 - s) • p) := single_same r _
  have h3 : ∀ r', r' ≠ r → (join r s x p).2 r' = 0 := fun r' hr ↦ single_ne hr _
  have h4 : (join r s x p).1 = s • x := rfl
  have h5 : 0 ≤ 1 - s := sub_nonneg.mpr h1
  refine ⟨fun r' ↦ ?_, ?_, x, hx, ?_⟩
  · by_cases hr : r' = r
    · rw [hr, h2]
      change ‖(1 - s) • p‖ ≤ 1 - s
      rw [norm_smul, Real.norm_of_nonneg h5]
      exact mul_le_of_le_one_right h5 hp
    · rw [h3 r' hr]
      change ‖(0 : ℝ × ℝ)‖ ≤ (0 : ℝ)
      exact (norm_zero : ‖(0 : ℝ × ℝ)‖ = 0).le
  · rw [hsum]
    linarith
  · rw [hsum, sub_sub_cancel, h4]

/-! ## The joins -/

/-- The full join of a boundary piece with its segment. -/
def full [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)} (q : Sides rel) (k : q.K) :
    Set (Ambient S R) :=
  convexJoin ℝ (edge R (arm (q.target k))) (plate S (q.place k) (Set.Icc (q.lo k) (q.hi k)))

theorem mem_full [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)} {q : Sides rel}
    {k : q.K} {z : Ambient S R} : z ∈ full q k ↔ ∃ s x p, 0 ≤ s ∧ s ≤ 1 ∧ x ∈ arm (q.target k) ∧
      p ∈ Set.Icc (q.lo k) (q.hi k) ∧ z = join (q.place k) s x p :=
  mem_convexJoin_plate

theorem isCompact_full [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)}
    (q : Sides rel) (k : q.K) : IsCompact (full q k) := by
  have h : IsCompact (Set.Icc (q.lo k) (q.hi k)) := by
    rw [Set.Icc_prod_eq]
    exact isCompact_Icc.prod isCompact_Icc
  -- the full join is the image of a compact set under `join`
  have h1 : Continuous fun t : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ t.1 • t.2.1 :=
    continuous_fst.smul (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun t : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ 1 - t.1 :=
    continuous_const.sub continuous_fst
  have h3 : Continuous fun t : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ (1 - t.1, (1 - t.1) • t.2.2) :=
    h2.prodMk (h2.smul (continuous_snd.comp continuous_snd))
  have h4 : Continuous fun t : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ join (q.place k) t.1 t.2.1 t.2.2 :=
    h1.prodMk ((continuous_single (A := fun _ : R ↦ ℝ × (ℝ × ℝ)) (q.place k)).comp h3)
  have h5 : full q k = (fun t : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ join (q.place k) t.1 t.2.1 t.2.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ arm (q.target k) ×ˢ Set.Icc (q.lo k) (q.hi k)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, x, p, hs0, hs1, hx, hp, rfl⟩ := mem_full.mp hz
      exact ⟨(s, x, p), ⟨⟨hs0, hs1⟩, hx, hp⟩, rfl⟩
    · rintro ⟨⟨s, x, p⟩, ⟨⟨hs0, hs1⟩, hx, hp⟩, rfl⟩
      exact mem_full.mpr ⟨s, x, p, hs0, hs1, hx, hp, rfl⟩
  rw [h5]
  exact (isCompact_Icc.prod ((isCompact_arm (q.target k)).prod h)).image h4

theorem convex_full [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)}
    (q : Sides rel) (k : q.K) : Convex ℝ (full q k) := by
  have h : Convex ℝ (Set.Icc (q.lo k) (q.hi k)) := by
    rw [Set.Icc_prod_eq]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  exact ((convex_arm (q.target k)).prod (convex_singleton _)).convexJoin
    (convex_plate (q.place k) h)

/-- The part of the full join that belongs to the disc is cut off by a half space. -/
theorem inner_eq [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)} (q : Sides rel)
    (k : q.K) :
    inner q k = full q k ∩ {z : Ambient S R | 1 / 4 ≤ (z.2 (q.place k)).1} := by
  ext z
  constructor
  · rintro ⟨s, x, p, h0, h1, hx, hp, rfl⟩
    have h2 : 1 / 4 ≤ ((join (q.place k) s x p).2 (q.place k)).1 := by
      rw [join_height]
      linarith
    exact ⟨mem_full.mpr ⟨s, x, p, h0, by linarith, hx, hp, rfl⟩, h2⟩
  · rintro ⟨h, h2⟩
    obtain ⟨s, x, p, h0, -, hx, hp, rfl⟩ := mem_full.mp h
    have h3 : 1 / 4 ≤ ((join (q.place k) s x p).2 (q.place k)).1 := h2
    rw [join_height] at h3
    exact ⟨s, x, p, h0, by linarith, hx, hp, rfl⟩

theorem isClosed_inner [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)}
    (q : Sides rel) (k : q.K) : IsClosed (inner q k) := by
  have h : Continuous fun z : Ambient S R ↦ (z.2 (q.place k)).1 :=
    continuous_fst.comp ((continuous_apply (q.place k)).comp continuous_snd)
  rw [inner_eq]
  exact (isCompact_full q k).isClosed.inter (isClosed_le continuous_const h)

theorem convex_inner [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)}
    (q : Sides rel) (k : q.K) : Convex ℝ (inner q k) := by
  have h : Convex ℝ {z : Ambient S R | 1 / 4 ≤ (z.2 (q.place k)).1} := by
    intro z hz w hw α β hα hβ hαβ
    have hz' : 1 / 4 ≤ (z.2 (q.place k)).1 := hz
    have hw' : 1 / 4 ≤ (w.2 (q.place k)).1 := hw
    change 1 / 4 ≤ α * (z.2 (q.place k)).1 + β * (w.2 (q.place k)).1
    calc (1 / 4 : ℝ) = α * (1 / 4) + β * (1 / 4) := by rw [← add_mul, hαβ, one_mul]
      _ ≤ α * (z.2 (q.place k)).1 + β * (w.2 (q.place k)).1 :=
          add_le_add (mul_le_mul_of_nonneg_left hz' hα) (mul_le_mul_of_nonneg_left hw' hβ)
  rw [inner_eq]
  exact (convex_full q k).inter h

/-- The full join lies in the union of the pieces. -/
theorem join_mem_pieces [DecidableEq S] [DecidableEq R] [Fintype R] {rel : R → List (S × Bool)}
    (q : Sides rel) (k : q.K) {s : ℝ} {x : S → ℝ × ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hx : x ∈ arm (q.target k)) (hp : p ∈ Set.Icc (q.lo k) (q.hi k)) :
    join (q.place k) s x p ∈ ⋃ j, piece q j := by
  rw [Set.mem_iUnion]
  rcases le_total s (3 / 4) with h | h
  · exact ⟨Sum.inr (Sum.inl k), s, x, p, h0, h, hx, hp, rfl⟩
  · exact ⟨Sum.inl (q.target k), join_mem_flat (q.place k) h h1 hx (q.norm_eq k p hp).le⟩

/-! ## The embedding and the retraction -/

theorem emb_mem_pieces [DecidableEq S] [DecidableEq R] [Fintype R] {rel : R → List (S × Bool)}
    (q : Sides rel) (P : PC rel) : emb rel P ∈ ⋃ j, piece q j := by
  rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩
  · rw [emb_skel, Set.mem_iUnion]
    obtain ⟨e, he⟩ := exists_mem_arm w
    exact ⟨Sum.inl e, mem_flat_of_mem_arm he⟩
  · have h1 := half_le_rad (sq u t)
    have h2 := rad_le_one hv.le
    have hg := good_rad (sq u t)
    have hs0 : 0 ≤ 2 * rad (sq u t) - 1 := by linarith
    have hs1 : 2 * rad (sq u t) - 1 ≤ 1 := by linarith
    rw [emb_disc, discPt]
    generalize (rad (sq u t))⁻¹ • sq u t = p at hg ⊢
    generalize 2 * rad (sq u t) - 1 = s at hg hs0 hs1 ⊢
    rcases hg with ⟨h3, hp⟩ | hp
    · have h4 : ((0, Pi.single r (1, p)) : Ambient S R) ∈ plate S r (Metric.closedBall 0 1) :=
        ⟨rfl, (1, p), ⟨rfl, mem_closedBall_zero_iff.mpr hp⟩, rfl⟩
      rw [h3, join_zero, Set.mem_iUnion]
      exact ⟨Sum.inr (Sum.inr r), h4⟩
    · obtain ⟨k, rfl, hk⟩ := q.cover r p hp
      exact join_mem_pieces q k hs0 hs1 (q.bdry_mem k p hk) hk

/-- On a thick segment the retraction goes to the segment. -/
theorem retr_flat [DecidableEq S] [Fintype R] (rel : R → List (S × Bool)) {e : Arm S}
    {z : Ambient S R} (hz : z ∈ flat e) : ∃ x ∈ arm e, retr rel z = (x, 0) := by
  obtain ⟨y, k⟩ := z
  obtain ⟨h1, h2, x, hx, h3⟩ := hz
  have h1' : ∀ r, ‖(k r).2‖ ≤ (k r).1 := h1
  have h2' : ∑ r, (k r).1 ≤ 1 / 4 := h2
  have h3' : y = (1 - ∑ r, (k r).1) • x := h3
  have h0 : ∀ r, 0 ≤ (k r).1 := fun r ↦ (norm_nonneg _).trans (h1' r)
  have hle : ∀ r, (k r).1 ≤ 1 / 4 := fun r ↦
    (Finset.single_le_sum (f := fun r ↦ (k r).1) (fun r _ ↦ h0 r) (Finset.mem_univ r)).trans h2'
  have hc : ∀ r, cut (k r).1 = 0 := fun r ↦ cut_low (hle r)
  have hm : ∀ r, max 0 (2 * (k r).1 - 1) = 0 := fun r ↦ max_eq_left (by linarith [hle r])
  have hq : max (1 - ∑ r, (k r).1) (1 / 2) = 1 - ∑ r, (k r).1 := max_eq_left (by linarith)
  have hpos : 0 < 1 - ∑ r, (k r).1 := by linarith
  have hs1 : ∑ r, cut (k r).1 = 0 := Finset.sum_eq_zero fun r _ ↦ hc r
  have hs2 : ∑ r, (min 1 (2 - 2 * (k r).1) * cut (k r).1) • bdry rel r (dirPt (k r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hc r, mul_zero, zero_smul]
  refine ⟨x, hx, ?_⟩
  rw [retr_apply]
  refine Prod.ext ?_ (funext fun r ↦ Prod.ext (hm r) ?_)
  · change ((1 - ∑ r, cut (k r).1) / max (1 - ∑ r, (k r).1) (1 / 2)) • y +
      ∑ r, (min 1 (2 - 2 * (k r).1) * cut (k r).1) • bdry rel r (dirPt (k r)) = x
    rw [hs1, hs2, hq, h3', add_zero, sub_zero, smul_smul, div_mul_cancel₀ _ hpos.ne', one_smul]
  · change max 0 (2 * (k r).1 - 1) • dirPt (k r) = 0
    rw [hm r, zero_smul]

theorem mem_range_of_mem_arm [DecidableEq S] [DecidableEq R] (rel : R → List (S × Bool))
    {e : Arm S} {x : S → ℝ × ℝ} (hx : x ∈ arm e) :
    ((x, 0) : Ambient S R) ∈ Set.range (emb rel) := by
  obtain ⟨w, rfl⟩ := arm_subset_range e hx
  exact ⟨PC.skel rel w, emb_skel rel w⟩

/-- A point of a piece is moved into the image of the complex, on a line inside the union. -/
theorem retr_mem [DecidableEq S] [DecidableEq R] [Fintype R] {rel : R → List (S × Bool)}
    (q : Sides rel) (j : Name q) {z : Ambient S R} (hz : z ∈ piece q j) :
    retr rel z ∈ Set.range (emb rel) ∧
      ∀ τ : I, (1 - (τ : ℝ)) • z + (τ : ℝ) • retr rel z ∈ ⋃ j, piece q j := by
  obtain e | k | r := j
  · have hz' : z ∈ flat e := hz
    obtain ⟨x, hx, hr⟩ := retr_flat rel hz'
    rw [hr]
    exact ⟨mem_range_of_mem_arm rel hx, fun τ ↦ Set.mem_iUnion.mpr
      ⟨Sum.inl e, segment_mem_of_convex (convex_flat e) hz' (mem_flat_of_mem_arm hx) τ⟩⟩
  · obtain ⟨s, x, p, h0, h1, hx, hp, rfl⟩ := hz
    have hb := q.bdry_mem k p hp
    have hz' : join (q.place k) s x p ∈ full q k :=
      mem_full.mpr ⟨s, x, p, h0, by linarith, hx, hp, rfl⟩
    have hsub : ∀ z ∈ full q k, z ∈ ⋃ j, piece q j := by
      intro z hz
      obtain ⟨s, x, p, h0, h1, hx, hp, rfl⟩ := mem_full.mp hz
      exact join_mem_pieces q k h0 h1 hx hp
    have key : retr rel (join (q.place k) s x p) ∈ full q k ∧
        retr rel (join (q.place k) s x p) ∈ Set.range (emb rel) := by
      rcases le_total s (1 / 2) with hs | hs
      · rw [retr_join_low rel (q.place k) hs]
        exact ⟨mem_full.mpr ⟨2 * s, _, p, by linarith, by linarith, hb, hp, rfl⟩,
          join_mem_range rel (q.place k) (by linarith) (by linarith) (Or.inr (q.norm_eq k p hp))⟩
      · obtain ⟨τ, hτ⟩ := retr_join_high rel (q.place k) hs x p
        have hy := segment_mem_of_convex (convex_arm (q.target k)) hx hb τ
        rw [hτ]
        exact ⟨mem_full.mpr ⟨1, _, p, zero_le_one, le_rfl, hy, hp,
          (join_one (q.place k) _ p).symm⟩, mem_range_of_mem_arm rel hy⟩
    exact ⟨key.2, fun τ ↦ hsub _ (segment_mem_of_convex (convex_full q k) hz' key.1 τ)⟩
  · have hz' : z ∈ plate S r (Metric.closedBall 0 1) := hz
    have key : retr rel z = z ∧ z ∈ Set.range (emb rel) := by
      obtain ⟨x, k⟩ := z
      obtain ⟨hx, ⟨a, p⟩, ⟨ha, hp⟩, hk⟩ := hz'
      have hx' : x = 0 := hx
      have ha' : a = 1 := ha
      have hk' : (Pi.single r (a, p) : R → ℝ × (ℝ × ℝ)) = k := hk
      have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
      have h1 : retr rel (join r 0 (bdry rel r p) p) = join r 0 (bdry rel r p) p := by
        rw [retr_join_low rel r (s := 0) (by norm_num), mul_zero]
      rw [hx', ← hk', ha', ← join_zero r (bdry rel r p) p]
      exact ⟨h1, join_mem_range rel r le_rfl zero_le_one (Or.inl ⟨rfl, hp'⟩)⟩
    rw [key.1]
    exact ⟨key.2, fun τ ↦ Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr r),
      segment_mem_of_convex (convex_plate r (convex_closedBall 0 1)) hz' hz' τ⟩⟩

/-- From a point of the image the line to its image under the retraction stays in the image. -/
theorem emb_stay [DecidableEq S] [DecidableEq R] [Fintype R] (rel : R → List (S × Bool))
    (P : PC rel) (τ : I) :
    (1 - (τ : ℝ)) • emb rel P + (τ : ℝ) • retr rel (emb rel P) ∈ Set.range (emb rel) := by
  have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
  have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
  rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩
  · rw [emb_skel, retr_wedge, ← add_smul, sub_add_cancel, one_smul]
    exact ⟨PC.skel rel w, rfl⟩
  · have h1 := half_le_rad (sq u t)
    have h2 := rad_le_one hv.le
    have hg := good_rad (sq u t)
    have hs0 : 0 ≤ 2 * rad (sq u t) - 1 := by linarith
    have hs1 : 2 * rad (sq u t) - 1 ≤ 1 := by linarith
    rw [emb_disc, discPt]
    generalize (rad (sq u t))⁻¹ • sq u t = p at hg ⊢
    generalize 2 * rad (sq u t) - 1 = s at hg hs0 hs1 ⊢
    rcases le_total s (1 / 2) with hs | hs
    · rw [retr_join_low rel r hs, join_segment]
      have h3 : (1 - (τ : ℝ)) * s + τ * (2 * s) = (1 + τ) * s := by ring
      rw [h3]
      refine join_mem_range rel r (mul_nonneg (by linarith) hs0) ?_ ?_
      · calc (1 + (τ : ℝ)) * s ≤ 2 * (1 / 2) :=
              mul_le_mul (by linarith) hs hs0 (by norm_num)
          _ = 1 := by norm_num
      · rcases hg with ⟨h4, hp⟩ | hp
        · exact Or.inl ⟨by rw [h4, mul_zero], hp⟩
        · exact Or.inr hp
    · have hp : ‖p‖ = 1 := by
        rcases hg with ⟨h4, -⟩ | hp
        · linarith
        · exact hp
      obtain ⟨c, hc⟩ := retr_join_high rel r hs (bdry rel r p) p
      have h3 : (1 - (c : ℝ)) • bdry rel r p + (c : ℝ) • bdry rel r p = bdry rel r p := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [hc, h3, ← join_one r (bdry rel r p) p, join_segment]
      refine join_mem_range rel r ?_ ?_ (Or.inr hp)
      · exact add_nonneg (mul_nonneg hτ1 hs0) (mul_nonneg hτ0 zero_le_one)
      · have h4 : (1 - (τ : ℝ)) * s ≤ (1 - (τ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hs1 hτ1
        linarith

end PiecesOfComplex

open PiecesOfComplex

/-! ## The results -/

/-- The boundaries of the squares can be cut into finitely many boxes, so that the boundary word
maps each box into one piece of the wedge. -/
theorem exists_sides [DecidableEq S] [Finite R] (rel : R → List (S × Bool)) :
    Nonempty (Sides rel) := by
  choose 𝒮 hfin hbox hcov using exists_boxes rel
  have hS : ∀ r, Finite (𝒮 r) := fun r ↦ (hfin r).to_subtype
  exact ⟨{
    K := Σ r, 𝒮 r
    fintypeK := Fintype.ofFinite _
    place := fun k ↦ k.1
    target := fun k ↦ k.2.1.2.2
    lo := fun k ↦ k.2.1.1
    hi := fun k ↦ k.2.1.2.1
    le := fun k ↦ (hbox k.1 k.2.1 k.2.2).le
    norm_eq := fun k ↦ (hbox k.1 k.2.1 k.2.2).norm_eq
    bdry_mem := fun k ↦ (hbox k.1 k.2.1 k.2.2).bdry_mem
    cover := fun r p hp ↦ by
      obtain ⟨q, hq, hpq⟩ := hcov r p hp
      exact ⟨⟨r, q, hq⟩, rfl, hpq⟩ }⟩

theorem isClosed_piece [DecidableEq S] [DecidableEq R] [Fintype R] {rel : R → List (S × Bool)}
    (q : Sides rel) (j : Name q) : IsClosed (piece q j) := by
  obtain e | k | r := j
  · exact isClosed_flat e
  · exact isClosed_inner q k
  · exact (isCompact_plate r (isCompact_closedBall 0 1)).isClosed

theorem convex_piece [DecidableEq S] [DecidableEq R] [Fintype R] {rel : R → List (S × Bool)}
    (q : Sides rel) (j : Name q) : Convex ℝ (piece q j) := by
  obtain e | k | r := j
  · exact convex_flat e
  · exact convex_inner q k
  · exact convex_plate r (convex_closedBall 0 1)

/-- **The complex of a finite presentation is homotopy equivalent to the union of the pieces.** -/
theorem nonempty_homotopyEquiv [DecidableEq S] [DecidableEq R] [Fintype S] [Fintype R]
    {rel : R → List (S × Bool)} (q : Sides rel) :
    Nonempty (PC rel ≃ₕ (⋃ j, piece q j : Set (Ambient S R))) := by
  refine nonempty_homotopyEquiv_of_retract (A := ⋃ j, piece q j) (emb rel) (emb_injective rel)
    (emb_mem_pieces q) (retr rel) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (emb_stay rel)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    exact (retr_mem q j hj).1
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    exact (retr_mem q j hj).2

end DegreeOneSelfMap.Construction.Cells
