/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Strip
public import ColdIsingBox.Stepped.Chain

/-!
# The decorations of a word (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s T Y : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ rm : ℕ} {R : Finset (Cell 2)}
  {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ}

section
variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

theorem chain_front (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → ∀ x, tm s x ≤ T →
      chain T Y a l x = a x := by
  induction l with
  | nil => intro T Y σ a _ x _; rfl
  | cons B l ih =>
    intro T Y σ a h x hx
    obtain ⟨σ', f⟩ := front_attach room load big h B
    have J := junction_attach room load h B
    change chain _ _ (attach T Y a B) l x = _
    rw [ih _ _ _ _ f x (by omega)]
    exact J.glue_left hx

theorem chain_clear (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → ∀ k ≤ T,
      (Clear r N₀ s (chain T Y a l) ∅ k ↔ Clear r N₀ s a ∅ k) := by
  induction l with
  | nil => intro T Y σ a _ k _; rfl
  | cons B l ih =>
    intro T Y σ a h k hk
    obtain ⟨σ', f⟩ := front_attach room load big h B
    have J := junction_attach room load h B
    change Clear r N₀ s (chain _ _ (attach T Y a B) l) ∅ k ↔ _
    rw [ih _ _ _ _ f k (by omega)]
    exact J.clear_iff_left hk

/-- The first block of a word, moved to its place, agrees with the word between its ends. -/
theorem same_chain (B : Block r N₀ s) (l : List (Block r N₀ s))
    (h : Front r N₀ s T Y σ a) :
    Same r N₀ s T (T + B.n) (chain T Y a (B :: l)) ((tr (place T Y B.u)).map B.b) := by
  obtain ⟨e1, e2⟩ := place_spec h.at_time.1 B.at_start.1
  obtain ⟨σ', f⟩ := front_attach room load big h B
  have J := junction_attach room load h B
  have n0 : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have s0 := clear_tr (w := place T Y B.u) B.clear_start
  have s1 := clear_tr (w := place T Y B.u) B.clear_end
  rw [e1, zero_add] at s0
  rw [e1, add_comm] at s1
  refine ⟨room, fun x x0 x1 ↦ ?_, ?_, ?_, s0, s1⟩
  · change chain _ _ (attach T Y a B) l x = _
    rw [chain_front room load big l _ _ _ _ f x x1]
    exact J.glue_right x0
  · exact (chain_clear room load big l _ _ _ _ f T (by omega)).2 J.clear_junction
  · exact (chain_clear room load big l _ _ _ _ f _ le_rfl).2
      ((J.clear_iff_right (by omega)).2 s1)

end

/-- The environments move with the field. -/
theorem Envs.shift {b : Cell 2 → Col} (h : Envs Q₀ H L M b R) (ne : R.Nonempty) (w : Cell 2) :
    Envs Q₀ H L M ((tr w).map b) (R.image fun x ↦ x + w) := by
  obtain ⟨w', hw'⟩ : ∃ w' : Cell 2, ∀ x, mirrorCell (x + w) = mirrorCell x + w' := by
    refine ⟨fun i ↦ -w i.rev, fun x ↦ funext fun i ↦ ?_⟩
    rw [Pi.add_apply, mirrorCell_apply, mirrorCell_apply, Pi.add_apply]
    ring
  have set : (R.image fun x ↦ x + w).image mirrorCell =
      (R.image mirrorCell).image fun x ↦ x + w' := by
    rw [image_image, image_image]
    exact image_congr fun x _ ↦ hw' x
  have one : (fun x ↦ (tr w).map b (x + pin Q₀ (R.image fun x ↦ x + w))) =
      fun x ↦ b (x + pin Q₀ R) := by
    funext x
    rw [tr_apply, pin_shift (Q₀ := Q₀) ne, ← add_assoc, add_sub_cancel_right]
  have two : (fun x ↦ mir.map ((tr w).map b)
        (x + pin Q₀ ((R.image fun x ↦ x + w).image mirrorCell))) =
      fun x ↦ mir.map b (x + pin Q₀ (R.image mirrorCell)) := by
    funext x
    rw [set, pin_shift (Q₀ := Q₀) (ne.image _), ← add_assoc, mir_apply, mir_apply, tr_apply]
    refine congrArg (fun y ↦ mirrorCol 1 (b y)) ?_
    have e := hw' (mirrorCell (x + pin Q₀ (R.image mirrorCell)))
    rw [mirrorCell_mirrorCell] at e
    rw [← e, mirrorCell_mirrorCell, add_sub_cancel_right]
  unfold Envs
  rw [one, two]
  exact h

/-- The decorations of the blocks of a word, moved to their places. -/
noncomputable def wordSet : ℤ → ℤ → List (Block r N₀ s × Finset (Finset (Cell 2))) →
    Finset (Finset (Cell 2))
  | _, _, [] => ∅
  | T, Y, p :: l => p.2.image (fun R ↦ R.image fun x ↦ x + place T Y p.1.u) ∪
      wordSet (T + p.1.n) (Y - p.1.u + p.1.v) l

/-- The sets of a decorated block are nonempty, small and inside. -/
def Fine (p : Block r N₀ s × Finset (Finset (Cell 2))) : Prop :=
  ∀ R ∈ p.2, R.Nonempty ∧ R.card ≤ N₀ ∧ ∀ y ∈ R, (r : ℤ) < tm s y ∧ tm s y < p.1.n - r

section
variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

theorem tm_wordSet (l : List (Block r N₀ s × Finset (Finset (Cell 2)))) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → (∀ p ∈ l, Fine p) →
      ∀ R ∈ wordSet T Y l, R.Nonempty ∧ ∀ y ∈ R, T + r < tm s y := by
  induction l with
  | nil =>
    intro T Y σ a _ _ R hR
    exact absurd hR (notMem_empty R)
  | cons p l ih =>
    intro T Y σ a h fine R hR
    obtain ⟨e1, -⟩ := place_spec h.at_time.1 p.1.at_start.1
    obtain ⟨σ', f⟩ := front_attach room load big h p.1
    have n0 : (0 : ℤ) ≤ p.1.n := Nat.cast_nonneg _
    change R ∈ (p.2.image fun R ↦ R.image fun x ↦ x + place T Y p.1.u) ∪
      wordSet (T + p.1.n) (Y - p.1.u + p.1.v) l at hR
    rcases mem_union.1 hR with m | m
    · obtain ⟨R₀, m₀, rfl⟩ := mem_image.1 m
      obtain ⟨ne, -, ins⟩ := fine p (List.mem_cons_self) R₀ m₀
      refine ⟨ne.image _, fun y hy ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      have := (ins z hz).1
      have t : tm s (z + place T Y p.1.u) = tm s z + T := by
        unfold tm
        simp only [Pi.add_apply]
        omega
      omega
    · obtain ⟨ne, q⟩ := ih _ _ _ _ f (fun q hq ↦ fine q (List.mem_cons_of_mem _ hq)) R m
      exact ⟨ne, fun y hy ↦ by have := q y hy; omega⟩

/-- **The decorations of a word factor over its blocks**, for any function of the weights. -/
theorem prod_wordSet (wide : 2 * rm + 8 ≤ r) (φ : ℝ → ℝ)
    (l : List (Block r N₀ s × Finset (Finset (Cell 2)))) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → (∀ p ∈ l, Fine p) →
      (∀ p ∈ l, ∀ R ∈ p.2, Envs Q₀ H L M p.1.b R) →
      (∀ R ∈ wordSet T Y l, Envs Q₀ H L M (chain T Y a (l.map Prod.fst)) R) →
      ∏ R ∈ wordSet T Y l, φ (qF Q₀ H L M rm N₀ β c (chain T Y a (l.map Prod.fst)) R) =
        (l.map fun p ↦ ∏ R ∈ p.2, φ (p.1.qR Q₀ H L M rm β c R)).prod := by
  induction l with
  | nil =>
    intro T Y σ a _ _ _ _
    simp [wordSet]
  | cons p l ih =>
    intro T Y σ a h fine eb ea
    obtain ⟨e1, -⟩ := place_spec h.at_time.1 p.1.at_start.1
    obtain ⟨σ', f⟩ := front_attach room load big h p.1
    have n0 : (0 : ℤ) ≤ p.1.n := Nat.cast_nonneg _
    have fine' : ∀ q ∈ l, Fine q := fun q hq ↦ fine q (List.mem_cons_of_mem _ hq)
    have tme : ∀ z : Cell 2, tm s (z + place T Y p.1.u) = tm s z + T := by
      intro z
      unfold tm
      simp only [Pi.add_apply]
      omega
    have disj : Disjoint (p.2.image fun R ↦ R.image fun x ↦ x + place T Y p.1.u)
        (wordSet (T + p.1.n) (Y - p.1.u + p.1.v) l) := by
      rw [disjoint_left]
      intro R m m'
      obtain ⟨R₀, m₀, rfl⟩ := mem_image.1 m
      obtain ⟨-, -, ins⟩ := fine p (List.mem_cons_self) R₀ m₀
      obtain ⟨⟨y, hy⟩, q⟩ := tm_wordSet room load big l _ _ _ _ f fine' _ m'
      have := q y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      have := (ins z hz).2
      have := tme z
      omega
    have inj : Set.InjOn (fun R : Finset (Cell 2) ↦ R.image fun x ↦ x + place T Y p.1.u) p.2 :=
      (image_injective (add_left_injective _)).injOn
    have first : ∀ R ∈ p.2, qF Q₀ H L M rm N₀ β c
        (chain T Y a (p.1 :: l.map Prod.fst)) (R.image fun x ↦ x + place T Y p.1.u) =
          p.1.qR Q₀ H L M rm β c R := by
      intro R hR
      obtain ⟨ne, card, ins⟩ := fine p (List.mem_cons_self) R hR
      have same := same_chain room load big p.1 (l.map Prod.fst) h
      obtain ⟨τ, g⟩ := front_chain room load big (p.1 :: l.map Prod.fst) _ _ _ _ h
      have eA : Envs Q₀ H L M (chain T Y a (p.1 :: l.map Prod.fst))
          (R.image fun x ↦ x + place T Y p.1.u) :=
        ea _ (mem_union_left _ (mem_image_of_mem
          (fun R : Finset (Cell 2) ↦ R.image fun x ↦ x + place T Y p.1.u) hR))
      have eB := (eb p (List.mem_cons_self) R hR).shift ne (place T Y p.1.u)
      have inside : StripInside r s T (T + p.1.n) (R.image fun x ↦ x + place T Y p.1.u) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        have := ins z hz
        rw [tme]
        omega
      rw [same.qF g.toGood (p.1.good.tr _) eA eB big wide inside (card_image_le.trans card),
        qF_shift ne, p.1.qR_eq_qF]
    have unfold_ : wordSet T Y (p :: l) =
        (p.2.image fun R ↦ R.image fun x ↦ x + place T Y p.1.u) ∪
          wordSet (T + p.1.n) (Y - p.1.u + p.1.v) l := rfl
    rw [unfold_]
    rw [prod_union disj, prod_image inj, List.map_cons, List.map_cons, List.prod_cons]
    refine congrArg₂ _ (prod_congr rfl fun R hR ↦ congrArg φ (first R hR)) ?_
    exact ih _ _ _ _ f fine' (fun q hq ↦ eb q (List.mem_cons_of_mem _ hq))
      fun R hR ↦ ea R (mem_union_right _ hR)

end

end ColdIsing.Stepped
