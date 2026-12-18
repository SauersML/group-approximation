/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoSplit
public import SlowWalksOnTriangulations.Estimates

/-!
# Sums over cladograms are sums over plane trees with a marked leaf

Let `x` be a leaf of a cladogram. The branches at the path from the root to `x` are the maximal
clusters without `x`, and `len x` is the sum of the square roots of their sizes. A uniform cladogram
with `m + 1` leaves and a fixed leaf `x` looks along this path like a uniform plane tree with a uniform
leaf (`sum_len`, `sum_side`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

section Plane

/-- Cutting off the root, for a function that treats both sides alike. -/
theorem sum_leaves_succ (m : ℕ) (H : BinaryTree Unit → ℕ → ℝ)
    (K : BinaryTree Unit → BinaryTree Unit → ℕ → ℝ)
    (hl : ∀ (l r : BinaryTree Unit) (h : ℕ), h ≤ l.numNodes → H (l △ r) h = K r l h)
    (hr : ∀ (l r : BinaryTree Unit) (h : ℕ), H (l △ r) (l.numNodes + 1 + h) = K l r h) :
    ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), H t h =
      2 * ∑ ij ∈ antidiagonal m, ∑ s ∈ trees ij.1, ∑ b ∈ trees ij.2,
        ∑ h ∈ range (ij.2 + 1), K s b h := by
  have e : ∀ ij ∈ antidiagonal m,
      ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, ∑ h ∈ range (m + 1 + 1), H (l △ r) h =
        ∑ s ∈ trees ij.2, ∑ b ∈ trees ij.1, ∑ h ∈ range (ij.1 + 1), K s b h +
          ∑ s ∈ trees ij.1, ∑ b ∈ trees ij.2, ∑ h ∈ range (ij.2 + 1), K s b h := by
    rintro ⟨i, j⟩ hij
    rw [mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have e1 : ∀ l ∈ trees i, ∀ r ∈ trees j, ∑ h ∈ range (m + 1 + 1), H (l △ r) h =
        ∑ h ∈ range (i + 1), K r l h + ∑ h ∈ range (j + 1), K l r h := by
      intro l hl' r _
      rw [BinaryTree.mem_treesOfNumNodesEq] at hl'
      rw [show m + 1 + 1 = (i + 1) + (j + 1) by omega, sum_range_add]
      congr 1
      · refine sum_congr rfl fun h hh => ?_
        rw [mem_range] at hh
        exact hl l r h (by omega)
      · refine sum_congr rfl fun h _ => ?_
        have := hr l r h
        rwa [hl'] at this
    have e2 : ∀ l ∈ trees i, ∑ r ∈ trees j, ∑ h ∈ range (m + 1 + 1), H (l △ r) h =
        ∑ r ∈ trees j, (∑ h ∈ range (i + 1), K r l h + ∑ h ∈ range (j + 1), K l r h) :=
      fun l hl' => sum_congr rfl fun r hr' => e1 l hl' r hr'
    rw [sum_congr rfl e2]
    simp only [sum_add_distrib]
    congr 1
    exact sum_comm
  have swap : ∑ ij ∈ antidiagonal m, ∑ s ∈ trees ij.2, ∑ b ∈ trees ij.1,
        ∑ h ∈ range (ij.1 + 1), K s b h =
      ∑ ij ∈ antidiagonal m, ∑ s ∈ trees ij.1, ∑ b ∈ trees ij.2,
        ∑ h ∈ range (ij.2 + 1), K s b h :=
    Finset.Nat.sum_antidiagonal_swap (f := fun ij => ∑ s ∈ trees ij.1, ∑ b ∈ trees ij.2,
      ∑ h ∈ range (ij.2 + 1), K s b h)
  rw [sum_trees_succ, sum_congr rfl e, sum_add_distrib, swap, two_mul]

end Plane

variable {α : Type*} [DecidableEq α]

section Side

open Classical in
/-- The branches at the path from the root to `x`: the maximal clusters without `x`. -/
noncomputable def side (x : α) (T : Finset (Finset α)) : Finset (Finset α) :=
  T.filter fun A => x ∉ A ∧ ∀ C ∈ T, A ⊂ C → x ∈ C

theorem mem_side {x : α} {T : Finset (Finset α)} {A : Finset α} :
    A ∈ side x T ↔ A ∈ T ∧ x ∉ A ∧ ∀ C ∈ T, A ⊂ C → x ∈ C := by
  classical
  rw [side, mem_filter]

/-- The sum of the square roots of the sizes of the branches at the path to `x`. -/
noncomputable def len (x : α) (T : Finset (Finset α)) : ℝ :=
  ∑ A ∈ side x T, √(A.card : ℝ)

theorem side_singleton (x : α) : side x {({x} : Finset α)} = ∅ := by
  refine eq_empty_of_forall_notMem fun A hA => ?_
  obtain ⟨h1, h2, -⟩ := mem_side.1 hA
  rw [mem_singleton.1 h1] at h2
  exact h2 (mem_singleton_self x)

variable {S A : Finset α} {T₁ T₂ : Finset (Finset α)} {x : α}

theorem side_join (hx : x ∈ S) (hxA : x ∉ A) (n₁ : A.Nonempty) (h₁ : IsCladogram A T₁)
    (h₂ : IsCladogram (S \ A) T₂) : side x (insert S (T₁ ∪ T₂)) = insert A (side x T₂) := by
  have hAT : A ∈ insert S (T₁ ∪ T₂) := mem_insert_of_mem (mem_union_left _ (h₁.self_mem n₁))
  ext C
  rw [mem_insert, mem_side, mem_side]
  constructor
  · rintro ⟨hC, hxC, hmax⟩
    rcases mem_insert.1 hC with h | h
    · rw [h] at hxC
      exact absurd hx hxC
    · rcases mem_union.1 h with h | h
      · left
        by_contra hne
        exact hxA (hmax A hAT ((h₁.subset C h).ssubset_of_ne hne))
      · exact Or.inr ⟨h, hxC, fun D hD hCD =>
          hmax D (mem_insert_of_mem (mem_union_right _ hD)) hCD⟩
  · rintro (h | ⟨hC, hxC, hmax⟩)
    · rw [h]
      refine ⟨hAT, hxA, fun D hD hAD => ?_⟩
      rcases mem_insert.1 hD with h' | h'
      · rw [h']
        exact hx
      · rcases mem_union.1 h' with h' | h'
        · exact absurd (Subset.antisymm hAD.subset (h₁.subset D h')) hAD.ne
        · exact (not_subset_both n₁ Subset.rfl (hAD.subset.trans (h₂.subset D h'))).elim
    · refine ⟨mem_insert_of_mem (mem_union_right _ hC), hxC, fun D hD hCD => ?_⟩
      rcases mem_insert.1 hD with h' | h'
      · rw [h']
        exact hx
      · rcases mem_union.1 h' with h' | h'
        · exact (not_subset_both (h₂.nonempty C hC) (hCD.subset.trans (h₁.subset D h'))
            (h₂.subset C hC)).elim
        · exact hmax D h' hCD

theorem notMem_side (n₁ : A.Nonempty) (h₂ : IsCladogram (S \ A) T₂) : A ∉ side x T₂ := fun h =>
  not_subset_both n₁ Subset.rfl (h₂.subset A (mem_side.1 h).1)

theorem len_join (hx : x ∈ S) (hxA : x ∉ A) (n₁ : A.Nonempty) (h₁ : IsCladogram A T₁)
    (h₂ : IsCladogram (S \ A) T₂) :
    len x (insert S (T₁ ∪ T₂)) = √(A.card : ℝ) + len x T₂ := by
  rw [len, side_join hx hxA n₁ h₁ h₂, sum_insert (notMem_side n₁ h₂), len]

end Side

section Transfer

/-- The number of cladograms with `i + 1` leaves. -/
noncomputable def cnt (i : ℕ) : ℝ := ((i + 1).factorial : ℝ) * catalan i / 2 ^ i

theorem cnt_eq (i : ℕ) :
    cnt i = (i.factorial : ℝ) / 2 ^ i * (catalan i * ((i : ℝ) + 1)) := by
  rw [cnt, Nat.factorial_succ]
  push_cast
  ring

/-- The sizes of the two halves, when a leaf of the second half is marked. -/
theorem card_halves {S A : Finset α} {x : α} {m : ℕ} (hx : x ∈ S) (hS : S.card = m + 1 + 1)
    (hA : A ∈ (S.erase x).powerset.erase ∅) :
    0 < A.card ∧ A.card ≤ m + 1 ∧ (S \ A).card = m + 1 - A.card + 1 := by
  obtain ⟨n₁, hAS, hxA⟩ := mem_parts.1 hA
  have h0 : 0 < A.card := card_pos.2 n₁
  have h1 := card_sdiff_add_card_eq_card hAS
  have h2 : 0 < (S \ A).card := card_pos.2 ⟨x, mem_sdiff.2 ⟨hx, hxA⟩⟩
  exact ⟨h0, by omega, by omega⟩

theorem choose_mul {i j m : ℕ} (hij : i + j = m) : ((m + 1).choose (i + 1) : ℝ) *
    ((i + 1).factorial : ℝ) * (j.factorial : ℝ) = ((m + 1).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ m + 1 by omega)
  rw [show m + 1 - (i + 1) = j by omega] at h
  exact_mod_cast h

/-- **The path to `x` in a uniform cladogram is the path to a uniform leaf in a uniform plane
tree.** -/
theorem sum_len (m : ℕ) : ∀ (S : Finset α) (x : α) (Φ : ℝ → ℝ), x ∈ S → S.card = m + 1 →
    ∑ T ∈ clads S, Φ (len x T) = (m.factorial : ℝ) / 2 ^ m *
      ∑ t ∈ trees m, ∑ h ∈ range (m + 1), Φ (path rt t h) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S x Φ hx hS
  have hcard : ∀ i : ℕ, i < m → ∀ A : Finset α, A.card = i + 1 →
      ((clads A).card : ℝ) = cnt i := by
    intro i hi A hA
    obtain ⟨y, hy⟩ := card_pos.1 (show 0 < A.card by omega)
    have h : ∑ _T ∈ clads A, (1 : ℝ) = (i.factorial : ℝ) / 2 ^ i *
        ∑ _t ∈ trees i, ∑ _h ∈ range (i + 1), (1 : ℝ) := ih i hi A y (fun _ => 1) hy hA
    simp only [sum_const, card_range, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one] at h
    rw [h, cnt_eq]
  rcases m with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hS
    have e : ∀ z : α, len z {({z} : Finset α)} = 0 := fun z => by
      rw [len, side_singleton, sum_empty]
    rw [mem_singleton.1 hx, clads_singleton, sum_singleton, e, trees,
      BinaryTree.treesOfNumNodesEq_zero, sum_singleton, zero_add, sum_range_one, path_nil,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul]
  · have hne : S ≠ {x} := by
      intro e
      rw [e, card_singleton] at hS
      omega
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ a, F a = cnt (a - 1) *
        (((m + 1 - a).factorial : ℝ) / 2 ^ (m + 1 - a) *
          ∑ t ∈ trees (m + 1 - a), ∑ h ∈ range (m + 1 - a + 1), Φ (√(a : ℝ) + path rt t h)) :=
      ⟨_, fun _ => rfl⟩
    have step : ∀ A ∈ (S.erase x).powerset.erase ∅,
        ∑ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A), Φ (len x (insert S (T₁ ∪ T₂))) = F A.card := by
      intro A hA
      obtain ⟨n₁, hAS, hxA⟩ := mem_parts.1 hA
      obtain ⟨c0, c1, c2⟩ := card_halves hx hS hA
      have h3 : ∀ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A), Φ (len x (insert S (T₁ ∪ T₂))) =
          ((m + 1 - A.card).factorial : ℝ) / 2 ^ (m + 1 - A.card) *
            ∑ t ∈ trees (m + 1 - A.card), ∑ h ∈ range (m + 1 - A.card + 1),
              Φ (√(A.card : ℝ) + path rt t h) := by
        intro T₁ hT₁
        refine Eq.trans (sum_congr rfl fun T₂ hT₂ => ?_)
          (ih (m + 1 - A.card) (by omega) (S \ A) x (fun y => Φ (√(A.card : ℝ) + y))
            (mem_sdiff.2 ⟨hx, hxA⟩) c2)
        rw [len_join hx hxA n₁ (mem_clads.1 hT₁) (mem_clads.1 hT₂)]
      rw [sum_congr rfl h3, sum_const, nsmul_eq_mul,
        hcard (A.card - 1) (by omega) A (by omega), hF]
    rw [sum_clads hx hne, sum_congr rfl step, sum_parts hx hS F,
      sum_leaves_succ m (fun t h => Φ (path rt t h)) (fun s b h => Φ (rt s + path rt b h))
        (fun _ _ _ hh => congrArg Φ (path_left _ _ _ hh))
        (fun _ _ _ => congrArg Φ (path_right _ _ _ _)),
      mul_sum, mul_sum]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    rw [mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have h5 : ∀ s ∈ trees i, ∑ b ∈ trees j, ∑ h ∈ range (j + 1), Φ (rt s + path rt b h) =
        ∑ b ∈ trees j, ∑ h ∈ range (j + 1), Φ (√((i + 1 : ℕ) : ℝ) + path rt b h) := by
      intro s hs
      rw [BinaryTree.mem_treesOfNumNodesEq] at hs
      have e : rt s = √((i + 1 : ℕ) : ℝ) := by
        rw [rt, hs, Nat.cast_add, Nat.cast_one]
      rw [e]
    have h7 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ i * 2 ^ j := by
      rw [← hij]
      ring
    rw [hF, Nat.add_sub_cancel, show m + 1 - (i + 1) = j by omega, sum_congr rfl h5, sum_const,
      BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul, cnt, ← choose_mul hij, h7]
    ring

theorem card_clads {i : ℕ} {A : Finset α} (hA : A.card = i + 1) :
    ((clads A).card : ℝ) = cnt i := by
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < A.card by omega)
  have h : ∑ _T ∈ clads A, (1 : ℝ) = (i.factorial : ℝ) / 2 ^ i *
      ∑ _t ∈ trees i, ∑ _h ∈ range (i + 1), (1 : ℝ) := sum_len i A y (fun _ => 1) hy hA
  simp only [sum_const, card_range, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one] at h
  rw [h, cnt_eq]

/-- **The same for a sum over the branches at the path,** of a function that depends on the inside
of the branch. -/
theorem sum_side (g : Finset α → Finset (Finset α) → ℝ) (g' : BinaryTree Unit → ℝ)
    (hloc : ∀ (A : Finset α) (T : Finset (Finset α)), g A T = g A (low A T))
    (hsum : ∀ (a : ℕ) (A : Finset α), A.card = a + 1 →
      ∑ T ∈ clads A, g A T = ((a + 1).factorial : ℝ) / 2 ^ a * ∑ t ∈ trees a, g' t) (m : ℕ) :
    ∀ (S : Finset α) (x : α), x ∈ S → S.card = m + 1 →
      ∑ T ∈ clads S, ∑ D ∈ side x T, g D T = (m.factorial : ℝ) / 2 ^ m *
        ∑ t ∈ trees m, ∑ h ∈ range (m + 1), path g' t h := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S x hx hS
  rcases m with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hS
    rw [mem_singleton.1 hx, clads_singleton, sum_singleton, side_singleton, sum_empty, trees,
      BinaryTree.treesOfNumNodesEq_zero, sum_singleton, zero_add, sum_range_one, path_nil,
      mul_zero]
  · have hne : S ≠ {x} := by
      intro e
      rw [e, card_singleton] at hS
      omega
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ a, F a =
        cnt (m + 1 - a) * (((a - 1 + 1).factorial : ℝ) / 2 ^ (a - 1) * ∑ t ∈ trees (a - 1), g' t) +
          cnt (a - 1) * (((m + 1 - a).factorial : ℝ) / 2 ^ (m + 1 - a) *
            ∑ t ∈ trees (m + 1 - a), ∑ h ∈ range (m + 1 - a + 1), path g' t h) :=
      ⟨_, fun _ => rfl⟩
    have step : ∀ A ∈ (S.erase x).powerset.erase ∅, ∑ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A),
        ∑ D ∈ side x (insert S (T₁ ∪ T₂)), g D (insert S (T₁ ∪ T₂)) = F A.card := by
      intro A hA
      obtain ⟨n₁, hAS, hxA⟩ := mem_parts.1 hA
      obtain ⟨c0, c1, c2⟩ := card_halves hx hS hA
      have n₂ : (S \ A).Nonempty := ⟨x, mem_sdiff.2 ⟨hx, hxA⟩⟩
      have h3 : ∀ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A),
          ∑ D ∈ side x (insert S (T₁ ∪ T₂)), g D (insert S (T₁ ∪ T₂)) =
            cnt (m + 1 - A.card) * g A T₁ +
              ((m + 1 - A.card).factorial : ℝ) / 2 ^ (m + 1 - A.card) *
                ∑ t ∈ trees (m + 1 - A.card), ∑ h ∈ range (m + 1 - A.card + 1), path g' t h := by
        intro T₁ hT₁
        have h₁ := mem_clads.1 hT₁
        have h4 : ∀ T₂ ∈ clads (S \ A), ∑ D ∈ side x (insert S (T₁ ∪ T₂)),
            g D (insert S (T₁ ∪ T₂)) = g A T₁ + ∑ D ∈ side x T₂, g D T₂ := by
          intro T₂ hT₂
          have h₂ := mem_clads.1 hT₂
          rw [side_join hx hxA n₁ h₁ h₂, sum_insert (notMem_side n₁ h₂),
            hloc A (insert S (T₁ ∪ T₂)), low_join_left h₁ h₂ n₂]
          congr 1
          refine sum_congr rfl fun D hD => ?_
          rw [hloc D (insert S (T₁ ∪ T₂)),
            low_join_right h₁ hAS n₁ (h₂.subset D (mem_side.1 hD).1), ← hloc D T₂]
        rw [sum_congr rfl h4, sum_add_distrib, sum_const, nsmul_eq_mul, card_clads c2,
          ih (m + 1 - A.card) (by omega) (S \ A) x (mem_sdiff.2 ⟨hx, hxA⟩) c2]
      rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        card_clads (i := A.card - 1) (by omega), hsum (A.card - 1) A (by omega), hF]
    rw [sum_clads hx hne, sum_congr rfl step, sum_parts hx hS F,
      sum_leaves_succ m (path g') (fun s b h => g' s + path g' b h)
        (fun l r h hh => path_left _ _ _ hh) (fun l r h => path_right _ _ _ _),
      mul_sum, mul_sum]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    rw [mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have h5 : ∀ s ∈ trees i, ∑ b ∈ trees j, ∑ h ∈ range (j + 1), (g' s + path g' b h) =
        g' s * (catalan j * ((j : ℝ) + 1)) +
          ∑ b ∈ trees j, ∑ h ∈ range (j + 1), path g' b h := by
      intro s _
      have h6 : ∀ b ∈ trees j, ∑ h ∈ range (j + 1), (g' s + path g' b h) =
          ((j : ℝ) + 1) * g' s + ∑ h ∈ range (j + 1), path g' b h := by
        intro b _
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [sum_congr rfl h6, sum_add_distrib, sum_const,
        BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]
      ring
    have h7 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ i * 2 ^ j := by
      rw [← hij]
      ring
    rw [hF, Nat.add_sub_cancel, show m + 1 - (i + 1) = j by omega, sum_congr rfl h5,
      sum_add_distrib, ← sum_mul, sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan,
      nsmul_eq_mul, cnt_eq j, cnt, ← choose_mul hij, h7]
    ring

end Transfer

section Halves

open Classical in
/-- The two halves of a cluster `D`: the maximal clusters that are strictly smaller. -/
noncomputable def halves (D : Finset α) (T : Finset (Finset α)) : Finset (Finset α) :=
  T.filter fun E => E ⊂ D ∧ ∀ C ∈ T, E ⊂ C → ¬C ⊂ D

theorem mem_halves {D E : Finset α} {T : Finset (Finset α)} :
    E ∈ halves D T ↔ E ∈ T ∧ E ⊂ D ∧ ∀ C ∈ T, E ⊂ C → ¬C ⊂ D := by
  classical
  rw [halves, mem_filter]

/-- The squared change of the sum of the square roots when `D` is split into `E` and the rest. -/
noncomputable def cut (D E : Finset α) : ℝ :=
  (√(E.card : ℝ) + √((D \ E).card : ℝ) - √(D.card : ℝ)) ^ 2

theorem cut_nonneg (D E : Finset α) : 0 ≤ cut D E := by
  rw [cut]
  exact sq_nonneg _

/-- The sum of `cut` over the two halves. -/
noncomputable def cuts (D : Finset α) (T : Finset (Finset α)) : ℝ := ∑ E ∈ halves D T, cut D E

theorem cuts_low (D : Finset α) (T : Finset (Finset α)) : cuts D T = cuts D (low D T) := by
  have h : halves D T = halves D (low D T) := by
    ext E
    rw [mem_halves, mem_halves, mem_low]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2.subset⟩, h2, fun C hC => h3 C (mem_low.1 hC).1⟩
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨h1, h2, fun C hC hEC hCD => h3 C (mem_low.2 ⟨hC, hCD.subset⟩) hEC hCD⟩
  rw [cuts, cuts, h]

variable {S A : Finset α} {T₁ T₂ : Finset (Finset α)}

theorem halves_join (hA : A ⊆ S) (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) :
    halves S (insert S (T₁ ∪ T₂)) = {A, S \ A} := by
  have m₁ : A ∈ insert S (T₁ ∪ T₂) := mem_insert_of_mem (mem_union_left _ (h₁.self_mem n₁))
  have m₂ : S \ A ∈ insert S (T₁ ∪ T₂) := mem_insert_of_mem (mem_union_right _ (h₂.self_mem n₂))
  have s₁ : A ⊂ S := by
    obtain ⟨y, hy⟩ := n₂
    exact hA.ssubset_of_ne fun e => (mem_sdiff.1 hy).2 (e.symm.subset (mem_sdiff.1 hy).1)
  have s₂ : S \ A ⊂ S := sdiff_subset.ssubset_of_ne fun e =>
    not_subset_both n₁ Subset.rfl (hA.trans e.symm.subset)
  ext E
  have hp : E ∈ ({A, S \ A} : Finset (Finset α)) ↔ E = A ∨ E = S \ A := by
    rw [mem_insert, mem_singleton]
  rw [mem_halves, hp]
  constructor
  · rintro ⟨hE, hES, hmax⟩
    rcases mem_insert.1 hE with h | h
    · exact absurd h hES.ne
    · rcases mem_union.1 h with h | h
      · left
        by_contra hne
        exact hmax A m₁ ((h₁.subset E h).ssubset_of_ne hne) s₁
      · right
        by_contra hne
        exact hmax _ m₂ ((h₂.subset E h).ssubset_of_ne hne) s₂
  · rintro (h | h)
    · rw [h]
      refine ⟨m₁, s₁, fun C hC hAC hCS => ?_⟩
      rcases mem_insert.1 hC with h' | h'
      · exact hCS.ne h'
      · rcases mem_union.1 h' with h' | h'
        · exact hAC.ne (Subset.antisymm hAC.subset (h₁.subset C h'))
        · exact not_subset_both n₁ Subset.rfl (hAC.subset.trans (h₂.subset C h'))
    · rw [h]
      refine ⟨m₂, s₂, fun C hC hAC hCS => ?_⟩
      rcases mem_insert.1 hC with h' | h'
      · exact hCS.ne h'
      · rcases mem_union.1 h' with h' | h'
        · exact not_subset_both n₂ (hAC.subset.trans (h₁.subset C h')) Subset.rfl
        · exact hAC.ne (Subset.antisymm hAC.subset (h₂.subset C h'))

theorem cuts_join (hA : A ⊆ S) (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) :
    cuts S (insert S (T₁ ∪ T₂)) = 2 * cut S A := by
  have hne : A ≠ S \ A := fun e => not_subset_both n₁ Subset.rfl e.subset
  have e : cut S (S \ A) = cut S A := by
    rw [cut, cut, Finset.sdiff_sdiff_eq_self hA, add_comm (√((S \ A).card : ℝ))]
  rw [cuts, halves_join hA n₁ n₂ h₁ h₂, sum_pair hne, e, two_mul]

/-- A weight that prefers one side counts half of both sides together. -/
theorem sum_antidiagonal_mul_symm (m : ℕ) (G : ℕ → ℕ → ℝ) (hG : ∀ a b, G a b = G b a) :
    2 * ∑ ij ∈ antidiagonal m, ((ij.2 : ℝ) + 1) * G ij.1 ij.2 =
      ((m : ℝ) + 2) * ∑ ij ∈ antidiagonal m, G ij.1 ij.2 := by
  have h1 : ∑ ij ∈ antidiagonal m, ((ij.1 : ℝ) + 1) * G ij.2 ij.1 =
      ∑ ij ∈ antidiagonal m, ((ij.2 : ℝ) + 1) * G ij.1 ij.2 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun ij => ((ij.2 : ℝ) + 1) * G ij.1 ij.2)
  have h2 : ∑ ij ∈ antidiagonal m, ((ij.2 : ℝ) + 1) * G ij.1 ij.2 +
      ∑ ij ∈ antidiagonal m, ((ij.1 : ℝ) + 1) * G ij.2 ij.1 =
      ((m : ℝ) + 2) * ∑ ij ∈ antidiagonal m, G ij.1 ij.2 := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun ij hij => ?_
    have h3 : (m : ℝ) = ij.1 + ij.2 := by exact_mod_cast (mem_antidiagonal.1 hij).symm
    rw [hG ij.2 ij.1, h3]
    ring
  rw [← h2, h1, two_mul]

/-- The sum of `cuts` over all cladograms, as a sum over plane trees. -/
theorem sum_cuts (a : ℕ) (A : Finset α) (hA : A.card = a + 1) :
    ∑ T ∈ clads A, cuts A T =
      ((a + 1).factorial : ℝ) / 2 ^ a * ∑ t ∈ trees a, 2 * join rt t := by
  rcases a with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hA
    have e : halves {y} {({y} : Finset α)} = ∅ := by
      refine eq_empty_of_forall_notMem fun E hE => ?_
      obtain ⟨h1, h2, -⟩ := mem_halves.1 hE
      exact h2.ne (mem_singleton.1 h1)
    rw [clads_singleton, sum_singleton, cuts, e, sum_empty, trees,
      BinaryTree.treesOfNumNodesEq_zero, sum_singleton, join, mul_zero, mul_zero]
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < A.card by omega)
    have hne : A ≠ {y} := by
      intro e
      rw [e, card_singleton] at hA
      omega
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ c, F c = cnt (c - 1) * (cnt (m + 1 - c) *
        (2 * (√(c : ℝ) + √((m + 1 - c + 1 : ℕ) : ℝ) - √((m + 1 + 1 : ℕ) : ℝ)) ^ 2)) :=
      ⟨_, fun _ => rfl⟩
    have step : ∀ B ∈ (A.erase y).powerset.erase ∅, ∑ T₁ ∈ clads B, ∑ T₂ ∈ clads (A \ B),
        cuts A (insert A (T₁ ∪ T₂)) = F B.card := by
      intro B hB
      obtain ⟨n₁, hBA, hyB⟩ := mem_parts.1 hB
      obtain ⟨c0, c1, c2⟩ := card_halves hy hA hB
      have n₂ : (A \ B).Nonempty := ⟨y, mem_sdiff.2 ⟨hy, hyB⟩⟩
      have h3 : ∀ T₁ ∈ clads B, ∑ T₂ ∈ clads (A \ B), cuts A (insert A (T₁ ∪ T₂)) =
          cnt (m + 1 - B.card) * (2 * cut A B) := by
        intro T₁ hT₁
        have h4 : ∀ T₂ ∈ clads (A \ B), cuts A (insert A (T₁ ∪ T₂)) = 2 * cut A B :=
          fun T₂ hT₂ => cuts_join hBA n₁ n₂ (mem_clads.1 hT₁) (mem_clads.1 hT₂)
        rw [sum_congr rfl h4, sum_const, nsmul_eq_mul, card_clads c2]
      rw [sum_congr rfl h3, sum_const, nsmul_eq_mul, card_clads (i := B.card - 1) (by omega), hF,
        cut, c2, hA]
    have hG : ∀ i j : ℕ, (catalan i : ℝ) * catalan j * loss i j =
        (catalan j : ℝ) * catalan i * loss j i := fun i j => by
      rw [loss_comm i j, mul_comm (catalan i : ℝ)]
    have h8 : 2 * ∑ ij ∈ antidiagonal m,
          ((ij.2 : ℝ) + 1) * ((catalan ij.1 : ℝ) * catalan ij.2 * loss ij.1 ij.2) =
        ((m : ℝ) + 2) * ∑ ij ∈ antidiagonal m,
          (catalan ij.1 : ℝ) * catalan ij.2 * loss ij.1 ij.2 :=
      sum_antidiagonal_mul_symm m (fun i j => (catalan i : ℝ) * catalan j * loss i j) hG
    rw [sum_clads hy hne, sum_congr rfl step, sum_parts hy hA F, ← mul_sum, sum_join_rt_trees]
    have h9 : ∀ ij ∈ antidiagonal m, ((m + 1).choose (ij.1 + 1) : ℝ) * F (ij.1 + 1) =
        ((m + 1).factorial : ℝ) / 2 ^ m *
          (2 * (((ij.2 : ℝ) + 1) * ((catalan ij.1 : ℝ) * catalan ij.2 * loss ij.1 ij.2))) := by
      rintro ⟨i, j⟩ hij
      rw [mem_antidiagonal] at hij
      dsimp only at hij ⊢
      have h7 : (2 : ℝ) ^ m = 2 ^ i * 2 ^ j := by rw [← hij, pow_add]
      have h10 : ((m + 1 + 1 : ℕ) : ℝ) = (i : ℝ) + 1 + ((j : ℝ) + 1) := by
        rw [← hij]
        push_cast
        ring
      rw [hF, Nat.add_sub_cancel, show m + 1 - (i + 1) = j by omega, h10, cnt_eq j, cnt,
        ← choose_mul hij, h7, loss, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [sum_congr rfl h9, ← mul_sum, ← mul_sum, h8, Nat.factorial_succ (m + 1)]
    push_cast
    ring

end Halves

end SlowWalksOnTriangulations
