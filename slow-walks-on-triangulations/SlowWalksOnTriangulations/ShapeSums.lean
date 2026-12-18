/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.ShapeBasic
public import SlowWalksOnTriangulations.ShapeExchange

/-!
# Sums over cladograms as sums over plane trees

Let `ψ` be a function of plane binary trees that does not change when the two branches at a node are
exchanged. The sum of `ψ (shape A T)` over all cladograms `T` on `A` is a constant times the sum of
`ψ` over all plane trees (`sum_shape`), and the same holds for the squared changes of `ψ` under all
exchanges of one cluster and under all rotations (`sum_exchange_shape`).

For the second sum let `turns ψ t` be the sum of the squared changes of `ψ` when the exchanges of an
unordered tree are carried out on `t`. For every single cladogram `T` the exchanges of `T` give
`turns ψ (shape A T)` (`sum_exchanges_eq_turns`). Summed over all plane trees, `turns` is twice the
sum over all rotations (`sum_turns`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

section Plane

/-- The two exchanges in which the branch `t` at the root goes: for `t = a △ b` the other branch `c`
is joined with `b` or with `a`. -/
def turnAt (ψ : BinaryTree Unit → ℝ) : BinaryTree Unit → BinaryTree Unit → ℝ
  | .nil, _ => 0
  | .node _ a b, c =>
    (ψ ((a △ b) △ c) - ψ (a △ (b △ c))) ^ 2 + (ψ ((a △ b) △ c) - ψ (b △ (a △ c))) ^ 2

/-- The squared changes of `ψ` under all exchanges of an unordered tree. -/
def turns : (BinaryTree Unit → ℝ) → BinaryTree Unit → ℝ
  | _, .nil => 0
  | ψ, .node _ l r =>
    turns (fun x => ψ (x △ r)) l + turns (fun x => ψ (l △ x)) r + (turnAt ψ l r + turnAt ψ r l)

variable {ψ : BinaryTree Unit → ℝ}

theorem turnAt_nil (ψ : BinaryTree Unit → ℝ) (c : BinaryTree Unit) : turnAt ψ .nil c = 0 := rfl

theorem turnAt_node (ψ : BinaryTree Unit → ℝ) (a b c : BinaryTree Unit) : turnAt ψ (a △ b) c =
    (ψ ((a △ b) △ c) - ψ (a △ (b △ c))) ^ 2 + (ψ ((a △ b) △ c) - ψ (b △ (a △ c))) ^ 2 := rfl

theorem turns_nil (ψ : BinaryTree Unit → ℝ) : turns ψ .nil = 0 := rfl

theorem turns_node (ψ : BinaryTree Unit → ℝ) (l r : BinaryTree Unit) : turns ψ (l △ r) =
    turns (fun x => ψ (x △ r)) l + turns (fun x => ψ (l △ x)) r + (turnAt ψ l r + turnAt ψ r l) :=
  rfl

theorem turnAt_left (hψ : SwapInvariant ψ) {t t' : BinaryTree Unit} (h : Swap t t')
    (c : BinaryTree Unit) : turnAt ψ t c = turnAt ψ t' c := by
  cases h with
  | root l r =>
    rw [turnAt_node, turnAt_node, hψ _ _ (Swap.left c (Swap.root l r)), add_comm]
  | left r h =>
    rw [turnAt_node, turnAt_node, hψ _ _ (Swap.left c (Swap.left r h)),
      hψ _ _ (Swap.left (r △ c) h), hψ _ _ (Swap.right r (Swap.left c h))]
  | right l h =>
    rw [turnAt_node, turnAt_node, hψ _ _ (Swap.left c (Swap.right l h)),
      hψ _ _ (Swap.right l (Swap.left c h)), hψ _ _ (Swap.left (l △ c) h)]

theorem turnAt_right (hψ : SwapInvariant ψ) {c c' : BinaryTree Unit} (h : Swap c c')
    (t : BinaryTree Unit) : turnAt ψ t c = turnAt ψ t c' := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind a b _ _ =>
    rw [turnAt_node, turnAt_node, hψ _ _ (Swap.right (a △ b) h),
      hψ _ _ (Swap.right a (Swap.right b h)), hψ _ _ (Swap.right b (Swap.right a h))]

theorem turns_swap {t t' : BinaryTree Unit} (h : Swap t t') :
    ∀ ψ : BinaryTree Unit → ℝ, SwapInvariant ψ → turns ψ t = turns ψ t' := by
  induction h with
  | root l r =>
    intro ψ hψ
    have e1 : turns (fun x => ψ (x △ r)) l = turns (fun x => ψ (r △ x)) l :=
      congrArg (fun φ => turns φ l) (funext fun x => hψ _ _ (Swap.root x r))
    have e2 : turns (fun x => ψ (l △ x)) r = turns (fun x => ψ (x △ l)) r :=
      congrArg (fun φ => turns φ r) (funext fun x => hψ _ _ (Swap.root l x))
    rw [turns_node, turns_node, e1, e2]
    ring
  | @left l l' r h ih =>
    intro ψ hψ
    have e1 : turns (fun x => ψ (x △ r)) l = turns (fun x => ψ (x △ r)) l' := ih _ (hψ.left r)
    have e2 : turns (fun x => ψ (l △ x)) r = turns (fun x => ψ (l' △ x)) r :=
      congrArg (fun φ => turns φ r) (funext fun x => hψ _ _ (Swap.left x h))
    rw [turns_node, turns_node, e1, e2, turnAt_left hψ h r, turnAt_right hψ h r]
  | @right l r r' h ih =>
    intro ψ hψ
    have e1 : turns (fun x => ψ (x △ r)) l = turns (fun x => ψ (x △ r')) l :=
      congrArg (fun φ => turns φ l) (funext fun x => hψ _ _ (Swap.right x h))
    have e2 : turns (fun x => ψ (l △ x)) r = turns (fun x => ψ (l △ x)) r' := ih _ (hψ.right l)
    rw [turns_node, turns_node, e1, e2, turnAt_right hψ h l, turnAt_left hψ h l]

theorem swapInvariant_turns (hψ : SwapInvariant ψ) : SwapInvariant (turns ψ) :=
  fun _ _ h => turns_swap h ψ hψ

theorem inside_node (ψ : BinaryTree Unit → ℝ) (l r : BinaryTree Unit) : inside ψ (l △ r) =
    inside (fun x => ψ (x △ r)) l + inside (fun x => ψ (l △ x)) r +
      ∑ x ∈ rotL l r, (ψ (l △ r) - ψ x) ^ 2 + ∑ x ∈ rotR l r, (ψ (l △ r) - ψ x) ^ 2 :=
  sum_nb_node l r fun x => (ψ (l △ r) - ψ x) ^ 2

/-- One of the two exchanges is the rotation at the root of `t △ c`, the other one is the rotation
at the root of `c △ t`. -/
theorem turnAt_eq (hψ : SwapInvariant ψ) (t c : BinaryTree Unit) : turnAt ψ t c =
    ∑ x ∈ rotL t c, (ψ (t △ c) - ψ x) ^ 2 + ∑ x ∈ rotR c t, (ψ (c △ t) - ψ x) ^ 2 := by
  induction t using BinaryTree.unitRecOn with
  | base => rw [turnAt_nil, rotL, rotR, sum_empty, sum_empty, add_zero]
  | ind a b _ _ =>
    have e1 : ψ (c △ (a △ b)) = ψ ((a △ b) △ c) := hψ _ _ (Swap.root c (a △ b))
    have e2 : ψ ((c △ a) △ b) = ψ (b △ (a △ c)) :=
      (hψ _ _ (Swap.root (c △ a) b)).trans (hψ _ _ (Swap.right b (Swap.root c a)))
    rw [turnAt_node, rotL, rotR, sum_singleton, sum_singleton, e1, e2]

/-- A sum over two branches, with the names of the branches exchanged. -/
theorem sum_pairs_swap (m : ℕ) (K : BinaryTree Unit → BinaryTree Unit → ℝ) :
    ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, K r l =
      ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, K l r := by
  have h : ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.2, ∑ r ∈ trees ij.1, K l r =
      ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, K l r :=
    Finset.Nat.sum_antidiagonal_swap (f := fun ij => ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, K l r)
  exact (sum_congr rfl fun ij _ => sum_comm).trans h

/-- **Over all plane trees, the exchanges give twice as much as the rotations.** -/
theorem sum_turns (a : ℕ) : ∀ ψ : BinaryTree Unit → ℝ, SwapInvariant ψ →
    ∑ t ∈ trees a, turns ψ t = 2 * ∑ t ∈ trees a, inside ψ t := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ψ hψ
  rcases a with _ | m
  · rw [trees, BinaryTree.treesOfNumNodesEq_zero, sum_singleton, sum_singleton, turns_nil, inside,
      nb, sum_empty, mul_zero]
  · have h1 : ∀ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turns ψ (l △ r) =
        2 * (∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (x △ r)) l +
          ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (l △ x)) r) +
        (∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turnAt ψ l r +
          ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turnAt ψ r l) := by
      intro ij hij
      have hs := mem_antidiagonal.1 hij
      have i1 : ij.1 < m + 1 := by omega
      have i2 : ij.2 < m + 1 := by omega
      have a1 : ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turns (fun x => ψ (x △ r)) l =
          2 * ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (x △ r)) l :=
        calc ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turns (fun x => ψ (x △ r)) l
            = ∑ r ∈ trees ij.2, ∑ l ∈ trees ij.1, turns (fun x => ψ (x △ r)) l := sum_comm
          _ = ∑ r ∈ trees ij.2, 2 * ∑ l ∈ trees ij.1, inside (fun x => ψ (x △ r)) l :=
              sum_congr rfl fun r _ => ih ij.1 i1 _ (hψ.left r)
          _ = 2 * ∑ r ∈ trees ij.2, ∑ l ∈ trees ij.1, inside (fun x => ψ (x △ r)) l :=
              (mul_sum _ _ _).symm
          _ = 2 * ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (x △ r)) l :=
              congrArg (fun y : ℝ => 2 * y) sum_comm
      have a2 : ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turns (fun x => ψ (l △ x)) r =
          2 * ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (l △ x)) r :=
        calc ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turns (fun x => ψ (l △ x)) r
            = ∑ l ∈ trees ij.1, 2 * ∑ r ∈ trees ij.2, inside (fun x => ψ (l △ x)) r :=
              sum_congr rfl fun l _ => ih ij.2 i2 _ (hψ.right l)
          _ = 2 * ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (l △ x)) r :=
              (mul_sum _ _ _).symm
      simp only [turns_node, sum_add_distrib]
      rw [a1, a2]
      ring
    have h2 : ∀ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside ψ (l △ r) =
        (∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (x △ r)) l +
          ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, inside (fun x => ψ (l △ x)) r) +
        (∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, ∑ x ∈ rotL l r, (ψ (l △ r) - ψ x) ^ 2 +
          ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, ∑ x ∈ rotR l r, (ψ (l △ r) - ψ x) ^ 2) := by
      intro ij _
      simp only [inside_node, sum_add_distrib]
      ring
    have h3 := sum_pairs_swap m (turnAt ψ)
    have h4 : ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, turnAt ψ l r =
        ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2,
            ∑ x ∈ rotL l r, (ψ (l △ r) - ψ x) ^ 2 +
          ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2,
            ∑ x ∈ rotR l r, (ψ (l △ r) - ψ x) ^ 2 := by
      have h5 : ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2,
            ∑ x ∈ rotR r l, (ψ (r △ l) - ψ x) ^ 2 =
          ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2,
            ∑ x ∈ rotR l r, (ψ (l △ r) - ψ x) ^ 2 :=
        sum_pairs_swap m fun l r => ∑ x ∈ rotR l r, (ψ (l △ r) - ψ x) ^ 2
      rw [← h5]
      simp only [turnAt_eq hψ, sum_add_distrib]
    have fin : ∀ P C D R Q : ℕ × ℕ → ℝ,
        ∑ ij ∈ antidiagonal m, D ij = ∑ ij ∈ antidiagonal m, C ij →
        ∑ ij ∈ antidiagonal m, C ij =
          ∑ ij ∈ antidiagonal m, R ij + ∑ ij ∈ antidiagonal m, Q ij →
        ∑ ij ∈ antidiagonal m, (2 * P ij + (C ij + D ij)) =
          2 * ∑ ij ∈ antidiagonal m, (P ij + (R ij + Q ij)) := by
      intro P C D R Q e1 e2
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, e1, e2]
      ring
    rw [sum_trees_succ, sum_trees_succ, sum_congr rfl h1, sum_congr rfl h2]
    exact fin _ _ _ _ _ h3 h4

end Plane

variable {α : Type*} [DecidableEq α]

section First

/-- **The sum of `ψ` over all cladograms on `A`.** -/
theorem sum_shape (a : ℕ) : ∀ ψ : BinaryTree Unit → ℝ, SwapInvariant ψ → ∀ A : Finset α,
    A.card = a + 1 → ∑ T ∈ clads A, ψ (shape A T) =
      ((a + 1).factorial : ℝ) / 2 ^ a * ∑ t ∈ trees a, ψ t := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ψ hψ A hA
  rcases a with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hA
    have e : shape ({y} : Finset α) {{y}} = .nil := by
      refine shape_of_card (fun C hC => ?_) (card_singleton y).le
      rw [mem_singleton.1 hC]
      exact singleton_nonempty y
    rw [clads_singleton, sum_singleton, e, trees, BinaryTree.treesOfNumNodesEq_zero, sum_singleton,
      zero_add, Nat.factorial_one, Nat.cast_one, pow_zero, div_one, one_mul]
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < A.card by omega)
    have hne : A ≠ {y} := by
      intro e
      rw [e, card_singleton] at hA
      omega
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → ℝ, ∀ i j, G i j = ∑ r ∈ trees j, ∑ l ∈ trees i, ψ (l △ r) :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ b, F b = ((m + 1 - b + 1).factorial : ℝ) / 2 ^ (m + 1 - b) *
        (((b - 1 + 1).factorial : ℝ) / 2 ^ (b - 1) * G (b - 1) (m + 1 - b)) :=
      ⟨_, fun _ => rfl⟩
    have step : ∀ B ∈ (A.erase y).powerset.erase ∅, ∑ T₁ ∈ clads B, ∑ T₂ ∈ clads (A \ B),
        ψ (shape A (insert A (T₁ ∪ T₂))) = F B.card := by
      intro B hB
      obtain ⟨n₁, hBA, hyB⟩ := mem_parts.1 hB
      obtain ⟨c0, c1, c2⟩ := card_halves hy hA hB
      have n₂ : (A \ B).Nonempty := ⟨y, mem_sdiff.2 ⟨hy, hyB⟩⟩
      have h3 : ∀ T₁ ∈ clads B, ∑ T₂ ∈ clads (A \ B), ψ (shape A (insert A (T₁ ∪ T₂))) =
          ((m + 1 - B.card + 1).factorial : ℝ) / 2 ^ (m + 1 - B.card) *
            ∑ r ∈ trees (m + 1 - B.card), ψ (shape B T₁ △ r) := by
        intro T₁ hT₁
        refine (sum_congr rfl fun T₂ hT₂ => psi_shape_join hψ hBA n₁ n₂ (mem_clads.1 hT₁)
          (mem_clads.1 hT₂)).trans ?_
        exact ih (m + 1 - B.card) (by omega) _ (hψ.right (shape B T₁)) (A \ B) c2
      have h4 : ∀ r ∈ trees (m + 1 - B.card), ∑ T₁ ∈ clads B, ψ (shape B T₁ △ r) =
          ((B.card - 1 + 1).factorial : ℝ) / 2 ^ (B.card - 1) *
            ∑ l ∈ trees (B.card - 1), ψ (l △ r) := fun r _ =>
        ih (B.card - 1) (by omega) _ (hψ.left r) B (by omega)
      rw [sum_congr rfl h3, ← mul_sum, sum_comm, sum_congr rfl h4, ← mul_sum, hF, hG]
    have hsymm : ∀ i j, G i j = G j i := by
      intro i j
      rw [hG, hG]
      exact sum_comm.trans
        (sum_congr rfl fun l _ => sum_congr rfl fun r _ => hψ _ _ (Swap.root l r))
    have h5 : ∀ ij ∈ antidiagonal m, ((m + 1).choose (ij.1 + 1) : ℝ) * F (ij.1 + 1) =
        ((m + 1).factorial : ℝ) / 2 ^ m * (((ij.2 : ℝ) + 1) * G ij.1 ij.2) := by
      rintro ⟨i, j⟩ hij
      rw [mem_antidiagonal] at hij
      dsimp only at hij ⊢
      have h7 : (2 : ℝ) ^ m = 2 ^ i * 2 ^ j := by rw [← hij, pow_add]
      rw [hF, Nat.add_sub_cancel, show m + 1 - (i + 1) = j by omega, Nat.factorial_succ j,
        ← choose_mul hij, h7, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    have h8 := sum_antidiagonal_mul_symm m G hsymm
    have h9 : ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, ψ (l △ r) =
        ∑ ij ∈ antidiagonal m, G ij.1 ij.2 :=
      sum_congr rfl fun ij _ => sum_comm.trans (hG ij.1 ij.2).symm
    rw [sum_clads hy hne, sum_congr rfl step, sum_parts hy hA F, sum_congr rfl h5, ← mul_sum,
      sum_trees_succ, h9, Nat.factorial_succ (m + 1)]
    push_cast
    linear_combination ((m + 1).factorial : ℝ) / 2 ^ m / 2 * h8

end First

section Second

variable {S D F : Finset α} {T : Finset (Finset α)} {ψ : BinaryTree Unit → ℝ}

/-- The value of `ψ` before the exchange. -/
theorem TwoSplits.psi_old (hψ : SwapInvariant ψ) (h : TwoSplits S D F T) :
    ψ (shape S T) = ψ ((shape F T △ shape (D \ F) T) △ shape (S \ D) T) := by
  have h1 : ψ (shape D (low D T) △ shape (S \ D) T) =
      ψ ((shape F (low D T) △ shape (D \ F) (low D T)) △ shape (S \ D) T) :=
    psi_shape_split (hψ.left (shape (S \ D) T)) (h.clad.isCladogram_low h.hD)
      (mem_low.2 ⟨h.hF, h.hFD⟩) (mem_low.2 ⟨h.hE, sdiff_subset⟩)
  rw [shape_low, shape_low_of_subset h.hFD, shape_low_of_subset sdiff_subset] at h1
  exact (psi_shape_split hψ h.clad h.hD h.hs).trans h1

/-- The value of `ψ` after the exchange. -/
theorem TwoSplits.psi_turned (hψ : SwapInvariant ψ) (h : TwoSplits S D F T) :
    ψ (shape S (turned S D F T)) =
      ψ (shape F T △ (shape (D \ F) T △ shape (S \ D) T)) := by
  have nE := h.clad.nonempty _ h.hE
  have h1 : ψ (shape S (turned S D F T)) = ψ (shape F (low F T) △
      shape (S \ F) (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T))) :=
    psi_shape_join hψ h.hFS (h.clad.nonempty _ h.hF) h.new_nonempty
      (h.clad.isCladogram_low h.hF) h.clad_new
  have h2 : ψ (shape F T △ shape (S \ F) (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T))) =
      ψ (shape F T △ (shape (D \ F) (low (D \ F) T) △
        shape ((S \ F) \ (D \ F)) (low (S \ D) T))) :=
    psi_shape_join (hψ.right (shape F T)) h.half_subset nE h.rest_nonempty
      (h.clad.isCladogram_low h.hE) h.clad_rest
  rw [h.rest_eq, shape_low, shape_low] at h2
  rw [shape_low] at h1
  exact h1.trans h2

/-- The exchanges that remove the half `D`, seen on the plane tree. -/
theorem sum_gone_eq_turnAt (hψ : SwapInvariant ψ) (h : IsCladogram S T) (hD : D ∈ T)
    (hs : S \ D ∈ T) :
    ∑ T' ∈ (exchanges S T).filter fun T' => D ∉ T', (ψ (shape S T) - ψ (shape S T')) ^ 2 =
      turnAt ψ (shape D T) (shape (S \ D) T) := by
  obtain ⟨y, hy⟩ := h.nonempty D hD
  by_cases hne : D = {y}
  · have e1 : (exchanges S T).filter (fun T' => D ∉ T') = ∅ := by
      refine eq_empty_of_forall_notMem fun T' hT' => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hT'
      refine h2 ?_
      rw [hne]
      exact (mem_exchanges.1 h1).1.singleton_mem (h.subset D hD hy)
    have e2 : D.card ≤ 1 := by rw [hne, card_singleton]
    rw [e1, sum_empty, shape_of_card h.nonempty e2, turnAt_nil]
  · have cD := h.isCladogram_low hD
    obtain ⟨F, -, hF, hE⟩ := cD.exists_split hy hne
    have t : TwoSplits S D F T :=
      { clad := h
        hD := hD
        hs := hs
        hF := (mem_low.1 hF).1
        hFD := (mem_low.1 hF).2
        hE := (mem_low.1 hE).1 }
    have p0 := t.psi_old hψ
    have p1 := t.psi_turned hψ
    have p2 := t.flip.psi_turned hψ
    rw [t.sdiff_half] at p2
    have p3 : ψ ((shape F T △ shape (D \ F) T) △ shape (S \ D) T) =
        ψ ((shape (D \ F) T △ shape F T) △ shape (S \ D) T) :=
      hψ _ _ (Swap.left _ (Swap.root _ _))
    have e := shape_split cD hF hE
    rw [shape_low, shape_low_of_subset t.hFD, shape_low_of_subset sdiff_subset] at e
    have g : ∑ T' ∈ (exchanges S T).filter fun T' => D ∉ T',
          (ψ (shape S T) - ψ (shape S T')) ^ 2 =
        (ψ (shape S T) - ψ (shape S (turned S D F T))) ^ 2 +
          (ψ (shape S T) - ψ (shape S (turned S D (D \ F) T))) ^ 2 :=
      t.sum_gone fun T' => (ψ (shape S T) - ψ (shape S T')) ^ 2
    rw [g, p0, p1, p2]
    rcases e with e | e
    · rw [e, turnAt_node]
    · rw [e, turnAt_node, p3, add_comm]

/-- **The exchanges of one cladogram, seen on its plane tree.** -/
theorem sum_exchanges_eq_turns (n : ℕ) : ∀ (ψ : BinaryTree Unit → ℝ), SwapInvariant ψ →
    ∀ (S : Finset α) (T : Finset (Finset α)), IsCladogram S T → S.card = n + 1 →
      ∑ T' ∈ exchanges S T, (ψ (shape S T) - ψ (shape S T')) ^ 2 = turns ψ (shape S T) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ψ hψ S T h hS
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < S.card by omega)
  by_cases hne : S = {x}
  · have e2 : S.card ≤ 1 := by rw [hne, card_singleton]
    rw [shape_of_card h.nonempty e2, turns_nil]
    refine sum_eq_zero fun T' hT' => ?_
    rw [shape_of_card (mem_exchanges.1 hT').1.nonempty e2, sub_self, sq, mul_zero]
  · obtain ⟨A, -, hA, hB⟩ := h.exists_split hx hne
    have n₁ := h.nonempty A hA
    have n₂ := h.nonempty _ hB
    have hAS := h.subset A hA
    have cA := h.isCladogram_low hA
    have cB := h.isCladogram_low hB
    have k1 := card_pos.2 n₁
    have k2 := card_pos.2 n₂
    have k3 := card_sdiff_add_card_eq_card hAS
    have hAA : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self hAS
    have p0 := psi_shape_split hψ h hA hB
    have p4 := psi_shape_split (swapInvariant_turns hψ) h hA hB
    have b1 : ∑ U ∈ exchanges A (low A T),
          (ψ (shape S T) - ψ (shape S (insert S (U ∪ low (S \ A) T)))) ^ 2 =
        turns (fun x => ψ (x △ shape (S \ A) T)) (shape A T) := by
      have h1 : ∑ U ∈ exchanges A (low A T), (ψ (shape A (low A T) △ shape (S \ A) T) -
            ψ (shape A U △ shape (S \ A) T)) ^ 2 =
          turns (fun x => ψ (x △ shape (S \ A) T)) (shape A (low A T)) :=
        ih (A.card - 1) (by omega) _ (hψ.left (shape (S \ A) T)) A (low A T) cA (by omega)
      rw [shape_low] at h1
      rw [← h1]
      refine sum_congr rfl fun U hU => ?_
      rw [p0, psi_shape_join hψ hAS n₁ n₂ (mem_exchanges.1 hU).1 cB, shape_low]
    have b2 : ∑ V ∈ exchanges (S \ A) (low (S \ A) T),
          (ψ (shape S T) - ψ (shape S (insert S (low A T ∪ V)))) ^ 2 =
        turns (fun x => ψ (shape A T △ x)) (shape (S \ A) T) := by
      have h1 : ∑ V ∈ exchanges (S \ A) (low (S \ A) T),
            (ψ (shape A T △ shape (S \ A) (low (S \ A) T)) -
              ψ (shape A T △ shape (S \ A) V)) ^ 2 =
          turns (fun x => ψ (shape A T △ x)) (shape (S \ A) (low (S \ A) T)) :=
        ih ((S \ A).card - 1) (by omega) _ (hψ.right (shape A T)) (S \ A) (low (S \ A) T) cB
          (by omega)
      rw [shape_low] at h1
      rw [← h1]
      refine sum_congr rfl fun V hV => ?_
      rw [p0, psi_shape_join hψ hAS n₁ n₂ cA (mem_exchanges.1 hV).1, shape_low]
    have b3 := sum_gone_eq_turnAt hψ h hA hB
    have b4 := sum_gone_eq_turnAt hψ h hB (by rwa [hAA])
    rw [hAA] at b4
    have fin : ∀ p q r s p' q' r' s' : ℝ, p = p' → q = q' → r = r' → s = s' →
        p + q + r + s = p' + q' + (r' + s') := by
      intro p q r s p' q' r' s' h1 h2 h3 h4
      rw [h1, h2, h3, h4, add_assoc]
    rw [p4, turns_node]
    refine (sum_exchanges_split h hA hB fun T' => (ψ (shape S T) - ψ (shape S T')) ^ 2).trans ?_
    exact fin _ _ _ _ _ _ _ _ b1 b2 b3 b4

/-- **The squared changes of `ψ` under all exchanges of all cladograms on `A`,** as a sum over the
rotations of all plane trees. -/
theorem sum_exchange_shape (hψ : SwapInvariant ψ) (a : ℕ) (A : Finset α) (hA : A.card = a + 1) :
    ∑ T ∈ clads A, ∑ T' ∈ exchanges A T, (ψ (shape A T) - ψ (shape A T')) ^ 2 =
      2 * (((a + 1).factorial : ℝ) / 2 ^ a * ∑ t ∈ trees a, inside ψ t) := by
  rw [sum_congr rfl fun T hT => sum_exchanges_eq_turns a ψ hψ A T (mem_clads.1 hT) hA,
    sum_shape a (turns ψ) (swapInvariant_turns hψ) A hA, sum_turns a ψ hψ]
  ring

end Second

end SlowWalksOnTriangulations
