/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Compare
public import FiniteRangeExclusion.General.Walk

/-!
# Two families of moves on the same clocks, with acceptance that depends on the state
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Bridge.Dep

variable {n : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem agree_general (s : Fin (n + 1) → Finset ℤ) (src : Fin (n + 1) → Prop) [DecidablePred src]
    (μ ν : Fin (n + 1) → Config × ℤ → Config × ℤ) (W : Set ℤ) (r : ℤ)
    (hsW : ∀ k, ¬ src k → ∀ y ∈ s k, y ∈ W)
    (hμ : ∀ k S, ∀ y ∈ W, y ∉ s k → (μ k S).1 y = S.1 y)
    (hν : ∀ k S, ∀ y ∈ W, y ∉ s k → (ν k S).1 y = S.1 y)
    (hin : ∀ k, ¬ src k → ∀ S T : Config × ℤ, (∀ y ∈ s k, S.1 y = T.1 y) →
      (∀ y ∈ s k, (μ k S).1 y = (ν k T).1 y) ∧ (μ k S).2 - S.2 = (ν k T).2 - T.2)
    (hμf : ∀ k S, (∀ y ∈ s k, r < |y|) → (μ k S).2 = S.2)
    (hνf : ∀ k S, (∀ y ∈ s k, r < |y|) → (ν k S).2 = S.2)
    (a : Fin (n + 1) → Q → ℝ) (pat : Fin (n + 1) → Config × ℤ → Q)
    (hpat : ∀ k, ¬ src k → ∀ S T : Config × ℤ, (∀ y ∈ s k, S.1 y = T.1 y) → pat k S = pat k T) (l : List (Fin (n + 1))) (v : List unitInterval) (x : Config × ℤ)
    (hl : v.length = l.length) :
    (∀ y ∈ W, y ∉ damage s src l → (runW a μ pat l v x).1 y = (runW a ν pat l v x).1 y) ∧
      ((∀ y ∈ damage s src l, r < |y|) → (runW a μ pat l v x).2 = (runW a ν pat l v x).2) := by
  suffices H : ∀ (l : List (Fin (n + 1))) (v : List unitInterval) (D : Finset ℤ)
      (S T : Config × ℤ), v.length = l.length → (∀ y ∈ W, y ∉ D → S.1 y = T.1 y) →
      ((∀ y ∈ D, r < |y|) → S.2 = T.2) →
      (∀ y ∈ W, y ∉ l.foldl (spoil s src) D → (runW a μ pat l v S).1 y = (runW a ν pat l v T).1 y) ∧
        ((∀ y ∈ l.foldl (spoil s src) D, r < |y|) → (runW a μ pat l v S).2 = (runW a ν pat l v T).2) from
    H l v ∅ x x hl (fun _ _ _ => rfl) (fun _ => rfl)
  intro l
  induction l with
  | nil =>
    intro v D S T _ h1 h2
    exact ⟨h1, h2⟩
  | cons k l ih =>
    intro v D S T hlen h1 h2
    cases v with
    | nil => simp at hlen
    | cons u v =>
      simp only [runW, List.foldl_cons]
      refine ih v _ _ _ (by simpa using hlen) ?_ ?_
      all_goals unfold spoil step
      all_goals by_cases hs : src k ∨ ¬ Disjoint (s k) D
      all_goals first | rw [if_pos hs] | rw [if_neg hs]
      · intro y hW hy
        rw [Finset.mem_union, not_or] at hy
        have e1 : (if (u : ℝ) < a k (pat k S) then μ k S else S).1 y = S.1 y := by
          split
          · exact hμ k S y hW hy.2
          · rfl
        have e2 : (if (u : ℝ) < a k (pat k T) then ν k T else T).1 y = T.1 y := by
          split
          · exact hν k T y hW hy.2
          · rfl
        rw [e1, e2]
        exact h1 y hW hy.1
      · rw [not_or, not_not] at hs
        have hag : ∀ y ∈ s k, S.1 y = T.1 y := fun y hy =>
          h1 y (hsW k hs.1 y hy) (Finset.disjoint_left.1 hs.2 hy)
        intro y hW hy
        rw [hpat k hs.1 S T hag]
        split
        · by_cases hk : y ∈ s k
          · exact (hin k hs.1 S T hag).1 y hk
          · rw [hμ k S y hW hk, hν k T y hW hk]
            exact h1 y hW hy
        · exact h1 y hW hy
      · intro hD
        have hk : ∀ y ∈ s k, r < |y| := fun y hy => hD y (Finset.mem_union_right _ hy)
        have e1 : (if (u : ℝ) < a k (pat k S) then μ k S else S).2 = S.2 := by
          split
          · exact hμf k S hk
          · rfl
        have e2 : (if (u : ℝ) < a k (pat k T) then ν k T else T).2 = T.2 := by
          split
          · exact hνf k T hk
          · rfl
        rw [e1, e2]
        exact h2 fun y hy => hD y (Finset.mem_union_left _ hy)
      · rw [not_or, not_not] at hs
        intro hD
        have hag : ∀ y ∈ s k, S.1 y = T.1 y := fun y hy =>
          h1 y (hsW k hs.1 y hy) (Finset.disjoint_left.1 hs.2 hy)
        have e := h2 hD
        rw [hpat k hs.1 S T hag]
        split
        · have := (hin k hs.1 S T hag).2
          omega
        · exact e

end FiniteRangeExclusion.Bridge.Dep
