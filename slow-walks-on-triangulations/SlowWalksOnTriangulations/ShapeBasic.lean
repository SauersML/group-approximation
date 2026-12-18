/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Shape

/-!
# The plane tree of a cladogram: basic facts

`shape S T` looks only at the clusters inside `S` (`shape_low`), and it has one inner node less than
`S` has leaves (`shape_mem_trees`). For a function `ψ` that does not change when branches are
exchanged, `ψ (shape S T)` can be computed from any split of `S` into two clusters
(`psi_shape_split`), in particular for a cladogram that is put together from two halves
(`psi_shape_join`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

variable {α : Type*} [DecidableEq α]

section Definition

variable {S : Finset α} {T T' : Finset (Finset α)}

theorem shapeAux_pos {k : ℕ} (h : ∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T) :
    shapeAux (k + 1) S T = shapeAux k h.choose T △ shapeAux k (S \ h.choose) T := by
  rw [shapeAux, dif_pos h]

theorem shapeAux_neg (h : ¬∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T) (k : ℕ) :
    shapeAux k S T = .nil := by
  rcases k with _ | k
  · rfl
  · rw [shapeAux, dif_neg h]

theorem choose_congr {β : Type*} {p q : β → Prop} (e : p = q) (hp : ∃ y, p y) (hq : ∃ y, q y) :
    hp.choose = hq.choose := by
  subst e
  rfl

/-- Only the clusters inside `S` matter. -/
theorem shapeAux_congr (k : ℕ) : ∀ {S : Finset α} {T T' : Finset (Finset α)},
    (∀ C, C ⊆ S → (C ∈ T ↔ C ∈ T')) → shapeAux k S T = shapeAux k S T' := by
  induction k with
  | zero => intro S T T' _; rfl
  | succ k ih =>
    intro S T T' h
    have e : (fun A => A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T) = fun A => A ∈ T' ∧ A ⊆ S ∧ S \ A ∈ T' := by
      funext A
      exact propext ⟨fun h1 => ⟨(h A h1.2.1).1 h1.1, h1.2.1, (h _ sdiff_subset).1 h1.2.2⟩,
        fun h1 => ⟨(h A h1.2.1).2 h1.1, h1.2.1, (h _ sdiff_subset).2 h1.2.2⟩⟩
    by_cases hp : ∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T
    · have hq : ∃ A, A ∈ T' ∧ A ⊆ S ∧ S \ A ∈ T' := by
        obtain ⟨A, h1, h2, h3⟩ := hp
        exact ⟨A, (h A h2).1 h1, h2, (h _ sdiff_subset).1 h3⟩
      have hc : hp.choose ⊆ S := hp.choose_spec.2.1
      have i1 : shapeAux k hp.choose T = shapeAux k hp.choose T' :=
        ih fun C hC => h C (hC.trans hc)
      have i2 : shapeAux k (S \ hp.choose) T = shapeAux k (S \ hp.choose) T' :=
        ih fun C hC => h C (hC.trans sdiff_subset)
      rw [shapeAux_pos hp, shapeAux_pos hq, ← choose_congr e hp hq, i1, i2]
    · have hq : ¬∃ A, A ∈ T' ∧ A ⊆ S ∧ S \ A ∈ T' := by
        rintro ⟨A, h1, h2, h3⟩
        exact hp ⟨A, (h A h2).2 h1, h2, (h _ sdiff_subset).2 h3⟩
      rw [shapeAux_neg hp, shapeAux_neg hq]

theorem shape_congr (h : ∀ C, C ⊆ S → (C ∈ T ↔ C ∈ T')) : shape S T = shape S T' :=
  shapeAux_congr S.card h

/-- The plane tree of `F` does not see the clusters outside of a larger set `D`. -/
theorem shape_low_of_subset {D F : Finset α} (h : F ⊆ D) (T : Finset (Finset α)) :
    shape F (low D T) = shape F T :=
  shape_congr fun _ hC => ⟨fun h1 => (mem_low.1 h1).1, fun h1 => mem_low.2 ⟨h1, hC.trans h⟩⟩

/-- **The plane tree of a cluster depends only on the clusters inside it.** -/
theorem shape_low (D : Finset α) (T : Finset (Finset α)) : shape D (low D T) = shape D T :=
  shape_low_of_subset Subset.rfl T

/-- More steps than leaves change nothing. -/
theorem shapeAux_eq (hT : ∀ C ∈ T, C.Nonempty) (n : ℕ) : ∀ {S : Finset α} {k : ℕ},
    S.card = n → n ≤ k → shapeAux k S T = shape S T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S k hS hk
  by_cases hp : ∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T
  · have hc := hp.choose_spec
    have n1 : 0 < hp.choose.card := card_pos.2 (hT _ hc.1)
    have n2 : 0 < (S \ hp.choose).card := card_pos.2 (hT _ hc.2.2)
    have n3 : (S \ hp.choose).card + hp.choose.card = S.card :=
      card_sdiff_add_card_eq_card hc.2.1
    have a1 : ∀ i, hp.choose.card ≤ i → shapeAux i hp.choose T = shape hp.choose T :=
      fun i h => ih hp.choose.card (by omega) rfl h
    have a2 : ∀ i, (S \ hp.choose).card ≤ i →
        shapeAux i (S \ hp.choose) T = shape (S \ hp.choose) T :=
      fun i h => ih (S \ hp.choose).card (by omega) rfl h
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i, S.card = i + 1 := ⟨S.card - 1, by omega⟩
    have e1 : shapeAux k S T = shape hp.choose T △ shape (S \ hp.choose) T := by
      rw [hj, shapeAux_pos hp, a1 j (by omega), a2 j (by omega)]
    have e2 : shape S T = shape hp.choose T △ shape (S \ hp.choose) T := by
      rw [shape, hi, shapeAux_pos hp, a1 i (by omega), a2 i (by omega)]
    rw [e1, e2]
  · exact (shapeAux_neg hp k).trans (shapeAux_neg hp S.card).symm

/-- The plane tree of a set with at most one leaf. -/
theorem shape_of_card (hT : ∀ C ∈ T, C.Nonempty) (hS : S.card ≤ 1) : shape S T = .nil := by
  refine shapeAux_neg ?_ S.card
  rintro ⟨A, h1, h2, h3⟩
  have n1 := card_pos.2 (hT _ h1)
  have n2 := card_pos.2 (hT _ h3)
  have n3 := card_sdiff_add_card_eq_card h2
  omega

theorem shape_choose (hT : ∀ C ∈ T, C.Nonempty) (hp : ∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T) :
    shape S T = shape hp.choose T △ shape (S \ hp.choose) T := by
  have hc := hp.choose_spec
  have n1 : 0 < hp.choose.card := card_pos.2 (hT _ hc.1)
  have n2 : 0 < (S \ hp.choose).card := card_pos.2 (hT _ hc.2.2)
  have n3 : (S \ hp.choose).card + hp.choose.card = S.card :=
    card_sdiff_add_card_eq_card hc.2.1
  obtain ⟨i, hi⟩ : ∃ i, S.card = i + 1 := ⟨S.card - 1, by omega⟩
  have a1 : shapeAux i hp.choose T = shape hp.choose T :=
    shapeAux_eq hT hp.choose.card rfl (by omega)
  have a2 : shapeAux i (S \ hp.choose) T = shape (S \ hp.choose) T :=
    shapeAux_eq hT (S \ hp.choose).card rfl (by omega)
  rw [shape, hi, shapeAux_pos hp, a1, a2]

end Definition

section Split

variable {S A : Finset α} {T : Finset (Finset α)}

/-- There is only one way to split `S` into two clusters, up to the order. -/
theorem IsCladogram.split_cases (h : IsCladogram S T) {A' : Finset α} (hA : A ∈ T)
    (hB : S \ A ∈ T) (hA' : A' ∈ T) (hB' : S \ A' ∈ T) : A' = A ∨ A' = S \ A := by
  have dd : S \ (S \ A) = A := Finset.sdiff_sdiff_eq_self (h.subset A hA)
  have dd' : S \ (S \ A') = A' := Finset.sdiff_sdiff_eq_self (h.subset A' hA')
  obtain ⟨y, hy⟩ := h.nonempty A hA
  have hyS := h.subset A hA hy
  have hyB : y ∉ S \ A := fun h1 => (mem_sdiff.1 h1).2 hy
  have hBB : S \ (S \ A) ∈ T := by rwa [dd]
  by_cases h1 : y ∈ A'
  · have h2 : y ∉ S \ A' := fun h3 => (mem_sdiff.1 h3).2 h1
    have h3 : S \ (S \ A') ∈ T := by rwa [dd']
    have h4 : S \ A' = S \ A := h.split_unique hyS hB hBB hyB hB' h3 h2
    left
    rw [← dd', h4, dd]
  · exact Or.inr (h.split_unique hyS hB hBB hyB hA' hB' h1)

theorem shape_split (h : IsCladogram S T) (hA : A ∈ T) (hB : S \ A ∈ T) :
    shape S T = shape A T △ shape (S \ A) T ∨ shape S T = shape (S \ A) T △ shape A T := by
  have hp : ∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T := ⟨A, hA, h.subset A hA, hB⟩
  have hc := hp.choose_spec
  have e := shape_choose h.nonempty hp
  rcases h.split_cases hA hB hc.1 hc.2.2 with h1 | h1
  · left
    rw [e, h1]
  · right
    rw [e, h1, Finset.sdiff_sdiff_eq_self (h.subset A hA)]

/-- A cladogram with `n + 1` leaves has `n` inner nodes. -/
theorem numNodes_shape (n : ℕ) : ∀ {S : Finset α} {T : Finset (Finset α)}, IsCladogram S T →
    S.card = n + 1 → (shape S T).numNodes = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S T h hS
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < S.card by omega)
  by_cases hne : S = {x}
  · have hc : S.card = 1 := by rw [hne, card_singleton]
    rw [shape_of_card h.nonempty hc.le, BinaryTree.numNodes]
    omega
  · obtain ⟨A, -, hA, hB⟩ := h.exists_split hx hne
    have n1 := card_pos.2 (h.nonempty A hA)
    have n2 := card_pos.2 (h.nonempty _ hB)
    have n3 := card_sdiff_add_card_eq_card (h.subset A hA)
    have a1 : (shape A T).numNodes = A.card - 1 := by
      rw [← shape_low]
      exact ih _ (by omega) (h.isCladogram_low hA) (by omega)
    have a2 : (shape (S \ A) T).numNodes = (S \ A).card - 1 := by
      rw [← shape_low]
      exact ih _ (by omega) (h.isCladogram_low hB) (by omega)
    rcases shape_split h hA hB with e | e
    · rw [e, numNodes_node, a1, a2]
      omega
    · rw [e, numNodes_node, a1, a2]
      omega

theorem shape_mem_trees {a : ℕ} (h : IsCladogram A T) (hA : A.card = a + 1) :
    shape A T ∈ trees a :=
  BinaryTree.mem_treesOfNumNodesEq.2 (numNodes_shape a h hA)

end Split

section Invariant

variable {S A : Finset α} {T T₁ T₂ : Finset (Finset α)} {ψ : BinaryTree Unit → ℝ}

theorem SwapInvariant.left (hψ : SwapInvariant ψ) (r : BinaryTree Unit) :
    SwapInvariant fun l => ψ (l △ r) := fun _ _ h => hψ _ _ (Swap.left r h)

theorem SwapInvariant.right (hψ : SwapInvariant ψ) (l : BinaryTree Unit) :
    SwapInvariant fun r => ψ (l △ r) := fun _ _ h => hψ _ _ (Swap.right l h)

/-- The value of `ψ` from a split into two clusters. -/
theorem psi_shape_split (hψ : SwapInvariant ψ) (h : IsCladogram S T) (hA : A ∈ T)
    (hB : S \ A ∈ T) : ψ (shape S T) = ψ (shape A T △ shape (S \ A) T) := by
  rcases shape_split h hA hB with e | e
  · rw [e]
  · rw [e]
    exact hψ _ _ (Swap.root _ _)

/-- **The value of `ψ` for a cladogram that is put together from two halves.** -/
theorem psi_shape_join (hψ : SwapInvariant ψ) (hA : A ⊆ S) (n₁ : A.Nonempty)
    (n₂ : (S \ A).Nonempty) (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) :
    ψ (shape S (insert S (T₁ ∪ T₂))) = ψ (shape A T₁ △ shape (S \ A) T₂) := by
  have e1 : shape A (insert S (T₁ ∪ T₂)) = shape A T₁ := by
    rw [← shape_low A (insert S (T₁ ∪ T₂)), low_join_left h₁ h₂ n₂]
  have e2 : shape (S \ A) (insert S (T₁ ∪ T₂)) = shape (S \ A) T₂ := by
    rw [← shape_low (S \ A) (insert S (T₁ ∪ T₂)), low_join_right h₁ hA n₁ Subset.rfl, low_self h₂]
  rw [psi_shape_split hψ (isCladogram_join hA h₁ h₂ n₁ n₂)
    (mem_insert_of_mem (mem_union_left _ (h₁.self_mem n₁)))
    (mem_insert_of_mem (mem_union_right _ (h₂.self_mem n₂))), e1, e2]

end Invariant

end SlowWalksOnTriangulations
