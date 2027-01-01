/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks
public import ColdIsingBox.Ising.Walls.Count

/-!
# Walls stay near the infinite wall

Two general facts for the count of blocks.  A linked finite set has small diameter, and in a group
every wall is near the first one.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

/-- **A linked finite set has small diameter**: if `f` changes by at most one along a link, its
values on the set differ by less than the number of elements. -/
theorem abs_sub_lt_card {α : Type*} (w : Finset α) (R : α → α → Prop) (f : α → ℤ)
    (step : ∀ a b, R a b → |f a - f b| ≤ 1) {p q : α} (hp : p ∈ w)
    (path : Relation.ReflTransGen (fun a b ↦ R a b ∧ b ∈ w) p q) :
    |f p - f q| < w.card := by
  have mem : ∀ z, Relation.ReflTransGen (fun a b ↦ R a b ∧ b ∈ w) p z →
      ∀ t : ℤ, (f p ≤ t ∧ t ≤ f z ∨ f z ≤ t ∧ t ≤ f p) → t ∈ w.image f := by
    intro z h
    induction h with
    | refl =>
      intro t ht
      exact mem_image.2 ⟨p, hp, by omega⟩
    | @tail b c _ l ih =>
      intro t ht
      have := abs_le.1 (step b c l.1)
      by_cases e : t = f c
      · exact mem_image.2 ⟨c, l.2, e.symm⟩
      · exact ih t (by omega)
  have sub : Finset.Icc (min (f p) (f q)) (max (f p) (f q)) ⊆ w.image f := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    exact mem q path t (by omega)
  have c := (card_le_card sub).trans card_image_le
  rw [Int.card_Icc] at c
  have := abs_cases (f p - f q)
  omega

/-- Two pieces with a common vertex have base cells which differ by at most one. -/
theorem abs_base_sub_le {S : Set (Piece 2)} {p q : Piece 2} (h : Walls.Linked S p q)
    (i : Fin 2) : |Walls.base p i - Walls.base q i| ≤ 1 := by
  obtain ⟨-, -, v, hp, hq⟩ := h
  have a := Walls.base_le hp i
  have b := Walls.base_le hq i
  rw [abs_le]
  omega

variable {ι : Type*}

/-- **In a group every wall is near the first one.** -/
theorem near_of_group (B : Finset ι) (n : ι → Cell 2 → ℕ) {b₀ : ι} (h₀ : b₀ ∈ B)
    (chain : ∀ c ∈ B, Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ c) (D M : ℕ)
    (diam : ∀ c ∈ B, c ≠ b₀ → ∀ u u', n c u ≠ 0 → n c u' ≠ 0 → Groups.gap u u' ≤ D)
    (hM : ∀ u, Groups.root 2 (Groups.load n B u) ≤ M) :
    ∀ c ∈ B, ∀ u, n c u ≠ 0 →
      ∃ u₀, n b₀ u₀ ≠ 0 ∧ Groups.gap u u₀ ≤ (B.card - 1) * (D + 2 * M) := by
  have main : ∀ m : ℕ, ∃ S ⊆ B, b₀ ∈ S ∧ (S = B ∨ m + 1 ≤ S.card) ∧
      ∀ c ∈ S, ∀ u, n c u ≠ 0 →
        ∃ u₀, n b₀ u₀ ≠ 0 ∧ Groups.gap u u₀ ≤ (S.card - 1) * (D + 2 * M) := by
    intro m
    induction m with
    | zero =>
      refine ⟨{b₀}, singleton_subset_iff.2 h₀, mem_singleton_self _, Or.inr (by simp),
        fun c hc u hu ↦ ?_⟩
      rw [mem_singleton.1 hc] at hu
      refine ⟨u, hu, ?_⟩
      rw [Groups.gap_self]
      exact Nat.zero_le _
    | succ m ih =>
      obtain ⟨S, sub, b0S, size, prop⟩ := ih
      by_cases all : S = B
      · exact ⟨S, sub, b0S, Or.inl all, prop⟩
      have big : m + 1 ≤ S.card := size.resolve_left all
      obtain ⟨c, cB, cS⟩ : ∃ c ∈ B, c ∉ S := by
        by_contra h
        push Not at h
        exact all (Subset.antisymm sub h)
      have exit : ∀ z, Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ z → z ∉ S →
          ∃ b ∈ S, ∃ c' ∉ S, Groups.Link n (Groups.root 2) B b c' := by
        intro z h
        induction h with
        | refl => exact fun h ↦ absurd b0S h
        | @tail b c _ l ih' =>
          intro hc
          by_cases hb : b ∈ S
          · exact ⟨b, hb, c, hc, l⟩
          · exact ih' hb
      obtain ⟨b, bS, c', c'S, l⟩ := exit c (chain c cB) cS
      obtain ⟨-, c'B, u, u', nu, nu', d⟩ := l
      have ne : c' ≠ b₀ := fun e ↦ c'S (e ▸ b0S)
      have card : (insert c' S).card = S.card + 1 := card_insert_of_notMem c'S
      refine ⟨insert c' S, insert_subset c'B sub, mem_insert_of_mem b0S,
        Or.inr (by omega), fun e he x hx ↦ ?_⟩
      have step : (insert c' S).card - 1 = (S.card - 1) + 1 := by omega
      rw [step, add_mul, one_mul]
      rcases mem_insert.1 he with ee | ee
      · rw [ee] at hx
        obtain ⟨u₀, n0, g0⟩ := prop b bS u nu
        refine ⟨u₀, n0, ?_⟩
        have g1 := diam c' c'B ne x u' hx nu'
        have g2 : Groups.gap u' u ≤ 2 * M := by
          have a := hM u
          have a' := hM u'
          have : dist u' u ≤ (2 * M : ℕ) := by
            rw [dist_comm]
            push_cast
            linarith
          rw [Groups.dist_eq_gap] at this
          exact_mod_cast this
        have tri : Groups.gap x u₀ ≤ Groups.gap x u' + Groups.gap u' u + Groups.gap u u₀ := by
          have := dist_triangle4 x u' u u₀
          simp only [Groups.dist_eq_gap] at this
          exact_mod_cast this
        omega
      · obtain ⟨u₀, n0, g0⟩ := prop e ee x hx
        exact ⟨u₀, n0, by omega⟩
  obtain ⟨S, sub, -, size, prop⟩ := main B.card
  have all : S = B := by
    refine size.resolve_right fun h ↦ ?_
    have := card_le_card sub
    omega
  rw [all] at prop
  exact prop

end ColdIsing.Stepped
