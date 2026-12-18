/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Statements
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Tactic.Linarith

/-!
# Triangulations and plane binary trees

The inner nodes of a plane binary tree with `m` inner nodes are written as chords of the polygon
with the corners `0, …, m + 1`: a node whose branch covers the leaves from `a` to `b - 1` becomes the
chord `(a, b)`. This gives every triangulation exactly once.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

/-- The inner nodes of `t` as chords, when the first leaf of `t` is the side `(i, i + 1)`. The node
at the root gives the chord `(i, i + m + 1)`. -/
def chords : BinaryTree Unit → ℕ → Finset (ℕ × ℕ)
  | .nil, _ => ∅
  | .node _ l r, i =>
    insert (i, i + l.numNodes + r.numNodes + 2) (chords l i ∪ chords r (i + l.numNodes + 1))

theorem numNodes_node (l r : BinaryTree Unit) :
    (l △ r).numNodes = l.numNodes + r.numNodes + 1 := rfl

theorem node_inj {a b c d : BinaryTree Unit} (h : a △ b = c △ d) : a = c ∧ b = d :=
  (BinaryTree.node.inj h).2

theorem eq_nil_of_numNodes {t : BinaryTree Unit} (h : t.numNodes = 0) : t = .nil := by
  cases t with
  | nil => rfl
  | node u l r => simp [BinaryTree.numNodes] at h

theorem exists_node_of_numNodes {t : BinaryTree Unit} (h : 0 < t.numNodes) :
    ∃ l r : BinaryTree Unit, t = l △ r := by
  cases t with
  | nil => simp [BinaryTree.numNodes] at h
  | node u l r => exact ⟨l, r, rfl⟩

theorem mem_chords_node {l r : BinaryTree Unit} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ chords (l △ r) i ↔ c = (i, i + l.numNodes + r.numNodes + 2) ∨ c ∈ chords l i ∨
      c ∈ chords r (i + l.numNodes + 1) := by
  rw [chords, mem_insert, mem_union]

theorem chords_bounds (t : BinaryTree Unit) : ∀ (i : ℕ) (c : ℕ × ℕ), c ∈ chords t i →
    i ≤ c.1 ∧ c.1 + 2 ≤ c.2 ∧ c.2 ≤ i + t.numNodes + 1 := by
  induction t using BinaryTree.unitRecOn with
  | base => intro i c hc; simp [chords] at hc
  | ind l r ihl ihr =>
    intro i c hc
    rw [numNodes_node]
    rcases mem_chords_node.1 hc with rfl | hc | hc
    · dsimp only
      omega
    · have := ihl i c hc
      omega
    · have := ihr _ c hc
      omega

theorem root_mem_chords {t : BinaryTree Unit} (h : 0 < t.numNodes) (i : ℕ) :
    (i, i + t.numNodes + 1) ∈ chords t i := by
  obtain ⟨l, r, rfl⟩ := exists_node_of_numNodes h
  rw [mem_chords_node, numNodes_node]
  refine Or.inl (Prod.ext rfl ?_)
  dsimp only
  omega

theorem chords_noncrossing (t : BinaryTree Unit) : ∀ (i : ℕ) (c d : ℕ × ℕ), c ∈ chords t i →
    d ∈ chords t i → ¬Cross c d := by
  induction t using BinaryTree.unitRecOn with
  | base => intro i c d hc; simp [chords] at hc
  | ind l r ihl ihr =>
    intro i c d hc hd
    have bc := chords_bounds _ i c hc
    have bd := chords_bounds _ i d hd
    rw [numNodes_node] at bc bd
    rcases mem_chords_node.1 hc with rfl | hc | hc
    · unfold Cross
      dsimp only at bc ⊢
      omega
    · rcases mem_chords_node.1 hd with rfl | hd | hd
      · unfold Cross
        dsimp only at bd ⊢
        omega
      · exact ihl i c d hc hd
      · have h1 := chords_bounds _ _ c hc
        have h2 := chords_bounds _ _ d hd
        unfold Cross
        omega
    · rcases mem_chords_node.1 hd with rfl | hd | hd
      · unfold Cross
        dsimp only at bd ⊢
        omega
      · have h1 := chords_bounds _ _ c hc
        have h2 := chords_bounds _ _ d hd
        unfold Cross
        omega
      · exact ihr _ c d hc hd

theorem chords_maximal (t : BinaryTree Unit) : ∀ (i : ℕ) (d : ℕ × ℕ), i ≤ d.1 → d.1 + 2 ≤ d.2 →
    d.2 ≤ i + t.numNodes + 1 → (∀ c ∈ chords t i, ¬Cross c d) → d ∈ chords t i := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    intro i d h1 h2 h3
    simp only [BinaryTree.numNodes] at h3
    omega
  | ind l r ihl ihr =>
    intro i d h1 h2 h3 h4
    rw [numNodes_node] at h3
    rw [mem_chords_node]
    by_cases ha : d.2 ≤ i + l.numNodes + 1
    · exact Or.inr (Or.inl (ihl i d h1 h2 ha fun c hc =>
        h4 c (mem_chords_node.2 (Or.inr (Or.inl hc)))))
    by_cases hb : i + l.numNodes + 1 ≤ d.1
    · exact Or.inr (Or.inr (ihr _ d hb h2 (by omega) fun c hc =>
        h4 c (mem_chords_node.2 (Or.inr (Or.inr hc)))))
    by_cases hc : d.1 = i
    · by_cases he : d.2 = i + l.numNodes + r.numNodes + 2
      · exact Or.inl (Prod.ext hc he)
      · exfalso
        have hr : 0 < r.numNodes := by omega
        refine h4 _ (mem_chords_node.2 (Or.inr (Or.inr (root_mem_chords hr _)))) (Or.inr ?_)
        dsimp only
        omega
    · exfalso
      have hl : 0 < l.numNodes := by omega
      refine h4 _ (mem_chords_node.2 (Or.inr (Or.inl (root_mem_chords hl _)))) (Or.inl ?_)
      dsimp only
      omega

theorem card_chords (t : BinaryTree Unit) : ∀ i : ℕ, (chords t i).card = t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => intro i; simp [chords]
  | ind l r ihl ihr =>
    intro i
    have h1 : (i, i + l.numNodes + r.numNodes + 2) ∉
        chords l i ∪ chords r (i + l.numNodes + 1) := by
      intro h
      rcases mem_union.1 h with h | h
      · have := chords_bounds _ _ _ h
        dsimp only at this
        omega
      · have := chords_bounds _ _ _ h
        dsimp only at this
        omega
    have h2 : Disjoint (chords l i) (chords r (i + l.numNodes + 1)) := by
      rw [disjoint_left]
      intro c hc hc'
      have b1 := chords_bounds _ _ _ hc
      have b2 := chords_bounds _ _ _ hc'
      omega
    rw [chords, card_insert_of_notMem h1, card_union_of_disjoint h2, ihl, ihr, numNodes_node]

theorem chords_left (l r : BinaryTree Unit) (i : ℕ) :
    (chords (l △ r) i).filter (fun c => c.2 ≤ i + l.numNodes + 1) = chords l i := by
  ext c
  rw [mem_filter, mem_chords_node]
  constructor
  · rintro ⟨rfl | h | h, h2⟩
    · dsimp only at h2
      omega
    · exact h
    · have := chords_bounds _ _ _ h
      omega
  · intro h
    exact ⟨Or.inr (Or.inl h), (chords_bounds _ _ _ h).2.2⟩

theorem chords_right (l r : BinaryTree Unit) (i : ℕ) :
    (chords (l △ r) i).filter (fun c => i + l.numNodes + 1 ≤ c.1) =
      chords r (i + l.numNodes + 1) := by
  ext c
  rw [mem_filter, mem_chords_node]
  constructor
  · rintro ⟨rfl | h | h, h2⟩
    · dsimp only at h2
      omega
    · have := chords_bounds _ _ _ h
      omega
    · exact h
  · intro h
    exact ⟨Or.inr (Or.inr h), (chords_bounds _ _ _ h).1⟩

/-- The chord from the first corner to the apex of the left branch does not occur in a tree whose
left branch is smaller. -/
theorem numNodes_left_le {l r l' r' : BinaryTree Unit} {i : ℕ}
    (hn : l.numNodes + r.numNodes = l'.numNodes + r'.numNodes)
    (h : chords (l' △ r') i ⊆ chords (l △ r) i) : l'.numNodes ≤ l.numNodes := by
  by_contra hlt
  have hl' : 0 < l'.numNodes := by omega
  have h1 := h (mem_chords_node.2 (Or.inr (Or.inl (root_mem_chords hl' i))))
  rcases mem_chords_node.1 h1 with h1 | h1 | h1
  · have := congrArg Prod.snd h1
    dsimp only at this
    omega
  · have := chords_bounds _ _ _ h1
    dsimp only at this
    omega
  · have := chords_bounds _ _ _ h1
    dsimp only at this
    omega

theorem chords_inj (t : BinaryTree Unit) : ∀ (t' : BinaryTree Unit) (i : ℕ),
    t.numNodes = t'.numNodes → chords t i = chords t' i → t = t' := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    intro t' i hn _
    exact (eq_nil_of_numNodes hn.symm).symm
  | ind l r ihl ihr =>
    intro t' i hn h
    obtain ⟨l', r', rfl⟩ := exists_node_of_numNodes (t := t') (by rw [← hn, numNodes_node]; omega)
    rw [numNodes_node, numNodes_node] at hn
    have hl : l.numNodes = l'.numNodes :=
      le_antisymm (numNodes_left_le (by omega) h.le) (numNodes_left_le (by omega) h.ge)
    have e1 : l = l' := by
      refine ihl l' i hl ?_
      rw [← chords_left l r i, ← chords_left l' r' i, h, hl]
    have e2 : r = r' := by
      refine ihr r' (i + l.numNodes + 1) (by omega) ?_
      rw [← chords_right l r i, h, hl, chords_right l' r' i]
    rw [e1, e2]

/-- Every maximal set of chords without crossings comes from a tree. -/
theorem exists_tree (n : ℕ) : ∀ (i : ℕ) (S : Finset (ℕ × ℕ)),
    (∀ c ∈ S, i ≤ c.1 ∧ c.1 + 2 ≤ c.2 ∧ c.2 ≤ i + n + 1) →
    (∀ c ∈ S, ∀ d ∈ S, ¬Cross c d) →
    (∀ d : ℕ × ℕ, i ≤ d.1 → d.1 + 2 ≤ d.2 → d.2 ≤ i + n + 1 → (∀ c ∈ S, ¬Cross c d) → d ∈ S) →
    ∃ t : BinaryTree Unit, t.numNodes = n ∧ chords t i = S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i S hb hx hm
  rcases n with _ | n
  · refine ⟨.nil, rfl, ?_⟩
    symm
    rw [chords, eq_empty_iff_forall_notMem]
    intro c hc
    have := hb c hc
    omega
  have hroot : (i, i + n + 2) ∈ S := by
    refine hm _ le_rfl ?_ ?_ fun c hc => ?_
    · dsimp only
      omega
    · dsimp only
      omega
    · have := hb c hc
      unfold Cross
      dsimp only
      omega
  -- the apex of the triangle at the root
  obtain ⟨k, hkK, hkmax⟩ := exists_max_image
    ((range (i + n + 2)).filter fun b => b = i + 1 ∨ (i, b) ∈ S) id
    ⟨i + 1, by rw [mem_filter, mem_range]; exact ⟨by omega, Or.inl rfl⟩⟩
  rw [mem_filter, mem_range] at hkK
  obtain ⟨hkj, hk⟩ := hkK
  have hmax : ∀ b, b < i + n + 2 → (b = i + 1 ∨ (i, b) ∈ S) → b ≤ k := fun b h1 h2 =>
    hkmax b (by rw [mem_filter, mem_range]; exact ⟨h1, h2⟩)
  have hik : i + 1 ≤ k := hmax (i + 1) (by omega) (Or.inl rfl)
  have hsplit : ∀ c ∈ S, c = (i, i + n + 2) ∨ c.2 ≤ k ∨ k ≤ c.1 := by
    intro c hc
    have b := hb c hc
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    by_cases h4 : c.1 = i
    · by_cases h5 : c.2 = i + n + 2
      · exact h1 (Prod.ext h4 h5)
      · have h6 : (i, c.2) ∈ S := by rw [← h4]; exact hc
        have := hmax c.2 (by omega) (Or.inr h6)
        omega
    · rcases hk with hk | hk
      · omega
      · refine hx _ hk c hc (Or.inl ?_)
        dsimp only
        omega
  obtain ⟨a, rfl⟩ : ∃ a, k = i + a + 1 := ⟨k - i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  obtain ⟨l, hl, hlS⟩ := ih a (by omega) i (S.filter fun c => c.2 ≤ i + a + 1)
    (fun c hc => by
      rw [mem_filter] at hc
      have := hb c hc.1
      omega)
    (fun c hc d hd => hx c (mem_filter.1 hc).1 d (mem_filter.1 hd).1)
    (fun d h1 h2 h3 h4 => by
      rw [mem_filter]
      refine ⟨hm d h1 h2 (by omega) fun c hc => ?_, h3⟩
      rcases hsplit c hc with rfl | h | h
      · unfold Cross
        dsimp only
        omega
      · exact h4 c (mem_filter.2 ⟨hc, h⟩)
      · have := hb c hc
        unfold Cross
        omega)
  obtain ⟨r, hr, hrS⟩ := ih b (by omega) (i + a + 1) (S.filter fun c => i + a + 1 ≤ c.1)
    (fun c hc => by
      rw [mem_filter] at hc
      have := hb c hc.1
      omega)
    (fun c hc d hd => hx c (mem_filter.1 hc).1 d (mem_filter.1 hd).1)
    (fun d h1 h2 h3 h4 => by
      rw [mem_filter]
      refine ⟨hm d (by omega) h2 (by omega) fun c hc => ?_, h1⟩
      rcases hsplit c hc with rfl | h | h
      · unfold Cross
        dsimp only
        omega
      · have := hb c hc
        unfold Cross
        omega
      · exact h4 c (mem_filter.2 ⟨hc, h⟩))
  have hab : i + (a + b) + 2 = i + a + b + 2 := by omega
  rw [hab] at hroot hsplit
  refine ⟨l △ r, by rw [numNodes_node, hl, hr], ?_⟩
  ext c
  rw [mem_chords_node, hl, hr, hlS, hrS, mem_filter, mem_filter]
  constructor
  · rintro (rfl | h | h)
    · exact hroot
    · exact h.1
    · exact h.1
  · intro hc
    rcases hsplit c hc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hc, h⟩)
    · exact Or.inr (Or.inr ⟨hc, h⟩)

theorem isTriangulation_chords {m : ℕ} {t : BinaryTree Unit} (ht : t.numNodes = m) :
    IsTriangulation (m + 2) ((chords t 0).erase (0, m + 1)) where
  subset := by
    intro c hc
    rw [mem_erase] at hc
    have b := chords_bounds _ _ _ hc.2
    rw [ht] at b
    rw [diagonals, mem_filter, mem_product, mem_range, mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, fun h => hc.1 (Prod.ext h.1 ?_)⟩
    dsimp only
    omega
  noncrossing := fun c hc d hd =>
    chords_noncrossing t 0 c d (mem_of_mem_erase hc) (mem_of_mem_erase hd)
  maximal := by
    intro d hd h
    rw [diagonals, mem_filter, mem_product, mem_range, mem_range] at hd
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hd
    rw [mem_erase]
    refine ⟨fun e => h4 ?_, chords_maximal t 0 d (Nat.zero_le _) h3 (by omega) fun c hc => ?_⟩
    · rw [e]
      exact ⟨rfl, rfl⟩
    · by_cases e : c = (0, m + 1)
      · rw [e]
        unfold Cross
        dsimp only
        omega
      · exact h c (mem_erase.2 ⟨e, hc⟩)

/-- The triangulation that belongs to a tree. -/
def toTriangulation (m : ℕ) (t : {t // t ∈ BinaryTree.treesOfNumNodesEq m}) :
    Triangulation (m + 2) :=
  ⟨(chords t.1 0).erase (0, m + 1),
    isTriangulation_chords (BinaryTree.mem_treesOfNumNodesEq.1 t.2)⟩

theorem root_mem {m : ℕ} (hm : 1 ≤ m) {t : BinaryTree Unit} (ht : t.numNodes = m) :
    (0, m + 1) ∈ chords t 0 := by
  have := root_mem_chords (t := t) (by omega) 0
  rwa [ht, zero_add] at this

theorem toTriangulation_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (toTriangulation m) := by
  constructor
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
    rw [BinaryTree.mem_treesOfNumNodesEq] at ht ht'
    have h1 : (chords t 0).erase (0, m + 1) = (chords t' 0).erase (0, m + 1) :=
      congrArg Subtype.val h
    have h2 : chords t 0 = chords t' 0 := by
      rw [← insert_erase (root_mem hm ht), h1, insert_erase (root_mem hm ht')]
    exact Subtype.ext (chords_inj t t' 0 (by rw [ht, ht']) h2)
  · rintro ⟨T, hT⟩
    have hbT : ∀ c ∈ T, c.1 + 2 ≤ c.2 ∧ c.2 ≤ m + 1 ∧ ¬(c.1 = 0 ∧ c.2 + 1 = m + 2) := by
      intro c hc
      have := hT.subset hc
      rw [diagonals, mem_filter, mem_product, mem_range, mem_range] at this
      exact ⟨this.2.1, by omega, this.2.2⟩
    obtain ⟨t, ht, htS⟩ := exists_tree m 0 (insert (0, m + 1) T)
      (fun c hc => by
        rcases mem_insert.1 hc with rfl | hc
        · dsimp only
          omega
        · have := hbT c hc
          omega)
      (fun c hc d hd => by
        rcases mem_insert.1 hc with rfl | hc
        · rcases mem_insert.1 hd with rfl | hd
          · unfold Cross
            dsimp only
            omega
          · have := hbT d hd
            unfold Cross
            dsimp only
            omega
        · rcases mem_insert.1 hd with rfl | hd
          · have := hbT c hc
            unfold Cross
            dsimp only
            omega
          · exact hT.noncrossing c hc d hd)
      (fun d h1 h2 h3 h4 => by
        by_cases e : d = (0, m + 1)
        · exact mem_insert.2 (Or.inl e)
        · refine mem_insert.2 (Or.inr (hT.maximal d ?_ fun c hc => h4 c (mem_insert_of_mem hc)))
          rw [diagonals, mem_filter, mem_product, mem_range, mem_range]
          refine ⟨⟨by omega, by omega⟩, h2, fun h => e (Prod.ext h.1 ?_)⟩
          dsimp only
          omega)
    refine ⟨⟨t, BinaryTree.mem_treesOfNumNodesEq.2 ht⟩, Subtype.ext ?_⟩
    change (chords t 0).erase (0, m + 1) = T
    rw [htS, erase_insert]
    intro h
    exact (hbT _ h).2.2 ⟨rfl, rfl⟩

/-- Trees with `m` inner nodes are the triangulations of the polygon with `m + 2` corners. -/
noncomputable def treeEquiv (m : ℕ) (hm : 1 ≤ m) :
    {t // t ∈ BinaryTree.treesOfNumNodesEq m} ≃ Triangulation (m + 2) :=
  Equiv.ofBijective (toTriangulation m) (toTriangulation_bijective hm)

theorem isFlip_iff {m : ℕ} (hm : 1 ≤ m) (t t' : {t // t ∈ BinaryTree.treesOfNumNodesEq m}) :
    IsFlip (treeEquiv m hm t) (treeEquiv m hm t') ↔
      (chords t.1 0 \ chords t'.1 0).card = 1 := by
  have ht := BinaryTree.mem_treesOfNumNodesEq.1 t.2
  have ht' := BinaryTree.mem_treesOfNumNodesEq.1 t'.2
  have key : ∀ A B : Finset (ℕ × ℕ), (0, m + 1) ∈ B →
      A.erase (0, m + 1) \ B.erase (0, m + 1) = A \ B := by
    intro A B hB
    ext c
    simp only [mem_sdiff, mem_erase, not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h3 h1⟩
    · rintro ⟨h1, h2⟩
      have hc : c ≠ (0, m + 1) := fun e => h2 (e ▸ hB)
      exact ⟨⟨hc, h1⟩, fun _ => h2⟩
  have e1 : (treeEquiv m hm t).1 \ (treeEquiv m hm t').1 = chords t.1 0 \ chords t'.1 0 :=
    key _ _ (root_mem hm ht')
  have e2 : (treeEquiv m hm t').1 \ (treeEquiv m hm t).1 = chords t'.1 0 \ chords t.1 0 :=
    key _ _ (root_mem hm ht)
  have e3 : (chords t.1 0 \ chords t'.1 0).card = (chords t'.1 0 \ chords t.1 0).card :=
    card_sdiff_comm (by rw [card_chords, card_chords, ht, ht'])
  unfold IsFlip
  rw [e1, e2, ← e3, and_self_iff]

end SlowWalksOnTriangulations
