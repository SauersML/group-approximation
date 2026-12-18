/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Geometry

/-!
# Flips are rotations

The trees that belong to the flips of a triangulation are the rotations of its tree. A tree with
`m ≥ 1` inner nodes has exactly `m - 1` of them, and rotations connect all trees of the same size.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

/-- Rotation at the root to the right: `(a △ b) △ r` becomes `a △ (b △ r)`. -/
def rotL : BinaryTree Unit → BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil, _ => ∅
  | .node _ a b, r => {a △ (b △ r)}

/-- Rotation at the root to the left: `l △ (b △ c)` becomes `(l △ b) △ c`. -/
def rotR : BinaryTree Unit → BinaryTree Unit → Finset (BinaryTree Unit)
  | _, .nil => ∅
  | l, .node _ b c => {(l △ b) △ c}

/-- All rotations of a tree. -/
def nb : BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil => ∅
  | .node _ l r =>
    (nb l).image (fun x => x △ r) ∪ (nb r).image (fun x => l △ x) ∪ rotL l r ∪ rotR l r

theorem mem_rotL {l r x : BinaryTree Unit} :
    x ∈ rotL l r ↔ ∃ a b : BinaryTree Unit, l = a △ b ∧ x = a △ (b △ r) := by
  cases l with
  | nil => simp [rotL]
  | node u a b =>
    rw [rotL, mem_singleton]
    constructor
    · intro h
      exact ⟨a, b, rfl, h⟩
    · rintro ⟨a', b', h, rfl⟩
      obtain ⟨h1, h2⟩ := node_inj h
      rw [h1, h2]

theorem mem_rotR {l r x : BinaryTree Unit} :
    x ∈ rotR l r ↔ ∃ b c : BinaryTree Unit, r = b △ c ∧ x = (l △ b) △ c := by
  cases r with
  | nil => simp [rotR]
  | node u b c =>
    rw [rotR, mem_singleton]
    constructor
    · intro h
      exact ⟨b, c, rfl, h⟩
    · rintro ⟨b', c', h, rfl⟩
      obtain ⟨h1, h2⟩ := node_inj h
      rw [h1, h2]

theorem mem_nb_node {l r x : BinaryTree Unit} :
    x ∈ nb (l △ r) ↔ (∃ y ∈ nb l, y △ r = x) ∨ (∃ y ∈ nb r, l △ y = x) ∨
      x ∈ rotL l r ∨ x ∈ rotR l r := by
  rw [nb, mem_union, mem_union, mem_union, mem_image, mem_image, or_assoc, or_assoc]

theorem numNodes_of_mem_nb (t : BinaryTree Unit) : ∀ x ∈ nb t, x.numNodes = t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => intro x hx; simp [nb] at hx
  | ind l r ihl ihr =>
    intro x hx
    rcases mem_nb_node.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | hx | hx
    · rw [numNodes_node, numNodes_node, ihl y hy]
    · rw [numNodes_node, numNodes_node, ihr y hy]
    · obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 hx
      simp only [numNodes_node]
      omega
    · obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 hx
      simp only [numNodes_node]
      omega

/-- The case of a flip that makes the left branch larger. -/
theorem flip_rotR {l r l' r' : BinaryTree Unit} (i : ℕ)
    (hn : l.numNodes + r.numNodes = l'.numNodes + r'.numNodes) (hlt : l.numNodes < l'.numNodes) :
    (chords (l △ r) i \ chords (l' △ r') i).card = 1 ↔ (l' △ r') ∈ rotR l r := by
  have hr : 0 < r.numNodes := by omega
  obtain ⟨b, c, rfl⟩ := exists_node_of_numNodes hr
  rw [numNodes_node] at hn
  -- the chord that has to go
  have hold : (i + l.numNodes + 1, i + l.numNodes + 1 + b.numNodes + c.numNodes + 2) ∈
      chords (l △ (b △ c)) i :=
    mem_chords_node.2 (Or.inr (Or.inr (mem_chords_node.2 (Or.inl rfl))))
  constructor
  · intro h
    obtain ⟨x, hx⟩ := card_eq_one.1 h
    have hnot : (i + l.numNodes + 1, i + l.numNodes + 1 + b.numNodes + c.numNodes + 2) ∉
        chords (l' △ r') i := by
      intro hin
      rcases mem_chords_node.1 hin with h1 | h1 | h1
      · have := congrArg Prod.fst h1
        dsimp only at this
        omega
      · have := chords_bounds _ _ _ h1
        dsimp only at this
        omega
      · have := chords_bounds _ _ _ h1
        dsimp only at this
        omega
    have hxe : (i + l.numNodes + 1, i + l.numNodes + 1 + b.numNodes + c.numNodes + 2) = x := by
      have := mem_sdiff.2 ⟨hold, hnot⟩
      rw [hx, mem_singleton] at this
      exact this
    have hkeep : ∀ d ∈ chords (l △ (b △ c)) i,
        d ≠ (i + l.numNodes + 1, i + l.numNodes + 1 + b.numNodes + c.numNodes + 2) →
        d ∈ chords (l' △ r') i := by
      intro d hd hne
      by_contra hcon
      have := mem_sdiff.2 ⟨hd, hcon⟩
      rw [hx, mem_singleton] at this
      exact hne (this.trans hxe.symm)
    have hB : ∀ d ∈ chords b (i + l.numNodes + 1), d ∈ chords (l △ (b △ c)) i := fun d hd =>
      mem_chords_node.2 (Or.inr (Or.inr (mem_chords_node.2 (Or.inr (Or.inl hd)))))
    have hC : ∀ d ∈ chords c (i + l.numNodes + 1 + b.numNodes + 1),
        d ∈ chords (l △ (b △ c)) i := fun d hd =>
      mem_chords_node.2 (Or.inr (Or.inr (mem_chords_node.2 (Or.inr (Or.inr hd)))))
    -- the apex of the right branch is the apex of the new triangulation
    have hsize : l'.numNodes = l.numNodes + b.numNodes + 1 := by
      rcases lt_trichotomy l'.numNodes (l.numNodes + b.numNodes + 1) with h1 | h1 | h1
      · exfalso
        have hb : 0 < b.numNodes := by omega
        have h2 := hkeep _ (hB _ (root_mem_chords hb _)) (by
          intro e
          have := congrArg Prod.snd e
          dsimp only at this
          omega)
        rcases mem_chords_node.1 h2 with h3 | h3 | h3
        · have := congrArg Prod.fst h3
          dsimp only at this
          omega
        · have := chords_bounds _ _ _ h3
          dsimp only at this
          omega
        · have := chords_bounds _ _ _ h3
          dsimp only at this
          omega
      · exact h1
      · exfalso
        have hc : 0 < c.numNodes := by omega
        have h2 := hkeep _ (hC _ (root_mem_chords hc _)) (by
          intro e
          have := congrArg Prod.fst e
          dsimp only at this
          omega)
        rcases mem_chords_node.1 h2 with h3 | h3 | h3
        · have := congrArg Prod.fst h3
          dsimp only at this
          omega
        · have := chords_bounds _ _ _ h3
          dsimp only at this
          omega
        · have := chords_bounds _ _ _ h3
          dsimp only at this
          omega
    have hsub : chords ((l △ b) △ c) i ⊆ chords (l' △ r') i := by
      intro d hd
      rcases mem_chords_node.1 hd with rfl | hd | hd
      · rw [mem_chords_node, numNodes_node]
        refine Or.inl (Prod.ext rfl ?_)
        dsimp only
        omega
      · rcases mem_chords_node.1 hd with rfl | hd | hd
        · have h1 := root_mem_chords (t := l') (by omega) i
          rw [mem_chords_node]
          right
          left
          rw [hsize, show i + (l.numNodes + b.numNodes + 1) + 1 =
            i + l.numNodes + b.numNodes + 2 by omega] at h1
          exact h1
        · refine hkeep d (mem_chords_node.2 (Or.inr (Or.inl hd))) fun e => ?_
          have := chords_bounds _ _ _ hd
          rw [e] at this
          dsimp only at this
          omega
        · refine hkeep d (hB d hd) fun e => ?_
          have := chords_bounds _ _ _ hd
          rw [e] at this
          dsimp only at this
          omega
      · have hd' : d ∈ chords c (i + l.numNodes + 1 + b.numNodes + 1) := by
          have e : i + (l △ b).numNodes + 1 = i + l.numNodes + 1 + b.numNodes + 1 := by
            rw [numNodes_node]
            omega
          rwa [e] at hd
        refine hkeep d (hC d hd') fun e => ?_
        have := chords_bounds _ _ _ hd'
        rw [e] at this
        dsimp only at this
        omega
    have hnn : ((l △ b) △ c).numNodes = (l' △ r').numNodes := by
      simp only [numNodes_node]
      omega
    have heq := eq_of_subset_of_card_le hsub (by rw [card_chords, card_chords, hnn])
    rw [mem_rotR]
    exact ⟨b, c, rfl, (chords_inj _ _ i hnn heq).symm⟩
  · intro h
    obtain ⟨b', c', h1, h2⟩ := mem_rotR.1 h
    obtain ⟨hb, hc⟩ := node_inj h1
    rw [h2, ← hb, ← hc, card_eq_one]
    refine ⟨(i + l.numNodes + 1, i + l.numNodes + 1 + b.numNodes + c.numNodes + 2), ?_⟩
    ext d
    rw [mem_sdiff, mem_singleton]
    have e : i + (l △ b).numNodes + 1 = i + l.numNodes + 1 + b.numNodes + 1 := by
      rw [numNodes_node]
      omega
    have e2 : i + (l △ b).numNodes + c.numNodes + 2 = i + l.numNodes + (b △ c).numNodes + 2 := by
      rw [numNodes_node, numNodes_node]
      omega
    constructor
    · rintro ⟨h3, h4⟩
      rw [mem_chords_node, mem_chords_node, e, e2] at h4
      rcases mem_chords_node.1 h3 with h5 | h5 | h5
      · exact absurd (Or.inl h5) h4
      · exact absurd (Or.inr (Or.inl (Or.inr (Or.inl h5)))) h4
      · rcases mem_chords_node.1 h5 with h6 | h6 | h6
        · exact h6
        · exact absurd (Or.inr (Or.inl (Or.inr (Or.inr h6)))) h4
        · exact absurd (Or.inr (Or.inr h6)) h4
    · rintro rfl
      refine ⟨hold, fun h4 => ?_⟩
      rcases mem_chords_node.1 h4 with h5 | h5 | h5
      · have := congrArg Prod.fst h5
        dsimp only at this
        omega
      · have := chords_bounds _ _ _ h5
        rw [numNodes_node] at this
        dsimp only at this
        omega
      · have := chords_bounds _ _ _ h5
        rw [numNodes_node] at this
        dsimp only at this
        omega

/-- The case of a flip that leaves the triangle at the root alone. -/
theorem flip_same {l r l' r' : BinaryTree Unit} (i : ℕ) (hl : l.numNodes = l'.numNodes)
    (hr : r.numNodes = r'.numNodes) :
    (chords (l △ r) i \ chords (l' △ r') i).card =
      (chords l i \ chords l' i).card +
        (chords r (i + l.numNodes + 1) \ chords r' (i + l.numNodes + 1)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext d
    have h1 : d ∈ chords l i → d ∉ chords r' (i + l.numNodes + 1) := by
      intro h h'
      have b1 := chords_bounds _ _ _ h
      have b2 := chords_bounds _ _ _ h'
      omega
    have h2 : d ∈ chords r (i + l.numNodes + 1) → d ∉ chords l' i := by
      intro h h'
      have b1 := chords_bounds _ _ _ h
      have b2 := chords_bounds _ _ _ h'
      omega
    have h3 : d ∈ chords l i → d ≠ (i, i + l.numNodes + r.numNodes + 2) := by
      rintro h rfl
      have b1 := chords_bounds _ _ _ h
      dsimp only at b1
      omega
    have h4 : d ∈ chords r (i + l.numNodes + 1) → d ≠ (i, i + l.numNodes + r.numNodes + 2) := by
      rintro h rfl
      have b1 := chords_bounds _ _ _ h
      dsimp only at b1
      omega
    rw [mem_sdiff, mem_union, mem_sdiff, mem_sdiff, mem_chords_node, mem_chords_node, ← hl, ← hr]
    tauto
  · rw [disjoint_left]
    intro d h h'
    have b1 := chords_bounds _ _ _ (mem_sdiff.1 h).1
    have b2 := chords_bounds _ _ _ (mem_sdiff.1 h').1
    omega

theorem card_sdiff_eq_zero {t t' : BinaryTree Unit} {i : ℕ} (hn : t.numNodes = t'.numNodes) :
    (chords t i \ chords t' i).card = 0 ↔ t = t' := by
  rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  constructor
  · intro h
    exact chords_inj t t' i hn (eq_of_subset_of_card_le h (by rw [card_chords, card_chords, hn]))
  · rintro rfl
    exact subset_rfl

/-- **Flips are rotations.** -/
theorem mem_nb_iff (t : BinaryTree Unit) : ∀ (t' : BinaryTree Unit) (i : ℕ),
    t.numNodes = t'.numNodes → ((chords t i \ chords t' i).card = 1 ↔ t' ∈ nb t) := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    intro t' i _
    simp [chords, nb]
  | ind l r ihl ihr =>
    intro t' i hn
    obtain ⟨l', r', rfl⟩ := exists_node_of_numNodes (t := t') (by rw [← hn, numNodes_node]; omega)
    rw [numNodes_node, numNodes_node] at hn
    have hL : (l' △ r') ∈ rotL l r → l'.numNodes < l.numNodes := by
      intro h
      obtain ⟨a, b, rfl, h2⟩ := mem_rotL.1 h
      obtain ⟨h3, h4⟩ := node_inj h2
      rw [h3, numNodes_node]
      omega
    have hR : (l' △ r') ∈ rotR l r → l.numNodes < l'.numNodes := by
      intro h
      obtain ⟨b, c, rfl, h2⟩ := mem_rotR.1 h
      obtain ⟨h3, h4⟩ := node_inj h2
      rw [h3, numNodes_node]
      omega
    have h1 : (∃ y ∈ nb l, y △ r = l' △ r') ↔ l' ∈ nb l ∧ r = r' := by
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨h3, h4⟩ := node_inj h
        exact ⟨h3 ▸ hy, h4⟩
      · rintro ⟨hy, rfl⟩
        exact ⟨l', hy, rfl⟩
    have h2 : (∃ y ∈ nb r, l △ y = l' △ r') ↔ r' ∈ nb r ∧ l = l' := by
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨h3, h4⟩ := node_inj h
        exact ⟨h4 ▸ hy, h3⟩
      · rintro ⟨hy, rfl⟩
        exact ⟨r', hy, rfl⟩
    rw [mem_nb_node, h1, h2]
    rcases lt_trichotomy l.numNodes l'.numNodes with hlt | heq | hgt
    · rw [flip_rotR i (by omega) hlt]
      constructor
      · intro h
        exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | h | h)
        · have := numNodes_of_mem_nb _ _ h
          omega
        · rw [h] at hlt
          omega
        · have := hL h
          omega
        · exact h
    · have hr : r.numNodes = r'.numNodes := by omega
      rw [flip_same i heq hr]
      have z1 := card_sdiff_eq_zero (i := i) heq
      have z2 := card_sdiff_eq_zero (i := i + l.numNodes + 1) hr
      have o1 := ihl l' i heq
      have o2 := ihr r' (i + l.numNodes + 1) hr
      constructor
      · intro h
        rcases Nat.eq_zero_or_pos (chords l i \ chords l' i).card with h0 | h0
        · exact Or.inr (Or.inl ⟨o2.1 (by omega), z1.1 h0⟩)
        · exact Or.inl ⟨o1.1 (by omega), z2.1 (by omega)⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | h | h)
        · rw [o1.2 h3, z2.2 h4]
        · rw [o2.2 h3, z1.2 h4]
        · have := hL h
          omega
        · have := hR h
          omega
    · have hc : (chords (l △ r) i \ chords (l' △ r') i).card =
          (chords (l' △ r') i \ chords (l △ r) i).card :=
        card_sdiff_comm (by rw [card_chords, card_chords, numNodes_node, numNodes_node, hn])
      rw [hc, flip_rotR i (by omega) hgt]
      constructor
      · intro h
        obtain ⟨b, c, rfl, h4⟩ := mem_rotR.1 h
        obtain ⟨h5, h6⟩ := node_inj h4
        exact Or.inr (Or.inr (Or.inl (mem_rotL.2 ⟨l', b, h5, by rw [h6]⟩)))
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | h | h)
        · have := numNodes_of_mem_nb _ _ h
          omega
        · rw [h] at hgt
          omega
        · obtain ⟨a, b, h3, h4⟩ := mem_rotL.1 h
          obtain ⟨h5, h6⟩ := node_inj h4
          rw [mem_rotR]
          exact ⟨b, r, h6, by rw [h3, h5]⟩
        · have := hR h
          omega

theorem not_mem_nb_self (t : BinaryTree Unit) : t ∉ nb t := by
  intro h
  have := (mem_nb_iff t t 0 rfl).2 h
  simp at this

/-- A sum over all rotations of a tree, sorted by the place of the rotation. -/
theorem sum_nb_node {M : Type*} [AddCommMonoid M] (l r : BinaryTree Unit)
    (F : BinaryTree Unit → M) :
    ∑ x ∈ nb (l △ r), F x = ∑ x ∈ nb l, F (x △ r) + ∑ x ∈ nb r, F (l △ x) +
      ∑ x ∈ rotL l r, F x + ∑ x ∈ rotR l r, F x := by
  have i1 : Function.Injective fun x : BinaryTree Unit => x △ r := fun _ _ h => (node_inj h).1
  have i2 : Function.Injective fun x : BinaryTree Unit => l △ x := fun _ _ h => (node_inj h).2
  have d1 : Disjoint ((nb l).image fun x => x △ r) ((nb r).image fun x => l △ x) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
    obtain ⟨z, hz, h⟩ := mem_image.1 h2
    obtain ⟨h3, h4⟩ := node_inj h
    rw [h4] at hz
    exact not_mem_nb_self r hz
  have d2 : Disjoint ((nb l).image (fun x => x △ r) ∪ (nb r).image (fun x => l △ x))
      (rotL l r) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨y, hy, h⟩ := mem_image.1 h1
      obtain ⟨h3, h4⟩ := node_inj h
      have := numNodes_of_mem_nb _ _ hy
      rw [h3, numNodes_node] at this
      omega
    · obtain ⟨y, hy, h⟩ := mem_image.1 h1
      obtain ⟨h3, h4⟩ := node_inj h
      have := congrArg BinaryTree.numNodes h3
      rw [numNodes_node] at this
      omega
  have d3 : Disjoint ((nb l).image (fun x => x △ r) ∪ (nb r).image (fun x => l △ x) ∪ rotL l r)
      (rotR l r) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨y, hy, h⟩ := mem_image.1 h1
        obtain ⟨h3, h4⟩ := node_inj h
        have := numNodes_of_mem_nb _ _ hy
        rw [h3, numNodes_node] at this
        omega
      · obtain ⟨y, hy, h⟩ := mem_image.1 h1
        obtain ⟨h3, h4⟩ := node_inj h
        have := congrArg BinaryTree.numNodes h3
        rw [numNodes_node] at this
        omega
    · obtain ⟨a, b', rfl, h⟩ := mem_rotL.1 h1
      obtain ⟨h3, h4⟩ := node_inj h
      have := congrArg BinaryTree.numNodes h3
      rw [numNodes_node, numNodes_node] at this
      omega
  rw [nb, sum_union d3, sum_union d2, sum_union d1, sum_image i1.injOn,
    sum_image i2.injOn]

/-- A tree with `m ≥ 1` inner nodes has `m - 1` rotations. -/
theorem card_nb (t : BinaryTree Unit) : (nb t).card = t.numNodes - 1 := by
  induction t using BinaryTree.unitRecOn with
  | base => simp [nb]
  | ind l r ihl ihr =>
    have h := sum_nb_node l r fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [h, ihl, ihr, numNodes_node]
    have h1 : (rotL l r).card = min l.numNodes 1 := by
      cases l with
      | nil => simp [rotL]
      | node u a b =>
        rw [rotL, card_singleton]
        change 1 = min (a.numNodes + b.numNodes + 1) 1
        omega
    have h2 : (rotR l r).card = min r.numNodes 1 := by
      cases r with
      | nil => simp [rotR]
      | node u a b =>
        rw [rotR, card_singleton]
        change 1 = min (a.numNodes + b.numNodes + 1) 1
        omega
    rw [h1, h2]
    omega

/-- The tree in which every left branch is a leaf. -/
def comb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .nil △ comb n

/-- A function that does not change under rotations has the same value at every tree and at the
comb of the same size. -/
theorem eq_comb (n : ℕ) : ∀ (G : BinaryTree Unit → ℝ),
    (∀ t : BinaryTree Unit, t.numNodes = n → ∀ x ∈ nb t, G x = G t) →
    ∀ t : BinaryTree Unit, t.numNodes = n → G t = G (comb n) := by
  induction n with
  | zero =>
    intro G _ t ht
    rw [eq_nil_of_numNodes ht, comb]
  | succ n ih =>
    intro G hG
    have key : ∀ (a : ℕ) (l r : BinaryTree Unit), l.numNodes = a → l.numNodes + r.numNodes = n →
        G (l △ r) = G (comb (n + 1)) := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a iha =>
      intro l r ha hn
      rcases Nat.eq_zero_or_pos l.numNodes with h0 | h0
      · have hl := eq_nil_of_numNodes h0
        subst hl
        have hr : r.numNodes = n := by omega
        refine ih (fun x => G (.nil △ x)) (fun t ht x hx => ?_) r hr
        refine hG _ (by rw [numNodes_node, ht, h0, zero_add]) _ ?_
        exact mem_nb_node.2 (Or.inr (Or.inl ⟨x, hx, rfl⟩))
      · obtain ⟨u, v, rfl⟩ := exists_node_of_numNodes h0
        rw [numNodes_node] at ha hn
        have h1 : G (u △ (v △ r)) = G ((u △ v) △ r) := by
          refine hG _ (by rw [numNodes_node, numNodes_node, hn]) _ ?_
          exact mem_nb_node.2 (Or.inr (Or.inr (Or.inl (mem_rotL.2 ⟨u, v, rfl, rfl⟩))))
        rw [← h1]
        exact iha u.numNodes (by omega) u (v △ r) rfl (by rw [numNodes_node]; omega)
    intro t ht
    obtain ⟨l, r, rfl⟩ := exists_node_of_numNodes (t := t) (by omega)
    rw [numNodes_node] at ht
    exact key _ l r rfl (by omega)

end SlowWalksOnTriangulations
