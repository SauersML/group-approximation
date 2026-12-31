/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Slab
public import ColdIsingBox.Stepped.Law
public import ColdIsingBox.Ising.RareInterfaces
public import ColdIsingBox.Ising.Frame.Region

/-!
# Tall stepped interfaces are rare, the special group included

In a long cylinder (`H` at least a constant times the area of the base) no removal of walls of the
special group is needed to bound its height: the number of plaquettes of the whole interface bounds
it, and interfaces with `H / 8` additional plaquettes are exponentially unlikely
(`TrueLaw.lawOf_high_le`).

* `height_le_cost`: an interface stays within its number of plaquettes plus `3` of the level.
* `remove_height_le`: the same bound holds after standard walls have been removed.
* `flat_heights`: if the interface has fewer than `H / 8` additional plaquettes, then it, and each
  interface obtained from it by removing walls, stays within `H / 4` of the level; in particular
  the special group is within `H / 4` (the hypothesis `Low` of `stepClass_inSlab`).
* `tall_rare`: the other interfaces have probability at most `exp (-(β * H / 16))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd spins cost touching NoBubble Escapes near square mem_near mem_square)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder mem_cylinder InSlab)
open ColdIsing.TrueLaw (own mem_own rim mem_rim interfaces)

variable {k H : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {U : Finset (Site (k + 1))}
  {A : Finset (Cell k → Col)} {β : ℝ}

/-! ## 1. Near plaquettes are at nearly the same height -/

theorem height_of_mem_square {d : ℕ} {u : Site (d + 1)} {i j : Fin (d + 1)} {b : Bond (d + 1)}
    (hb : b ∈ square u i j) : u 0 ≤ b.1 0 ∧ b.1 0 ≤ u 0 + 1 := by
  have h : ∀ m : Fin (d + 1), u 0 ≤ (u + (Pi.single m 1 : Site (d + 1))) 0 ∧
      (u + (Pi.single m 1 : Site (d + 1))) 0 ≤ u 0 + 1 := by
    intro m
    have h₁ := ColdIsing.TrueLaw.single_bounds m (0 : Fin (d + 1))
    rw [Pi.add_apply]
    omega
  rcases mem_square.1 hb with e | e | e | e
  · rw [e]
    exact ⟨le_rfl, by change u 0 ≤ u 0 + 1; omega⟩
  · rw [e]
    exact h i
  · rw [e]
    exact ⟨le_rfl, by change u 0 ≤ u 0 + 1; omega⟩
  · rw [e]
    exact h j

theorem height_of_near {d : ℕ} {a b : Bond (d + 1)} (h : b ∈ near a) :
    b.1 0 ≤ a.1 0 + 1 ∧ a.1 0 ≤ b.1 0 + 1 := by
  obtain ⟨u, i, j, -, h₁, h₂⟩ := mem_near.1 h
  have e₁ := height_of_mem_square h₁
  have e₂ := height_of_mem_square h₂
  omega

/-! ## 2. The ground state -/

/-- The plaquettes of the ground state are at the heights `-1` and `0`. -/
theorem ground_height (h01 : ∀ x, g x = 0 ∨ g x = 1) {b : Bond (k + 1)}
    (hb : bd (ground g) b ≠ 0) : -1 ≤ b.1 0 ∧ b.1 0 ≤ 0 := by
  have h := bd_low (U := (∅ : Finset (Site (k + 1)))) (R := 0) h01 le_rfl
    (fun y hy ↦ absurd hy (Finset.notMem_empty y)) (b := b) (by
      rw [ColdIsing.TrueLaw.spins_empty]
      exact hb)
  omega

/-- The staircase is connected. -/
theorem isInterface_stairs (h01 : ∀ x, g x = 0 ∨ g x = 1) :
    IsInterface (fun x ↦ flat (g x)) := by
  obtain ⟨a, ha⟩ : ∃ a : Cell k → Col, a = fun x ↦ flat (g x) := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨R, hR⟩ : ∃ R : Plaq k → Plaq k → Prop,
      R = fun p q ↦ p ∈ surface a ∧ q ∈ surface a ∧ Adjacent p q := ⟨_, rfl⟩
  have hsymm : ∀ p q, Relation.ReflTransGen R p q → Relation.ReflTransGen R q p := by
    intro p q h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rw [hR] at hbc ⊢
      obtain ⟨hb, hc, hadj⟩ := hbc
      refine ⟨hc, hb, ?_⟩
      rcases hadj with ⟨x, i, z, h₁, h₂⟩ | ⟨x, i, j, z, hij, h₁, h₂⟩
      · exact Or.inl ⟨x, i, z, h₂, h₁⟩
      · exact Or.inr ⟨x, i, j, z, hij, h₂, h₁⟩
  obtain ⟨T, hT⟩ : ∃ T : Cell k → Plaq k, T = fun x ↦ Plaq.hor x (g x) := ⟨_, rfl⟩
  have hTm : ∀ x, T x ∈ surface a := by
    intro x
    rw [hT, ha]
    change flat (g x) (g x - 1) ≠ flat (g x) (g x)
    rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_le le_rfl]
    exact one_ne_zero
  have hTmem : ∀ (y : Cell k) (z : ℤ), Plaq.hor y z ∈ surface a → z = g y := by
    intro y z h
    rw [ha] at h
    have h' : flat (g y) (z - 1) ≠ flat (g y) z := h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hz | hz
    · rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_lt hz] at h'
      exact h' rfl
    · rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_le hz.le] at h'
      exact h' rfl
  -- a vertical plaquette is joined to the horizontal ones on both sides
  have hver : ∀ (x : Cell k) (i : Fin k) (z : ℤ), Plaq.ver x i z ∈ surface a →
      R (Plaq.ver x i z) (T x) ∧ R (Plaq.ver x i z) (T (x + dir i)) := by
    intro x i z h
    have h' : flat (g x) z ≠ flat (g (x + dir i)) z := by
      rw [ha] at h
      exact h
    have hne : g x ≠ g (x + dir i) := fun e ↦ h' (by rw [e])
    have hz : z = 0 := by
      have hx := h01 x
      have hy := h01 (x + dir i)
      by_contra hz
      rcases lt_or_gt_of_ne hz with hz | hz
      · rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_lt (by omega)] at h'
        exact h' rfl
      · rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_le (by omega)] at h'
        exact h' rfl
    subst hz
    have hadj : ∀ y : Cell k, y = x ∨ y = x + dir i → Adjacent (Plaq.ver x i 0) (T y) := by
      intro y hy
      have hTy : T y = Plaq.hor y (g y) := by rw [hT]
      refine Or.inl ⟨x, i, g y, ?_, ?_⟩
      · have hg : g y = 0 ∨ g y = 1 := h01 y
        rcases hg with e | e
        · rw [e]
          exact Or.inr (Or.inr (Or.inr rfl))
        · rw [e]
          refine Or.inr (Or.inr (Or.inl ?_))
          rw [sub_self]
      · rw [hTy]
        rcases hy with e | e
        · rw [e]
          exact Or.inl rfl
        · rw [e]
          exact Or.inr (Or.inl rfl)
    rw [hR]
    exact ⟨⟨h, hTm _, hadj x (Or.inl rfl)⟩, ⟨h, hTm _, hadj _ (Or.inr rfl)⟩⟩
  have hstep : ∀ (x : Cell k) (i : Fin k), Relation.ReflTransGen R (T x) (T (x + dir i)) := by
    intro x i
    by_cases e : g x = g (x + dir i)
    · refine Relation.ReflTransGen.single ?_
      rw [hR]
      refine ⟨hTm _, hTm _, Or.inl ⟨x, i, g x, ?_, ?_⟩⟩
      · rw [hT]
        exact Or.inl rfl
      · rw [hT]
        change Plaq.hor (x + dir i) (g (x + dir i)) ∈ flatEdge x i (g x)
        rw [← e]
        exact Or.inr (Or.inl rfl)
    · have hv : Plaq.ver x i 0 ∈ surface a := by
        rw [ha]
        change flat (g x) 0 ≠ flat (g (x + dir i)) 0
        rcases h01 x with h₁ | h₁ <;> rcases h01 (x + dir i) with h₂ | h₂
        · exact absurd (h₁.trans h₂.symm) e
        · rw [h₁, h₂, Walls.Compose.flat_of_le le_rfl, Walls.Compose.flat_of_lt zero_lt_one]
          exact zero_ne_one
        · rw [h₁, h₂, Walls.Compose.flat_of_lt zero_lt_one, Walls.Compose.flat_of_le le_rfl]
          exact one_ne_zero
        · exact absurd (h₁.trans h₂.symm) e
      obtain ⟨h₁, h₂⟩ := hver x i 0 hv
      exact (hsymm _ _ (Relation.ReflTransGen.single h₁)).trans (Relation.ReflTransGen.single h₂)
  have hline : ∀ (x : Cell k) (i : Fin k) (n : ℤ),
      Relation.ReflTransGen R (T x) (T (x + Pi.single i n)) := by
    intro x i n
    have hsucc : ∀ m : ℤ, x + Pi.single i (m + 1) = x + Pi.single i m + dir i := by
      intro m
      rw [add_assoc, dir, ← Pi.single_add]
    induction n using Int.induction_on with
    | zero =>
      rw [Pi.single_zero, add_zero]
    | succ m ih =>
      rw [hsucc]
      exact ih.trans (hstep _ i)
    | pred m ih =>
      have h := hstep (x + Pi.single i (-(m : ℤ) - 1)) i
      rw [← hsucc, sub_add_cancel] at h
      exact ih.trans (hsymm _ _ h)
  have hall : ∀ x : Cell k, Relation.ReflTransGen R (T 0) (T x) := by
    intro x
    have h : ∀ s : Finset (Fin k),
        Relation.ReflTransGen R (T 0) (T (∑ i ∈ s, Pi.single i (x i))) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, add_comm]
        exact ih.trans (hline _ i (x i))
    have h' := h Finset.univ
    rwa [Finset.univ_sum_single x] at h'
  have hany : ∀ p ∈ surface a, Relation.ReflTransGen R (T 0) p := by
    intro p hp
    cases p with
    | hor y z =>
      have e := hTmem y z hp
      have h := hall y
      rw [hT] at h
      rw [e, hT]
      exact h
    | ver y i z =>
      obtain ⟨h₁, -⟩ := hver y i z hp
      exact (hall y).trans (hsymm _ _ (Relation.ReflTransGen.single h₁))
  intro p hp q hq
  have h := (hsymm _ _ (hany p hp)).trans (hany q hq)
  rwa [hR] at h

theorem noBubble_stairs (hk : 2 ≤ k) (h01 : ∀ x, g x = 0 ∨ g x = 1) :
    NoBubble (bd (ground g)) := by
  have e : cols g (∅ : Finset (Site (k + 1))) = fun x ↦ flat (g x) := by
    funext x z
    exact Columns.columns_spins_iff.2 (Finset.notMem_empty _)
  have h : (∅ : Finset (Site (k + 1))) ∈ stepInterfaces g ∅ :=
    (mem_stepInterfaces hk).2 ⟨Finset.Subset.refl _, by
      rw [e]
      exact isInterface_stairs h01⟩
  unfold stepInterfaces at h
  have h' := (Finset.mem_filter.1 h).2
  rwa [ColdIsing.TrueLaw.spins_empty] at h'

/-- From each site outside the long cylinder a line leads to infinity along which the ground state
does not change. -/
theorem escapes_step (hD : StepData g Q H) : Escapes (ground g) (cylinder Q H H) := by
  intro x hx
  have hg : ∀ y : Site (k + 1), ground g y = ((flat (g (Fin.tail y)) (y 0) : ℤ) : ZMod 2) :=
    fun _ ↦ rfl
  have h8 := hD.high
  by_cases hQ : (Fin.tail x : Site k) ∈ Q
  · have ht : ∀ n : ℤ, (Fin.tail (x + (Pi.single 0 n : Site (k + 1))) : Site k) = Fin.tail x :=
      fun n ↦ Compare.tail_vert x n
    have h₀ : ∀ n : ℤ, (x + (Pi.single 0 n : Site (k + 1))) 0 = x 0 + n := fun n ↦ by
      rw [Pi.add_apply, Pi.single_eq_same]
    have hx₀ : ¬(-(H : ℤ) ≤ x 0 ∧ x 0 < H) := fun h ↦ hx (mem_cylinder.2 ⟨h, hQ⟩)
    have h01 := hD.zero_or_one (Fin.tail x)
    refine ⟨0, ?_⟩
    by_cases hpos : 0 ≤ x 0
    · refine Or.inl fun n ↦ ⟨fun hmem ↦ ?_, ?_⟩
      · have h := (mem_cylinder.1 hmem).1
        rw [h₀] at h
        omega
      · rw [hg, hg, ht, h₀, Walls.Compose.flat_of_le (by omega),
          Walls.Compose.flat_of_le (by omega)]
    · refine Or.inr fun n ↦ ⟨fun hmem ↦ ?_, ?_⟩
      · have h := (mem_cylinder.1 hmem).1
        rw [h₀] at h
        omega
      · rw [hg, hg, ht, h₀, Walls.Compose.flat_of_lt (by omega),
          Walls.Compose.flat_of_lt (by omega)]
  · have ht : ∀ (i : Fin k) (n : ℤ),
        (Fin.tail (x + (Pi.single i.succ n : Site (k + 1))) : Site k) =
          Fin.tail x + Pi.single i n := by
      intro i n
      funext j
      change x j.succ + (Pi.single i.succ n : Site (k + 1)) j.succ =
        x j.succ + (Pi.single i n : Site k) j
      rw [Pi.single_apply, Pi.single_apply]
      simp only [Fin.succ_inj]
    have h₀ : ∀ (i : Fin k) (n : ℤ), (x + (Pi.single i.succ n : Site (k + 1))) 0 = x 0 := by
      intro i n
      rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]
    have hinj : ∀ y z : Cell k, ((g y : ℤ) : ZMod 2) = (g z : ZMod 2) → g y = g z := by
      intro y z h
      rcases hD.zero_or_one y with h₁ | h₁ <;> rcases hD.zero_or_one z with h₂ | h₂ <;>
        simp only [h₁, h₂, Int.cast_zero, Int.cast_one] at h ⊢ <;>
        first | exact absurd h (by decide) | rfl
    obtain ⟨i, h | h⟩ := hD.out (Fin.tail x) hQ
    · refine ⟨i.succ, Or.inl fun n ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
      · have h' := (mem_cylinder.1 hmem).2
        rw [ht] at h'
        exact (h n).1 h'
      · rw [hg, hg, ht, h₀, hinj _ _ (h n).2]
    · refine ⟨i.succ, Or.inr fun n ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
      · have h' := (mem_cylinder.1 hmem).2
        rw [ht] at h'
        exact (h n).1 h'
      · rw [hg, hg, ht, h₀, hinj _ _ (h n).2]

/-! ## 3. The plaquettes of an interface bound its height -/

/-- The plaquettes of an interface are within their number of the level. -/
theorem own_height (h01 : ∀ x, g x = 0 ∨ g x = 1) {C : Finset (Site (k + 1))} (hU : U ⊆ C)
    (hb : NoBubble (bd (spins (ground g) U))) {b₀ : Bond (k + 1)}
    (h₀ : b₀ ∈ own (ground g) C U) :
    -((cost (ground g) C U : ℤ) + 3) ≤ b₀.1 0 ∧ b₀.1 0 ≤ (cost (ground g) C U : ℤ) + 2 := by
  have hreach := ColdIsing.TrueLaw.reached_own hU hb
  have e : cost (ground g) C U = (own (ground g) C U).card := rfl
  have hrim : ∀ b ∈ rim (ground g) C, -2 ≤ b.1 0 ∧ b.1 0 ≤ 1 := by
    intro b hb
    obtain ⟨-, b', hb', hne⟩ := mem_rim.1 hb
    have h₁ := ground_height h01 hne
    have h₂ := height_of_near hb'
    omega
  have hcard : ∀ a c : ℤ,
      Finset.Icc a c ⊆ (own (ground g) C U).image (fun b ↦ b.1 0) →
        c + 1 - a ≤ (cost (ground g) C U : ℤ) := by
    intro a c h
    have h₁ := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Int.card_Icc, ← e] at h₁
    omega
  constructor
  · by_contra hcon
    have h := hcard (b₀.1 0) (-3) fun t ht ↦ by
      obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.1 ht
      rcases eq_or_lt_of_le ht₁ with h | h
      · exact Finset.mem_image.2 ⟨b₀, h₀, h⟩
      obtain ⟨B, hB⟩ : ∃ B, B = (own (ground g) C U).filter fun b ↦ b.1 0 < t := ⟨_, rfl⟩
      have hsub : B ⊆ own (ground g) C U := hB ▸ Finset.filter_subset _ _
      have hne : B.Nonempty := ⟨b₀, hB ▸ Finset.mem_filter.2 ⟨h₀, h⟩⟩
      rcases hreach B hsub hne with ⟨b, hbB, hbr⟩ | ⟨a, ha, b, hbB, hnear⟩
      · rw [hB] at hbB
        have h₁ := (Finset.mem_filter.1 hbB).2
        have h₂ := hrim b hbr
        omega
      · obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.1 ha
        have h₁ : b.1 0 < t := by
          rw [hB] at hbB
          exact (Finset.mem_filter.1 hbB).2
        have h₂ : ¬ a.1 0 < t := fun h' ↦ ha₂ (hB ▸ Finset.mem_filter.2 ⟨ha₁, h'⟩)
        have h₃ := height_of_near hnear
        exact Finset.mem_image.2 ⟨a, ha₁, by omega⟩
    omega
  · by_contra hcon
    have h := hcard 2 (b₀.1 0) fun t ht ↦ by
      obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.1 ht
      rcases eq_or_lt_of_le ht₂ with h | h
      · exact Finset.mem_image.2 ⟨b₀, h₀, h.symm⟩
      obtain ⟨B, hB⟩ : ∃ B, B = (own (ground g) C U).filter fun b ↦ t < b.1 0 := ⟨_, rfl⟩
      have hsub : B ⊆ own (ground g) C U := hB ▸ Finset.filter_subset _ _
      have hne : B.Nonempty := ⟨b₀, hB ▸ Finset.mem_filter.2 ⟨h₀, h⟩⟩
      rcases hreach B hsub hne with ⟨b, hbB, hbr⟩ | ⟨a, ha, b, hbB, hnear⟩
      · rw [hB] at hbB
        have h₁ := (Finset.mem_filter.1 hbB).2
        have h₂ := hrim b hbr
        omega
      · obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.1 ha
        have h₁ : t < b.1 0 := by
          rw [hB] at hbB
          exact (Finset.mem_filter.1 hbB).2
        have h₂ : ¬ t < a.1 0 := fun h' ↦ ha₂ (hB ▸ Finset.mem_filter.2 ⟨ha₁, h'⟩)
        have h₃ := height_of_near hnear
        exact Finset.mem_image.2 ⟨a, ha₁, by omega⟩
    omega

/-- **An interface stays within its number of plaquettes plus `3` of the level.** -/
theorem height_le_cost (h01 : ∀ x, g x = 0 ∨ g x = 1) {C : Finset (Site (k + 1))} (hU : U ⊆ C)
    (hb : NoBubble (bd (spins (ground g) U))) {y : Site (k + 1)} (hy : y ∈ U) :
    -((cost (ground g) C U : ℤ) + 3) ≤ y 0 ∧ y 0 + 1 ≤ (cost (ground g) C U : ℤ) + 3 := by
  obtain ⟨x, z, e⟩ := Columns.exists_site y
  have hy0 : y 0 = z := by
    rw [e]
    rfl
  have hflip : ∀ z' : ℤ, ¬(Columns.site x z' ∈ U ↔ Columns.site x (z' + 1) ∈ U) → z' ≠ -1 →
      -((cost (ground g) C U : ℤ) + 3) ≤ z' ∧ z' ≤ (cost (ground g) C U : ℤ) + 2 := by
    intro z' hne hz
    have hbond : ((Columns.site x z', 0) : Bond (k + 1)) ∈ own (ground g) C U := by
      refine mem_own.2 ⟨Contours.mem_touching.2 ?_, ?_⟩
      · change Columns.site x z' ∈ C ∨ Columns.site x z' + (Pi.single 0 1 : Site (k + 1)) ∈ C
        rw [Columns.site_up]
        by_cases h : Columns.site x z' ∈ U
        · exact Or.inl (hU h)
        · refine Or.inr (hU ?_)
          by_contra h'
          exact hne (iff_of_false h h')
      · change spins (ground g) U (Columns.site x z') +
          spins (ground g) U (Columns.site x z' + (Pi.single 0 1 : Site (k + 1))) ≠ 0
        rw [Columns.site_up]
        have hg : ∀ w : ℤ, ground g (Columns.site x w) = ((flat (g x) w : ℤ) : ZMod 2) := by
          intro w
          change ((flat (g (Fin.tail (Columns.site x w))) (Columns.site x w 0) : ℤ) : ZMod 2) = _
          rw [show (Fin.tail (Columns.site x w) : Cell k) = x from
            Fin.tail_cons (α := fun _ ↦ ℤ) w x]
          rfl
        have hsame : ground g (Columns.site x z') = ground g (Columns.site x (z' + 1)) := by
          rw [hg, hg]
          rcases h01 x with h | h <;> rw [h] <;> rcases lt_or_gt_of_ne hz with hz' | hz'
          all_goals first
            | rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_lt (by omega)]
            | rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_le (by omega)]
            | skip
          all_goals
            rcases eq_or_ne z' 0 with h0 | h0
            · subst h0
              rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_le (by omega)]
            · first
                | rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_lt (by omega)]
                | rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_le (by omega)]
        have hdec : ∀ a : ZMod 2, ∀ p q : ZMod 2, p ≠ q → a + p + (a + q) ≠ 0 := by decide
        unfold spins
        rw [← hsame]
        refine hdec _ _ _ fun h ↦ hne ?_
        by_cases h₁ : Columns.site x z' ∈ U <;> by_cases h₂ : Columns.site x (z' + 1) ∈ U
        · exact iff_of_true h₁ h₂
        · rw [Contours.ind_of_notMem h₂] at h
          exact absurd h (Contours.ind_ne_zero.2 h₁)
        · rw [Contours.ind_of_notMem h₁] at h
          exact absurd h.symm (Contours.ind_ne_zero.2 h₂)
        · exact iff_of_false h₁ h₂
    exact own_height h01 hU hb hbond
  -- the highest and the lowest site of the column
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ,
      T = (U.filter fun w ↦ (Fin.tail w : Cell k) = x).image fun w ↦ w 0 := ⟨_, rfl⟩
  have hmem : ∀ w : ℤ, w ∈ T ↔ Columns.site x w ∈ U := by
    intro w
    rw [hT, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨hv₁, hv₂⟩ := Finset.mem_filter.1 hv
      have e' : Columns.site x w = v := by
        rw [← h, ← hv₂]
        exact Fin.cons_self_tail v
      rwa [e']
    · intro h
      exact ⟨Columns.site x w, Finset.mem_filter.2 ⟨h, Fin.tail_cons (α := fun _ ↦ ℤ) w x⟩, rfl⟩
  have hzT : z ∈ T := (hmem z).2 (e ▸ hy)
  have hne : T.Nonempty := ⟨z, hzT⟩
  have hmax := T.le_max' z hzT
  have hmin := T.min'_le z hzT
  have htop : ¬(Columns.site x (T.max' hne) ∈ U ↔ Columns.site x (T.max' hne + 1) ∈ U) := by
    intro h
    have h₁ := T.le_max' _ ((hmem _).2 (h.1 ((hmem _).1 (T.max'_mem hne))))
    omega
  have hbot : ¬(Columns.site x (T.min' hne - 1) ∈ U ↔ Columns.site x (T.min' hne - 1 + 1) ∈ U) := by
    intro h
    rw [sub_add_cancel] at h
    have h₁ := T.min'_le _ ((hmem _).2 (h.2 ((hmem _).1 (T.min'_mem hne))))
    omega
  rw [hy0]
  constructor
  · by_cases h : T.min' hne - 1 = -1
    · omega
    · have h₁ := hflip _ hbot h
      omega
  · by_cases h : T.max' hne = -1
    · omega
    · have h₁ := hflip _ htop h
      omega

/-! ## 4. Removing walls does not make the interface taller than this bound -/

/-- Outside the base of the box a configuration with walls removed is the ground state. -/
theorem remove_base_mem (hk : 2 ≤ k) (hD : StepData g Q H)
    (hU : U ⊆ cylinder Q H H) (A : Finset (Cell k → Col)) {y : Site (k + 1)}
    (hy : y ∈ removeW g U A) : (Fin.tail y : Cell k) ∈ Q := by
  have P := facts_of_two_le hk
  have hg := hD.tame
  have h01 := hD.zero_or_one
  have hout := hD.out
  by_contra hcon
  have hc : cols g (removeW g U A) (Fin.tail y) = flat (g (Fin.tail y)) := by
    rw [cols_remove hk hg]
    refine compose_eq_ground P (isFamily_sdiff hk hg U A)
      (base_outside hk hg h01 hout hU hcon) fun b hb ↦ ?_
    exact flat_outside hk hg h01 hout hU (Finset.mem_sdiff.1 hb).1 hcon
  have h := Columns.columns_spins_iff.1 (congrFun hc (y 0))
  have e : Columns.site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
  exact h (e.symm ▸ hy)

/-- **The interfaces with walls removed** are also within the number of plaquettes of the
interface plus `3` of the level. -/
theorem remove_height_le (hk : 2 ≤ k) (hD : StepData g Q H)
    (hU : U ∈ stepInterfaces g (cylinder Q H H)) (hA : A ⊆ walls g U) {y : Site (k + 1)}
    (hy : y ∈ removeW g U A) :
    -((cost (ground g) (cylinder Q H H) U : ℤ) + 3) ≤ y 0 ∧
      y 0 + 1 ≤ (cost (ground g) (cylinder Q H H) U : ℤ) + 3 := by
  have hg := hD.tame
  have h01 := hD.zero_or_one
  have h8 := hD.high
  obtain ⟨hsub, hi⟩ := (mem_stepInterfaces hk).1 hU
  obtain ⟨V, hV⟩ : ∃ V, V = removeW g U A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = H + V.sup (fun w ↦ (w 0).natAbs) + 1 := ⟨_, rfl⟩
  have hUM : U ⊆ cylinder Q M M := fun w hw ↦ by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_cylinder.1 (hsub hw)
    exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩
  have hVM : V ⊆ cylinder Q M M := fun w hw ↦ by
    have h₁ : (w 0).natAbs ≤ V.sup (fun w ↦ (w 0).natAbs) :=
      Finset.le_sup (f := fun w : Site (k + 1) ↦ (w 0).natAbs) hw
    exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, remove_base_mem hk hD hsub A (hV ▸ hw)⟩
  have hcost : cost (ground g) (cylinder Q M M) U ≤ cost (ground g) (cylinder Q H H) U := by
    refine Finset.card_le_card fun b hb ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_filter.1 hb
    refine Finset.mem_filter.2 ⟨?_, hb₂⟩
    by_contra hcon
    rw [bd_outside g hsub hcon] at hb₂
    have h := ground_height h01 hb₂
    have hlow : ∀ w : Site (k + 1), w ∈ cylinder Q M M → -2 ≤ w 0 → w 0 ≤ 2 →
        w ∈ cylinder Q H H := fun w hw _ _ ↦
      mem_cylinder.2 ⟨⟨by omega, by omega⟩, (mem_cylinder.1 hw).2⟩
    have hs := ColdIsing.TrueLaw.single_bounds b.2 (0 : Fin (k + 1))
    have hup : (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 =
        b.1 0 + (Pi.single b.2 1 : Site (k + 1)) 0 := rfl
    refine hcon (Contours.mem_touching.2 ?_)
    rcases Contours.mem_touching.1 hb₁ with h' | h'
    · exact Or.inl (hlow _ h' (by omega) (by omega))
    · exact Or.inr (hlow _ h' (by omega) (by omega))
  have hgain := cost_remove hk hg hUM hA (hV ▸ hVM)
  have hex : 0 ≤ ∑ b ∈ A, excess b :=
    Finset.sum_nonneg fun b hb ↦
      Heights.excess_nonneg ((isFamily_walls hk hg U).standard b (hA hb)).config
  have hle : cost (ground g) (cylinder Q M M) V ≤ cost (ground g) (cylinder Q H H) U := by
    rw [hV]
    omega
  have hbV : NoBubble (bd (spins (ground g) V)) := by
    have h : V ∈ stepInterfaces g (cylinder Q M M) :=
      (mem_stepInterfaces hk).2 ⟨hVM, hV ▸ isInterface_remove hk hg hi A⟩
    unfold stepInterfaces at h
    exact (Finset.mem_filter.1 h).2
  have h := height_le_cost h01 hVM hbV (y := y) (hV ▸ hy)
  omega

/-! ## 5. Interfaces with few additional plaquettes are flat enough -/

/-- The ground state has at most `12 (k + 1)` plaquettes for each cell of the base. -/
theorem card_rim_stairs (h01 : ∀ x, g x = 0 ∨ g x = 1) :
    (rim (ground g) (cylinder Q H H)).card ≤ 12 * (k + 1) * Q.card := by
  have hsub : rim (ground g) (cylinder Q H H) ⊆ touching (cylinder Q 3 3) := by
    intro b hb
    obtain ⟨hb₁, b', hb', hne⟩ := mem_rim.1 hb
    have h₁ := ground_height h01 hne
    have h₂ := height_of_near hb'
    have hlow : ∀ w : Site (k + 1), w ∈ cylinder Q H H → -2 ≤ w 0 → w 0 ≤ 2 →
        w ∈ cylinder Q 3 3 := fun w hw _ _ ↦
      mem_cylinder.2 ⟨⟨by omega, by omega⟩, (mem_cylinder.1 hw).2⟩
    have hs := ColdIsing.TrueLaw.single_bounds b.2 (0 : Fin (k + 1))
    have hup : (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 =
        b.1 0 + (Pi.single b.2 1 : Site (k + 1)) 0 := rfl
    refine Contours.mem_touching.2 ?_
    rcases Contours.mem_touching.1 hb₁ with h' | h'
    · exact Or.inl (hlow _ h' (by omega) (by omega))
    · exact Or.inr (hlow _ h' (by omega) (by omega))
  have hcyl : (cylinder Q 3 3).card ≤ 6 * Q.card := by
    unfold ColdIsing.Frame.cylinder
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Int.card_Ico]
    rfl
  calc (rim (ground g) (cylinder Q H H)).card
      ≤ (touching (cylinder Q 3 3)).card := Finset.card_le_card hsub
    _ ≤ (cylinder Q 3 3).card * ((k + 1) * 2) := ColdIsing.TrueLaw.card_touching_le _
    _ ≤ 6 * Q.card * ((k + 1) * 2) := Nat.mul_le_mul_right _ hcyl
    _ = 12 * (k + 1) * Q.card := by ring

/-- **An interface with fewer than `H / 8` additional plaquettes**: it stays within `H / 4` of the
level, also after walls have been removed, and so does its special group. -/
theorem flat_heights (hk : 2 ≤ k) (hD : StepData g Q H)
    (hroom : 128 * (k + 1) * (Q.card + 1) ≤ H)
    (hU : U ∈ stepInterfaces g (cylinder Q H H))
    (hfew : cost (ground g) (cylinder Q H H) U <
      cost (ground g) (cylinder Q H H) ∅ + H / 8) :
    (∀ A ⊆ walls g U, InSlab ((H / 4 : ℕ) : ℝ) (removeW g U A)) ∧
      InSlab ((H / 4 : ℕ) : ℝ) U ∧ Room H (H / 4) ∧
        Low g (H / 4)
          (compose (baseWall g U) (walls g U \ (stdGroups g U).biUnion id)) := by
  have h01 := hD.zero_or_one
  have h₀ : cost (ground g) (cylinder Q H H) ∅ ≤ 12 * (k + 1) * Q.card :=
    (ColdIsing.TrueLaw.cost_empty_le (by omega)).trans (card_rim_stairs h01)
  have hE : cost (ground g) (cylinder Q H H) U + 3 ≤ H / 4 := by
    have e : 128 * (k + 1) * (Q.card + 1) =
        128 * ((k + 1) * Q.card) + 128 * k + 128 := by ring
    have e' : 12 * (k + 1) * Q.card = 12 * ((k + 1) * Q.card) := by ring
    omega
  have hH : 128 ≤ H := by
    refine le_trans ?_ hroom
    calc 128 = 128 * 1 * 1 := rfl
      _ ≤ 128 * (k + 1) * (Q.card + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hslab : ∀ V : Finset (Site (k + 1)), (∀ y ∈ V,
      -((cost (ground g) (cylinder Q H H) U : ℤ) + 3) ≤ y 0 ∧
        y 0 + 1 ≤ (cost (ground g) (cylinder Q H H) U : ℤ) + 3) →
      InSlab ((H / 4 : ℕ) : ℝ) V := by
    intro V h y hy
    obtain ⟨h₁, h₂⟩ := h y hy
    have h₃ : -((H / 4 : ℕ) : ℤ) ≤ y 0 := by omega
    have h₄ : y 0 + 1 ≤ ((H / 4 : ℕ) : ℤ) := by omega
    exact ⟨by exact_mod_cast h₃, by exact_mod_cast h₄⟩
  obtain ⟨hsub, hi⟩ := (mem_stepInterfaces hk).1 hU
  have hb : NoBubble (bd (spins (ground g) U)) := by
    have h := hU
    unfold stepInterfaces at h
    exact (Finset.mem_filter.1 h).2
  refine ⟨fun A hA ↦ hslab _ fun y hy ↦ remove_height_le hk hD hU hA hy,
    hslab _ fun y hy ↦ height_le_cost h01 hsub hb hy, ⟨by omega, by omega⟩, ?_⟩
  intro x z hz
  rw [← cols_remove hk hD.tame]
  refine Columns.columns_spins_iff.2 fun hmem ↦ ?_
  have h := remove_height_le hk hD hU
    (biUnion_std_subset (g := g) (U := U)) hmem
  have e : (Columns.site x z : Site (k + 1)) 0 = z := rfl
  rw [e] at h
  omega

/-! ## 6. The other interfaces are rare -/

/-- **Tall interfaces are rare**: in a long cylinder, a stepped interface has `H / 8` additional
plaquettes with probability at most `exp (-(β * H / 16))`.  All other interfaces are covered by
`flat_heights`. -/
theorem tall_rare (hk : 2 ≤ k) (hD : StepData g Q H)
    (hroom : 128 * (k + 1) * (Q.card + 1) ≤ H) (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β) :
    ColdIsing.Frame.chance (stepInterfaces g (cylinder Q H H))
        (Bubbles.massOf β (ground g) (cylinder Q H H))
        (fun U ↦ cost (ground g) (cylinder Q H H) ∅ + H / 8 ≤
          cost (ground g) (cylinder Q H H) U) ≤ Real.exp (-(β * H / 16)) := by
  have h01 := hD.zero_or_one
  have hesc := escapes_step hD
  obtain ⟨C, hC⟩ : ∃ C, C = cylinder Q H H := ⟨_, rfl⟩
  rw [← hC] at hesc ⊢
  have hint : stepInterfaces g C = interfaces (ground g) C := by
    refine Finset.ext fun V ↦ ?_
    unfold stepInterfaces ColdIsing.TrueLaw.interfaces
    rw [Finset.mem_filter, Finset.mem_filter]
  have havg : ∀ f : Finset (Site (k + 1)) → ℝ,
      ColdIsing.Frame.avg (stepInterfaces g C) (Bubbles.massOf β (ground g) C) f =
        ∑ U ∈ interfaces (ground g) C, ColdIsing.TrueLaw.law (ground g) C C β U * f U := by
    intro f
    have e : ∀ V ∈ interfaces (ground g) C,
        Bubbles.massOf β (ground g) C V = ColdIsing.TrueLaw.law (ground g) C C β V :=
      fun V hV ↦ ColdIsing.TrueLaw.massOf_eq_law (Finset.Subset.refl C)
        (ColdIsing.TrueLaw.mem_interfaces.1 hV).1
    have e' : ∑ V ∈ interfaces (ground g) C, Bubbles.massOf β (ground g) C V = 1 :=
      (Finset.sum_congr rfl e).trans (ColdIsing.TrueLaw.sum_law (by omega) hesc C β)
    unfold ColdIsing.Frame.avg
    rw [hint, e', div_one]
    exact Finset.sum_congr rfl fun V hV ↦ by rw [e V hV]
  have hchance : ∀ p : Finset (Site (k + 1)) → Prop,
      ColdIsing.Frame.chance (stepInterfaces g C) (Bubbles.massOf β (ground g) C) p =
        ColdIsing.TrueLaw.lawOf (ground g) C C β p := by
    intro p
    unfold ColdIsing.Frame.chance ColdIsing.TrueLaw.lawOf
    rw [havg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    by_cases h : p V
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hchance]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hd₃ : 3 ≤ d := by
    rw [hd]
    exact_mod_cast Nat.succ_le_succ hk
  rw [← hd] at hβ
  have h₁ := ColdIsing.TrueLaw.lawOf_high_le (β := β) (show 2 ≤ k + 1 by omega) hesc
    (noBubble_stairs hk h01) (by rw [← hd]; linarith) (H / 8)
  refine h₁.trans (Real.exp_le_exp.2 ?_)
  rw [← hd]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (rim (ground g) C).card := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = H / 8 := ⟨_, rfl⟩
  rw [← hr, ← hn]
  have hr₁ : (r : ℝ) ≤ 12 * d * Q.card := by
    have h : r ≤ 12 * (k + 1) * Q.card := by
      rw [hr, hC]
      exact card_rim_stairs h01
    have h' : (r : ℝ) ≤ ((12 * (k + 1) * Q.card : ℕ) : ℝ) := Nat.cast_le.2 h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hd] at h'
    exact h'
  have hroom' : 128 * d * (Q.card + 1) ≤ (H : ℝ) := by
    have h' : ((128 * (k + 1) * (Q.card + 1) : ℕ) : ℝ) ≤ H := Nat.cast_le.2 hroom
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hd, Nat.cast_add, Nat.cast_one] at h'
    exact h'
  have hn₁ : (H : ℝ) ≤ 8 * n + 7 := by
    have h : H ≤ 8 * n + 7 := by omega
    exact_mod_cast h
  have hq : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have hdq : 0 ≤ d * Q.card := mul_nonneg (by linarith) hq
  have hH₀ : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hH : 384 ≤ (H : ℝ) := by
    have e : 128 * d * (Q.card + 1) = 128 * (d * Q.card) + 128 * d := by ring
    linarith
  have hn₂ : 15 * (H : ℝ) ≤ 128 * n := by linarith
  have hr₂ : 128 * (r : ℝ) ≤ 12 * H := by
    have e : 128 * d * (Q.card + 1) = 128 * (d * Q.card) + 128 * d := by ring
    have e' : 12 * d * (Q.card : ℝ) = 12 * (d * Q.card) := by ring
    linarith
  have a₁ : (8 * d + 2) * (128 * r) ≤ (9 * d) * (12 * H) :=
    mul_le_mul (by linarith) hr₂ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith)
  have a₂ : (β - 8 * d) * (15 * H) ≤ (β - 8 * d) * (128 * n) :=
    mul_le_mul_of_nonneg_left hn₂ (by linarith)
  have a₃ : 0 ≤ (7 * β - 228 * d) * H := mul_nonneg (by linarith) hH₀
  nlinarith

end ColdIsing.Stepped
