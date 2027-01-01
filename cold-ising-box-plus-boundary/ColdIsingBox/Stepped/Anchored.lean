/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Walls.Count
public import ColdIsingBox.Ising.Walls.Interfaces

/-!
# Counting sets each of whose components meets a given finite set

Sets of at most `M` vertices in a graph of bounded degree, each of whose vertices is joined inside
the set to a vertex of `Z`, are at most `exp (c |Z| (M + 1))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset

variable {V : Type*} [DecidableEq V] {nb : V → Finset V}

/-- The edges of the graph inside `U`. -/
def Inside (nb : V → Finset V) (U : Finset V) (x y : V) : Prop := y ∈ nb x ∧ y ∈ U

/-- The vertices of `U` joined to `z` inside `U`, if `z` is in `U`. -/
noncomputable def comp (nb : V → Finset V) (U : Finset V) (z : V) : Finset V :=
  U.filter fun u ↦ z ∈ U ∧ Relation.ReflTransGen (Inside nb U) z u

theorem mem_of_inside {U : Finset V} {z u : V} (hz : z ∈ U)
    (h : Relation.ReflTransGen (Inside nb U) z u) : u ∈ U := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨_, _, l⟩
  · exact e ▸ hz
  · exact l.2

theorem linked_comp (sym : ∀ x y, y ∈ nb x → x ∈ nb y) (U : Finset V) (z : V) :
    LinkedSets.Linked nb (comp nb U z) := by
  intro B hB hne hne'
  have mem : ∀ u, u ∈ comp nb U z ↔ z ∈ U ∧ Relation.ReflTransGen (Inside nb U) z u := by
    intro u
    unfold comp
    rw [mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_of_inside h.1 h.2, h⟩⟩
  by_contra no
  have step : ∀ x y, x ∈ comp nb U z → y ∈ comp nb U z → y ∈ nb x → (x ∈ B ↔ y ∈ B) := by
    intro x y hx hy l
    constructor
    · intro xB
      by_contra yB
      exact no ⟨y, mem_sdiff.2 ⟨hy, yB⟩, x, xB, sym x y l⟩
    · intro yB
      by_contra xB
      exact no ⟨x, mem_sdiff.2 ⟨hx, xB⟩, y, yB, l⟩
  obtain ⟨b, hb⟩ := hne
  have zU : z ∈ U := ((mem b).1 (hB hb)).1
  have all : ∀ u, Relation.ReflTransGen (Inside nb U) z u → (z ∈ B ↔ u ∈ B) := by
    intro u h
    induction h with
    | refl => exact Iff.rfl
    | tail p l ih =>
      exact ih.trans (step _ _ ((mem _).2 ⟨zU, p⟩) ((mem _).2 ⟨zU, p.tail l⟩) l.1)
  obtain ⟨c, hc⟩ := hne'
  rw [mem_sdiff] at hc
  have zB : z ∈ B := (all b ((mem b).1 (hB hb)).2).2 hb
  exact hc.2 ((all c ((mem c).1 hc.1).2).1 zB)

/-- **The number of sets each of whose components meets `Z`.** -/
theorem card_anchored_le {Δ : ℕ} (hΔ : ∀ v, (nb v).card ≤ Δ) (hpos : 1 ≤ Δ)
    (sym : ∀ x y, y ∈ nb x → x ∈ nb y) (Z : Finset V) (M : ℕ) (𝔘 : Finset (Finset V))
    (h : ∀ U ∈ 𝔘, U.card ≤ M ∧ ∀ u ∈ U, ∃ z ∈ Z, z ∈ U ∧
      Relation.ReflTransGen (Inside nb U) z u) :
    (𝔘.card : ℝ) ≤ (4 * (Δ : ℝ)) ^ ((M + 1) * Z.card) := by
  have D : (1 : ℝ) ≤ Δ := by exact_mod_cast hpos
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : V → Finset (Finset V), ∀ z,
      𝒜 z = (𝔘.image fun U ↦ comp nb U z) := ⟨_, fun _ ↦ rfl⟩
  have one : ∀ z, ((𝒜 z).card : ℝ) ≤ (4 * (Δ : ℝ)) ^ (M + 1) := by
    intro z
    have few : (((𝒜 z).erase ∅).card : ℝ) ≤ (3 * (Δ : ℝ)) ^ M := by
      refine Walls.card_upto_le hΔ hpos z M _ fun A hA ↦ ?_
      rw [mem_erase, h𝒜, mem_image] at hA
      obtain ⟨ne, U, hU, rfl⟩ := hA
      obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 ne
      unfold comp at hu
      rw [mem_filter] at hu
      have zU : z ∈ U := hu.2.1
      refine ⟨⟨?_, linked_comp sym U z⟩, (card_filter_le _ _).trans (h U hU).1⟩
      unfold comp
      rw [mem_filter]
      exact ⟨zU, zU, .refl⟩
    have card : (𝒜 z).card ≤ ((𝒜 z).erase ∅).card + 1 := by
      have := pred_card_le_card_erase (s := 𝒜 z) (a := ∅)
      omega
    have c : ((𝒜 z).card : ℝ) ≤ (3 * (Δ : ℝ)) ^ M + 1 := by
      refine le_trans ?_ (add_le_add_left few 1)
      exact_mod_cast card
    have a : (3 * (Δ : ℝ)) ^ M ≤ (4 * (Δ : ℝ)) ^ M :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have b : (1 : ℝ) ≤ (4 * (Δ : ℝ)) ^ M := one_le_pow₀ (by linarith)
    refine c.trans ?_
    rw [pow_succ]
    nlinarith
  have inj : Set.InjOn (fun (U : Finset V) (z : Z) ↦ comp nb U z.1) 𝔘 := by
    have sub : ∀ U ∈ 𝔘, ∀ U' ∈ 𝔘, (fun z : Z ↦ comp nb U z.1) = (fun z : Z ↦ comp nb U' z.1) →
        U ⊆ U' := by
      intro U hU U' _ e u hu
      obtain ⟨z, zZ, zU, p⟩ := (h U hU).2 u hu
      have m : u ∈ comp nb U z := by
        unfold comp
        rw [mem_filter]
        exact ⟨hu, zU, p⟩
      have e' := congrFun e ⟨z, zZ⟩
      change comp nb U z = comp nb U' z at e'
      rw [e'] at m
      unfold comp at m
      exact (mem_filter.1 m).1
    intro U hU U' hU' e
    exact (sub U hU U' hU' e).antisymm (sub U' hU' U hU e.symm)
  have le : 𝔘.card ≤ (Fintype.piFinset fun z : Z ↦ 𝒜 z.1).card := by
    refine card_le_card_of_injOn (fun U (z : Z) ↦ comp nb U z.1) (fun U hU ↦ ?_) inj
    rw [mem_coe, Fintype.mem_piFinset]
    intro z
    rw [h𝒜]
    exact mem_image_of_mem (fun U ↦ comp nb U z.1) hU
  rw [Fintype.card_piFinset] at le
  have cast : (𝔘.card : ℝ) ≤ ∏ z : Z, ((𝒜 z.1).card : ℝ) := by exact_mod_cast le
  refine cast.trans ?_
  refine (prod_le_prod₀ (fun z _ ↦ Nat.cast_nonneg _) fun z _ ↦ one z.1).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul]

end ColdIsing.Stepped
