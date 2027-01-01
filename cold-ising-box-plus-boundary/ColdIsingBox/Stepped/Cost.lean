/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Cut

/-!
# The energy of a field is the sum of the excesses of its times

For two fields which agree outside a stretch of times, the difference of their numbers of
plaquettes is the difference of the sums of their excesses over the stretch.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col}

/-- The number of plaquettes over the pieces of one time in `T`. -/
theorem sum_time_plates (h : NearPath s σ a) (T : Finset (Piece 2)) (t : ℤ)
    (hT : ∀ p ∈ bad a, ptime s p = t → p ∈ T) :
    ∑ p ∈ T.filter (fun p ↦ ptime s p = t), ((platesOver a p : ℤ) - flatCount p) =
      texc s a t + 1 := by
  rw [texc_eq h, sub_add_cancel]
  symm
  refine sum_subset (fun p hp ↦ ?_) fun p hp np ↦ ?_
  · rw [mem_toFinset_tpieces h t p] at hp
    exact mem_filter.2 ⟨hT p hp.1 hp.2, hp.2⟩
  · rw [mem_filter] at hp
    have nb : p ∉ bad a := fun c ↦ np ((mem_toFinset_tpieces h t p).2 ⟨c, hp.2⟩)
    unfold pexc
    rw [over_of_notMem nb, sub_self]

/-- **The difference of the energies of two fields.** -/
theorem sum_plates_sub (ha : NearPath s σ a) (hb : NearPath s τ b) {A B : ℤ}
    (agree : ∀ x, tm s x < A ∨ B < tm s x → a x = b x) (T : Finset (Piece 2))
    (Ta : ∀ p ∈ bad a, A - 1 ≤ ptime s p → ptime s p ≤ B → p ∈ T)
    (Tb : ∀ p ∈ bad b, A - 1 ≤ ptime s p → ptime s p ≤ B → p ∈ T) :
    ∑ p ∈ T, (platesOver a p : ℤ) - ∑ p ∈ T, (platesOver b p : ℤ) =
      ∑ t ∈ Icc (A - 1) B, (texc s a t - texc s b t) := by
  have win : ∀ c : Cell 2 → Col,
      ∑ p ∈ T.filter (fun p ↦ ptime s p ∈ Icc (A - 1) B),
        ((platesOver c p : ℤ) - flatCount p) =
      ∑ t ∈ Icc (A - 1) B, ∑ p ∈ T.filter (fun p ↦ ptime s p = t),
        ((platesOver c p : ℤ) - flatCount p) := by
    intro c
    rw [← sum_fiberwise_of_maps_to (s := T.filter fun p ↦ ptime s p ∈ Icc (A - 1) B)
      (t := Icc (A - 1) B) (g := ptime s) fun p hp ↦ (mem_filter.1 hp).2]
    refine sum_congr rfl fun t ht ↦ sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨hp, -⟩, e⟩
      exact ⟨hp, e⟩
    · rintro ⟨hp, e⟩
      exact ⟨⟨hp, e ▸ ht⟩, e⟩
  have out : ∑ p ∈ T.filter (fun p ↦ ptime s p ∉ Icc (A - 1) B), (platesOver a p : ℤ) =
      ∑ p ∈ T.filter (fun p ↦ ptime s p ∉ Icc (A - 1) B), (platesOver b p : ℤ) := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_filter, mem_Icc] at hp
    refine congrArg _ (plates_congr fun x hx ↦ agree x ?_)
    have := tm_cellsOf (s := s) hx
    omega
  have split : ∀ c : Cell 2 → Col, ∑ p ∈ T, (platesOver c p : ℤ) =
      (∑ p ∈ T.filter (fun p ↦ ptime s p ∈ Icc (A - 1) B),
        ((platesOver c p : ℤ) - flatCount p)) +
      (∑ p ∈ T.filter (fun p ↦ ptime s p ∈ Icc (A - 1) B), flatCount p) +
      ∑ p ∈ T.filter (fun p ↦ ptime s p ∉ Icc (A - 1) B), (platesOver c p : ℤ) := by
    intro c
    rw [← sum_add_distrib, ← sum_filter_add_sum_filter_not T
      (fun p ↦ ptime s p ∈ Icc (A - 1) B)]
    congr 1
    exact sum_congr rfl fun p _ ↦ by rw [sub_add_cancel]
  rw [split a, split b, out, win a, win b]
  have times : ∀ (c : Cell 2 → Col) (ρ : ℤ → ℤ), NearPath s ρ c →
      (∀ p ∈ bad c, A - 1 ≤ ptime s p → ptime s p ≤ B → p ∈ T) →
      ∑ t ∈ Icc (A - 1) B, ∑ p ∈ T.filter (fun p ↦ ptime s p = t),
        ((platesOver c p : ℤ) - flatCount p) = ∑ t ∈ Icc (A - 1) B, (texc s c t + 1) := by
    intro c ρ hc Tc
    refine sum_congr rfl fun t ht ↦ sum_time_plates hc T t fun p hp e ↦ ?_
    rw [mem_Icc] at ht
    exact Tc p hp (by omega) (by omega)
  rw [times a σ ha Ta, times b τ hb Tb, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
  ring

/-- A field which agrees with the field of a path at all but finitely many cells has straight
tails. -/
theorem tail_of_path (hs : IsPath σ) (even : (σ 0 + s) % 2 = 0) (h : NearPath s σ a) :
    Tail s a := by
  obtain ⟨T, hT⟩ := (h.finite.image fun x ↦ (tm s x).natAbs).bddAbove
  refine ⟨T + 2, fun t ht ↦ ?_⟩
  have atd : ∀ k : ℤ, AtTime s (diag s σ) k (σ k) := by
    intro k
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have := hs.parity k
      omega
    · change flat (diagH s σ x) = _
      unfold diagH
      rw [hx]
  have z : texc s (diag s σ) t = 0 := by
    have nd : NearPath s σ (diag s σ) :=
      ⟨fun _ ↦ isColumn_flat _, Set.finite_empty.subset fun x hx ↦ absurd rfl hx⟩
    exact texc_of_straight nd (hs t) (atd t) (atd (t + 1))
  rw [← z]
  refine texc_congr fun x l r ↦ ?_
  by_contra ne
  have := hT ⟨x, ne, rfl⟩
  change (tm s x).natAbs ≤ T at this
  push_cast at ht
  rw [abs_eq_max_neg] at ht
  omega

end ColdIsing.Stepped
