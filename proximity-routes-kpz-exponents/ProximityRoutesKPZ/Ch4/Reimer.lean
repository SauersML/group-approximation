/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch4.Butterfly

/-!
# Chapter 4: the van den Berg-Kesten-Reimer inequality on the cube

Disjoint occurrence of two events on `{0,1}^n` has at most the probability of the two events in
independent copies: `2^n |A □ B| ≤ |A| |B|`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ProximityRoutesKPZ
namespace Ch4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates `K` of `x` alone force the event `A`. -/
def Forces (A : Finset (ι → Bool)) (x : ι → Bool) (K : Finset ι) : Prop :=
  ∀ y : ι → Bool, (∀ i ∈ K, y i = x i) → y ∈ A

/-- With distinct bodies: at most as many as the points of `A` whose antipode is in `B`. -/
lemma box_le_antipodal (A B D : Finset (ι → Bool))
    (hD : ∀ x ∈ D, ∃ K J : Finset ι, Disjoint K J ∧ Forces A x K ∧ Forces B x J) :
    D.card ≤ (A.filter fun x => (fun i => !(x i)) ∈ B).card := by
  classical
  choose! K J dis hA hB using hD
  set tip : (ι → Bool) → ι → Bool := fun x i => if i ∈ K x then x i else !(x i) with htip
  have inj : Set.InjOn (fun x => (x, tip x)) D := fun x _ y _ h => (Prod.mk.injEq .. ▸ h).1
  -- the butterflies with body `tip x` and tip `x`
  have key := butterfly D tip (A.filter fun x => (fun i => !(x i)) ∈ B) (by
    rintro z ⟨x, hx, red⟩ ⟨y, hy, yel⟩
    refine mem_filter.2 ⟨hA x hx z fun i hi => ?_, hB y hy _ fun i hi => ?_⟩
    · have e : tip x i = x i := if_pos hi
      rw [red i e, e]
    · have n : i ∉ K y := fun h => disjoint_left.1 (dis y hy) h hi
      have e : tip y i = !(y i) := if_neg n
      have ne : tip y i ≠ y i := by
        rw [e]
        cases y i <;> decide
      rw [yel i ne, e, Bool.not_not])
  exact key

end Ch4
end ProximityRoutesKPZ
