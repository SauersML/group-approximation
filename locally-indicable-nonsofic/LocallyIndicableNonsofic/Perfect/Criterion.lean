/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Perfect.Cut
public import LocallyIndicableNonsofic.Perfect.Late
public import Mathlib

/-!
# The criterion

To apply the criterion to a group `G`, give a term of `FreeCopies G`: this structure lists all hypotheses, with the numbers (H0)
to (H4) of the text.  The conclusion is `FreeCopies.central_to_one`: every good enough approximate representation of `G` by
unitary matrices, of any size, sends the central element close to `1`, in the normalised Hilbert--Schmidt norm `mnorm`.  This is
the finite form of the statement that every homomorphism from `G` to the unitary group of a tracial ultraproduct of matrix
algebras sends it to `1`; ultraproducts are not used here.

So if the central element is not `1`, then `G` is not hyperlinear.  This last step is in `Compare.lean`.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

open Filter

/-- **The hypotheses of the criterion.**  A finitely generated group `A` of programs works in infinitely many rooms.  For `b` in
a larger group `P`, `copy k b` is the copy of `b` in the room `k`, and `everywhere b` does in every room what `b` does.  One more
room is outside: there the copy of `a` is `swap⁻¹ * a * swap`, and `carry k` carries it to the room `k`.  A switch sits in the
room outside: `A` commutes with it, but the copy outside of one element `check` multiplies it by `central`.

The copies are free in the sense that they need no new elements, since they lie in `A`; no free group is meant.  By `carry_copy`
the homomorphism `incl` is injective. -/
structure FreeCopies (G : Type) [Group G] where
  /-- the group of the programs -/
  A : Subgroup G
  finGen : A.FG
  /-- a larger group, all of which is copied -/
  P : Type
  [groupP : Group P]
  incl : A →* P
  /-- (H0) `A` lies in the commutator subgroup of `P` -/
  incl_mem : ∀ a, incl a ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆
  /-- the rooms -/
  Room : Type
  [infinite : Infinite Room]
  copy : Room → P →* A
  everywhere : P →* A
  swap : G
  carry : Room → G
  switch : G
  check : A
  central : G
  /-- (H1) -/
  central_comm : ∀ g, Commute central g
  swap_sq_comm : ∀ a : A, Commute (swap ^ 2) (a : G)
  /-- (H2) `A` commutes with its copy outside and with the switch -/
  outside_comm : ∀ a b : A, Commute (a : G) (swap⁻¹ * (b : G) * swap)
  switch_comm : ∀ a : A, Commute (a : G) switch
  check_switch : swap⁻¹ * (check : G) * swap * switch = central * switch * (swap⁻¹ * (check : G) * swap)
  /-- (H3) `carry k` carries the copy outside to the room `k`, and commutes with the copies of `A` in all other rooms -/
  carry_copy : ∀ (k : Room) (a : A), carry k * (swap⁻¹ * (a : G) * swap) * (carry k)⁻¹ = copy k (incl a)
  carry_comm : ∀ j k, j ≠ k → ∀ a : A, Commute (carry j) (copy k (incl a) : G)
  /-- (H4) copies in different rooms commute -/
  copy_comm : ∀ j k, j ≠ k → ∀ b b' : P, Commute (copy j b : G) (copy k b' : G)
  /-- (H4) what `everywhere b` does outside the room `k` is not felt in the room `k` -/
  everywhere_comm : ∀ (b : P) (k : Room) (b' : P),
    Commute ((everywhere b : G) * (copy k b : G)⁻¹) (copy k b' : G)

attribute [instance] FreeCopies.groupP FreeCopies.infinite

namespace FreeCopies

variable {G : Type} [Group G] (H : FreeCopies G)

/-- The same data, with finitely many generators and with numbers for some of the rooms. -/
theorem exists_copying : ∃ (S : Type) (_ : Finite S) (D : Copying S G), D.c = H.central := by
  obtain ⟨T, hT, hfin⟩ := (Subgroup.fg_iff _).1 H.finGen
  let f : ℕ ↪ H.Room := Infinite.natEmbedding H.Room
  have hf : ∀ {j k : ℕ}, j ≠ k → f j ≠ f k := fun h e => h (f.injective e)
  refine ⟨{t // t ∈ T}, hfin.to_subtype, {
    A := H.A
    s := fun t => t.1
    gen := by
      have h1 : Set.range (fun t : {t // t ∈ T} => t.1) = T := Subtype.range_coe
      rw [h1, hT]
    P := H.P
    emb := H.incl
    emb_mem := H.incl_mem
    room := fun k => H.copy (f k)
    inf := H.everywhere
    σ := H.swap
    p := fun k => H.carry (f k)
    x := H.switch
    c := H.central
    z := H.check
    c_comm := H.central_comm
    σ_comm := fun a ha => by rw [← sq]; exact H.swap_sq_comm ⟨a, ha⟩
    z_mem := H.check.2
    mirror_comm := fun a ha b hb => H.outside_comm ⟨a, ha⟩ ⟨b, hb⟩
    x_comm := fun a ha => H.switch_comm ⟨a, ha⟩
    sign := by rw [H.check_switch, mul_assoc]
    p_room := fun k a => H.carry_copy (f k) a
    p_comm := fun j k h a => H.carry_comm (f j) (f k) (hf h) a
    room_comm := fun j k h b b' => H.copy_comm (f j) (f k) (hf h) b b'
    inf_comm := fun b k b' => H.everywhere_comm b (f k) b' }, rfl⟩

/-- The central element goes to `1` in all models. -/
theorem late_central {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 H.central : Mat M.1) - 1) ≤ ε := by
  obtain ⟨S, hS, D, hD⟩ := H.exists_copying
  haveI := Fintype.ofFinite S
  rw [← hD]
  exact central_to_one (fun g => (D.c_comm g).eq) (fun ω hω hω1 => D.away hω hω1) hε

/-- **The criterion, strong form.**  For each `ε` there are a finite set `F` and a `δ > 0` such that every map from `G` to unitary
matrices that is multiplicative on `F` up to `δ` sends the central element to a matrix with distance at most `ε` from `1`. -/
theorem central_to_one {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ) (φ : G → UMat d),
    (∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ) →
      mnorm ((φ H.central : Mat d) - 1) ≤ ε := by
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 (H.late_central hε)
  exact ⟨F, δ, hδ, fun d φ hφ => h ⟨d, φ⟩ hφ⟩

end FreeCopies

end LocallyIndicableNonsofic.Perfect
