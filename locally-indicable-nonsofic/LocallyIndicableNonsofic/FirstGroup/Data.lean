/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.FirstGroup.Carry
public import LocallyIndicableNonsofic.FirstGroup.Copies
public import LocallyIndicableNonsofic.Perfect.Criterion
public import Mathlib

/-!
# The first group satisfies the hypotheses of the criterion

`Parts` lists what is used of the group: a homomorphism `f` from `W × W`, where `W = Tower ρ`, the swap `σ`, the carrier `p`, the
switch `x` and the central element `c`.  `Parts.freeCopies` is the structure `FreeCopies` of the criterion for it.  The programs are
the elements `f (a, 1)` for `a` in `prog`; the group that is copied is `lib`; the rooms are the `room n`; and `p` carries to the
room `room 0`, so that its conjugates by the powers of `h = top (move q 2)` carry to the other rooms.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.FirstGroup

open Orders Orders.Tower Perfect
open scoped commutatorElement

variable {Q : Type} [Group Q] (ρ : Q →* Equiv.Perm Room) (q : ℕ → Q)

/-- What is used of the first group. -/
structure Parts (G : Type) [Group G] where
  f : Tower ρ × Tower ρ →* G
  inj : Function.Injective f
  σ : G
  p : G
  x : G
  c : G
  swap : ∀ a b, σ * f (a, b) * σ⁻¹ = f (b, a)
  carry : ∀ m : Room → Tower ρ, p * f (base (Function.update m (room 0) 1), m (room 0)) * p⁻¹ = f (base m, 1)
  central : ∀ g, Commute c g
  hidden : ∀ a, Commute (f (a, 1)) x
  check : f (1, top (move q 2)) * x = c * x * f (1, top (move q 2))

namespace Parts

variable {ρ q} {G : Type} [Group G] (D : Parts ρ q G)

/-- the first factor -/
def fst : Tower ρ →* G := D.f.comp (MonoidHom.inl _ _)

theorem commute_factors (a b : Tower ρ) : Commute (D.fst a) (D.f (1, b)) := by
  show D.f (a, 1) * D.f (1, b) = D.f (1, b) * D.f (a, 1)
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one, one_mul]

theorem fst_injective : Function.Injective D.fst := fun _ _ h => congrArg Prod.fst (D.inj h)

theorem swap_inv (a : Tower ρ) : D.σ⁻¹ * D.fst a * D.σ = D.f (1, a) := by
  have h := D.swap 1 a
  show D.σ⁻¹ * D.f (a, 1) * D.σ = _
  rw [← h]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

theorem carry_zero (a : Tower ρ) : D.p * D.f (1, a) * D.p⁻¹ = D.fst (on ρ {room 0} a) := by
  classical
  have h := D.carry fun x => if x ∈ ({room 0} : Set Room) then a else 1
  have h1 : Function.update (fun x => if x ∈ ({room 0} : Set Room) then a else 1) (room 0) 1 = 1 := by
    funext x
    by_cases hx : x = room 0
    · rw [hx, Function.update_self]; rfl
    · rw [Function.update_of_ne hx]
      exact ite_eq_right hx
  rw [h1, map_one] at h
  have h2 : (if room 0 ∈ ({room 0} : Set Room) then a else 1) = a := ite_eq_left (Set.mem_singleton _)
  rw [h2] at h
  exact h.trans (congrArg D.fst (on_eq {room 0} a)).symm

theorem carry_other {k : ℤ} (hk : k ≠ 0) (a : Tower ρ) : Commute D.p (D.fst (on ρ {room k} a)) := by
  classical
  let m : Room → Tower ρ := fun x => if x ∈ ({room k} : Set Room) then a else 1
  have h0 : m (room 0) = 1 := ite_eq_right fun h => hk (room_injective h).symm
  have h := D.carry m
  have h1 : Function.update m (room 0) 1 = m := by
    rw [← h0, Function.update_eq_self]
  rw [h1, h0] at h
  have h2 : D.fst (on ρ {room k} a) = D.f (base m, 1) := congrArg D.fst (on_eq {room k} a)
  rw [h2]
  exact mul_inv_eq_iff_eq_mul.1 h

section data

variable (hq : ∀ i < 6, ρ (q i) = letters i)

/-- The element that carries to the room `room n`. -/
def carrier (n : ℤ) : G := D.fst (top (move q 2) ^ n) * D.p * (D.fst (top (move q 2) ^ n))⁻¹

include hq

theorem carrier_conj (n : ℤ) (a : Tower ρ) :
    D.carrier n * D.f (1, a) * (D.carrier n)⁻¹ = D.fst (on ρ {room n} a) := by
  have h1 : (D.fst (top (move q 2) ^ n))⁻¹ * D.f (1, a) * D.fst (top (move q 2) ^ n) = D.f (1, a) := by
    rw [mul_assoc, ← (D.commute_factors _ a).eq]
    exact inv_mul_cancel_left _ _
  have h2 := conj_on q hq n 0 a
  rw [zero_add] at h2
  rw [← h2, map_mul, map_mul, map_inv, ← carry_zero]
  calc D.carrier n * D.f (1, a) * (D.carrier n)⁻¹
      = D.fst (top (move q 2) ^ n) * (D.p * ((D.fst (top (move q 2) ^ n))⁻¹ * D.f (1, a) * D.fst (top (move q 2) ^ n)) * D.p⁻¹)
        * (D.fst (top (move q 2) ^ n))⁻¹ := by simp only [carrier, mul_inv_rev, inv_inv, mul_assoc]
    _ = _ := by rw [h1]

theorem carrier_comm {j k : ℤ} (h : j ≠ k) (a : Tower ρ) : Commute (D.carrier j) (D.fst (on ρ {room k} a)) := by
  have h1 := conj_on q hq j (k - j) a
  rw [sub_add_cancel] at h1
  rw [← h1, map_mul, map_mul, map_inv]
  exact (D.carry_other (sub_ne_zero.2 h.symm) a).map (MulAut.conj (D.fst (top (move q 2) ^ j))).toMonoidHom

/-- **The hypotheses of the criterion.** -/
noncomputable def freeCopies : FreeCopies G := by
  let e : prog ρ q ≃* (prog ρ q).map D.fst := (prog ρ q).equivMapOfInjective D.fst D.fst_injective
  have he : ∀ a, ((e a : (prog ρ q).map D.fst) : G) = D.fst a := fun a => rfl
  have hle : prog ρ q ≤ lib ρ q := (prog_le ρ q).trans <| Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
  let incl : (prog ρ q).map D.fst →* lib ρ q := (Subgroup.inclusion hle).comp e.symm.toMonoidHom
  have hincl : ∀ a, incl (e a) = Subgroup.inclusion hle a := fun a =>
    congrArg (Subgroup.inclusion hle) (e.symm_apply_apply a)
  let copy : ∀ U : Set Room, (∀ b ∈ lib ρ q, on ρ U b ∈ prog ρ q) → (lib ρ q →* (prog ρ q).map D.fst) := fun U hU =>
    e.toMonoidHom.comp (((on ρ U).comp (lib ρ q).subtype).codRestrict (prog ρ q) fun b => hU b b.2)
  have hroom : ∀ n : ℤ, ∀ b ∈ lib ρ q, on ρ {room n} b ∈ prog ρ q := fun n b hb => on_room_mem q hq n hb
  have hrooms : ∀ b ∈ lib ρ q, on ρ rooms b ∈ prog ρ q := fun b hb => on_rooms_mem q hq hb
  have hcopy : ∀ U hU (b : lib ρ q), ((copy U hU b : (prog ρ q).map D.fst) : G) = D.fst (on ρ U b) := fun _ _ _ => rfl
  exact {
    A := (prog ρ q).map D.fst
    finGen := prog_map_fg ρ q D.fst
    P := lib ρ q
    incl := incl
    incl_mem := by
      intro a
      obtain ⟨a, rfl⟩ := e.surjective a
      rw [hincl]
      have h1 : Subgroup.map (lib ρ q).subtype ⁅(⊤ : Subgroup (lib ρ q)), (⊤ : Subgroup (lib ρ q))⁆ = ⁅lib ρ q, lib ρ q⁆ := by
        rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      have h2 : (a : Tower ρ) ∈ Subgroup.map (lib ρ q).subtype ⁅(⊤ : Subgroup (lib ρ q)), (⊤ : Subgroup (lib ρ q))⁆ := by
        rw [h1]; exact prog_le ρ q a.2
      obtain ⟨b, hb, h3⟩ := h2
      have h4 : b = Subgroup.inclusion hle a := Subtype.ext h3
      rwa [← h4]
    Room := ℤ
    copy := fun n => copy {room n} (hroom n)
    everywhere := copy rooms hrooms
    swap := D.σ
    carry := D.carrier
    switch := D.x
    check := e ⟨top (move q 2), move_mem ρ q (by omega)⟩
    central := D.c
    central_comm := D.central
    swap_sq_comm := by
      intro a
      obtain ⟨a, rfl⟩ := e.surjective a
      rw [he]
      have h1 : D.σ * D.fst a * D.σ⁻¹ = D.f (1, a) := D.swap a 1
      have h2 : D.σ * D.f (1, a) * D.σ⁻¹ = D.fst a := D.swap 1 a
      show D.σ ^ 2 * D.fst a = D.fst a * D.σ ^ 2
      rw [mul_inv_eq_iff_eq_mul] at h1 h2
      rw [sq, mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
    outside_comm := by
      intro a b
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [he, he, swap_inv]
      exact D.commute_factors a b
    switch_comm := by
      intro a
      obtain ⟨a, rfl⟩ := e.surjective a
      exact D.hidden a
    check_switch := by
      rw [he, swap_inv]
      exact D.check
    carry_copy := by
      intro n a
      obtain ⟨a, rfl⟩ := e.surjective a
      rw [he, swap_inv, hcopy, hincl]
      exact D.carrier_conj hq n a
    carry_comm := by
      intro j k h a
      rw [hcopy]
      exact D.carrier_comm hq h _
    copy_comm := by
      intro j k h b b'
      rw [hcopy, hcopy]
      refine (on_comm ?_ _ _).map D.fst
      rintro _ rfl h1
      exact h (room_injective h1)
    everywhere_comm := by
      intro b k b'
      rw [hcopy, hcopy, hcopy, ← map_inv, ← map_mul]
      refine (on_diff_comm ?_ _ _).map D.fst
      rintro _ rfl
      exact ⟨k, rfl⟩ }

end data

end Parts

end LocallyIndicableNonsofic.FirstGroup
