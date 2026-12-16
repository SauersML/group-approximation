/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Free copies of a group, a swap and a hidden switch

`Copying S G` lists the hypotheses (H0) to (H4) of the criterion, for finitely many generators `s t` of the group `A` of
the programs and for rooms with the numbers `0, 1, 2, …`.  `P` is a larger group with `A` inside `[P, P]`; for a perfect
group `A` one can take `P = A`.  For `b` in `P` the element `room k b` of `A` is the copy of `b` in the room `k`, and
`inf b` does in every room what `b` does.  For `a` in `A` the element `σ⁻¹ * a * σ` is the copy of `a` in the room
outside, and `copy k a = p k * (σ⁻¹ * a * σ) * (p k)⁻¹` is the copy in the room `k`.

No element is supposed to have finite order.

The rest of the file has the consequences 1 to 4 of the text: copies in different rooms commute;
`rest k b = inf b * (room k b)⁻¹` (all rooms but room `k`) is a homomorphism and commutes with everything in
room `k`; the check of a room sees the switch of this room and no other; and from both sides of the mirror, that
is, for `σ` and for `σ⁻¹`, a program looks like its copy.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

/-- The hypotheses on the group. -/
structure Copying (S G : Type) [Group G] where
  /-- the group of the programs -/
  A : Subgroup G
  s : S → G
  gen : Subgroup.closure (Set.range s) = A
  /-- the group that is copied -/
  P : Type
  [grp : Group P]
  emb : A →* P
  emb_mem : ∀ a, emb a ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆
  room : ℕ → P →* A
  inf : P →* A
  σ : G
  p : ℕ → G
  x : G
  c : G
  z : G
  c_comm : ∀ g, Commute c g
  σ_comm : ∀ a ∈ A, Commute (σ * σ) a
  z_mem : z ∈ A
  mirror_comm : ∀ a ∈ A, ∀ b ∈ A, Commute a (σ⁻¹ * b * σ)
  x_comm : ∀ a ∈ A, Commute a x
  sign : σ⁻¹ * z * σ * x = c * (x * (σ⁻¹ * z * σ))
  p_room : ∀ (k : ℕ) (a : A), p k * (σ⁻¹ * (a : G) * σ) * (p k)⁻¹ = room k (emb a)
  p_comm : ∀ j k, j ≠ k → ∀ a : A, Commute (p j) (room k (emb a) : G)
  room_comm : ∀ j k, j ≠ k → ∀ b b' : P, Commute (room j b : G) (room k b' : G)
  inf_comm : ∀ (b : P) (k : ℕ) (b' : P), Commute ((inf b : G) * (room k b : G)⁻¹) (room k b' : G)

attribute [instance] Copying.grp

namespace Copying

variable {S G : Type} [Group G] (D : Copying S G)

theorem mem_closure {a : G} (ha : a ∈ D.A) : a ∈ Subgroup.closure (Set.range D.s) := by
  rw [D.gen]; exact ha

theorem s_mem (t : S) : D.s t ∈ D.A := by
  rw [← D.gen]; exact Subgroup.subset_closure ⟨t, rfl⟩

/-- The generator `t`, as an element of `P`. -/
def pro (t : S) : D.P := D.emb ⟨D.s t, D.s_mem t⟩

/-- The copy of a program in the room `k`. -/
def copy (k : ℕ) (b : G) : G := D.p k * (D.σ⁻¹ * b * D.σ) * (D.p k)⁻¹

theorem copy_eq (k : ℕ) {b : G} (hb : b ∈ D.A) : D.copy k b = D.room k (D.emb ⟨b, hb⟩) := D.p_room k ⟨b, hb⟩

theorem copy_mem' (k : ℕ) {b : G} (hb : b ∈ D.A) : D.copy k b ∈ D.A := by
  rw [D.copy_eq k hb]
  exact (D.room k _).2

theorem p_comm' {j k : ℕ} (h : j ≠ k) {b : G} (hb : b ∈ D.A) : Commute (D.p j) (D.copy k b) := by
  rw [D.copy_eq k hb]
  exact D.p_comm j k h ⟨b, hb⟩

/-- The copies in the room `k` of everything in `P`, as a homomorphism to `G`. -/
def copyHom (k : ℕ) : D.P →* G := D.A.subtype.comp (D.room k)

theorem copyHom_mem (k : ℕ) (b : D.P) : D.copyHom k b ∈ D.A := (D.room k b).2

theorem copyHom_pro (k : ℕ) (t : S) : D.copyHom k (D.pro t) = D.copy k (D.s t) :=
  (D.copy_eq k (D.s_mem t)).symm

/-- 1: copies in different rooms commute. -/
theorem copy_comm {j k : ℕ} (h : j ≠ k) (b b' : D.P) : Commute (D.copyHom j b) (D.copyHom k b') :=
  D.room_comm j k h b b'

/-! ### All rooms but one -/

theorem inf_comm' (b : D.P) (k : ℕ) (b' : D.P) :
    Commute ((D.inf b : G) * (D.copyHom k b)⁻¹) (D.copyHom k b') := D.inf_comm b k b'

/-- 2: what runs in all rooms but room `k`. -/
def rest (k : ℕ) : D.P →* G where
  toFun b := (D.inf b : G) * (D.copyHom k b)⁻¹
  map_one' := by rw [map_one, map_one, Subgroup.coe_one, inv_one, mul_one]
  map_mul' a b := by
    have h1 : Commute ((D.inf b : G) * (D.copyHom k b)⁻¹) (D.copyHom k a)⁻¹ := (D.inf_comm' b k a).inv_right
    calc ((D.inf (a * b) : D.A) : G) * (D.copyHom k (a * b))⁻¹
        = (D.inf a : G) * ((D.inf b : G) * (D.copyHom k b)⁻¹ * (D.copyHom k a)⁻¹) := by
          rw [map_mul, map_mul, Subgroup.coe_mul, _root_.mul_inv_rev]
          simp only [mul_assoc]
      _ = (D.inf a : G) * ((D.copyHom k a)⁻¹ * ((D.inf b : G) * (D.copyHom k b)⁻¹)) := by rw [h1.eq]
      _ = _ := by simp only [mul_assoc]

theorem rest_apply (k : ℕ) (b : D.P) : D.rest k b = (D.inf b : G) * (D.copyHom k b)⁻¹ := rfl

theorem rest_mem (k : ℕ) (b : D.P) : D.rest k b ∈ D.A :=
  D.A.mul_mem (D.inf b).2 (D.A.inv_mem (D.copyHom_mem k b))

theorem rest_comm (k : ℕ) (b b' : D.P) : Commute (D.copyHom k b') (D.rest k b) := (D.inf_comm' b k b').symm

theorem copy_mul_rest (k : ℕ) (b : D.P) : D.copyHom k b * D.rest k b = D.inf b := by
  rw [(D.rest_comm k b b).eq, rest_apply, inv_mul_cancel_right]

/-! ### Switches and checks -/

/-- The switch in the room `k`. -/
def sw (k : ℕ) : G := D.p k * D.x * (D.p k)⁻¹

/-- The check of the room `k`. -/
def check (k : ℕ) : G := D.copy k D.z

theorem check_mem (k : ℕ) : D.check k ∈ D.A := D.copy_mem' k D.z_mem

/-- 3: a switch in another room does not feel the copy of a program. -/
theorem copy_comm_sw {j k : ℕ} (h : j ≠ k) {b : G} (hb : b ∈ D.A) : Commute (D.copy k b) (D.sw j) := by
  have h1 : Commute (D.copy k b) (D.p j) := (D.p_comm' h hb).symm
  exact (h1.mul_right (D.x_comm _ (D.copy_mem' k hb))).mul_right h1.inv_right

/-- 3: the check of a room sees the switch of this room. -/
theorem check_sw (k : ℕ) : D.check k * D.sw k = D.c * (D.sw k * D.check k) := by
  have h1 : D.check k * D.sw k = D.p k * (D.σ⁻¹ * D.z * D.σ * D.x) * (D.p k)⁻¹ := by
    simp only [check, copy, sw]; group
  have h2 : D.p k * (D.c * (D.x * (D.σ⁻¹ * D.z * D.σ))) * (D.p k)⁻¹
      = D.c * (D.p k * (D.x * (D.σ⁻¹ * D.z * D.σ)) * (D.p k)⁻¹) := by
    rw [← mul_assoc (D.p k) D.c, ← (D.c_comm (D.p k)).eq]; simp only [mul_assoc]
  have h3 : D.p k * (D.x * (D.σ⁻¹ * D.z * D.σ)) * (D.p k)⁻¹ = D.sw k * D.check k := by
    simp only [check, copy, sw]; group
  rw [h1, D.sign, h2, h3]

/-- 3: and it sees no other switch. -/
theorem check_comm_sw {j k : ℕ} (h : j ≠ k) : Commute (D.check k) (D.sw j) :=
  D.copy_comm_sw h D.z_mem

/-! ### Both sides of the mirror -/

/-- `σ` for `true` and `σ⁻¹` for `false`. -/
def mir (e : Bool) : G := if e = true then D.σ else D.σ⁻¹

theorem mir_conj (e : Bool) {b : G} (hb : b ∈ D.A) : D.mir e * b * (D.mir e)⁻¹ = D.σ⁻¹ * b * D.σ := by
  cases e
  · rw [mir, ite_eq_right Bool.false_ne_true, inv_inv]
  · rw [mir, ite_eq_left rfl]
    calc D.σ * b * D.σ⁻¹ = D.σ⁻¹ * (D.σ * D.σ * b) * D.σ⁻¹ := by group
      _ = D.σ⁻¹ * (b * (D.σ * D.σ)) * D.σ⁻¹ := by rw [(D.σ_comm b hb).eq]
      _ = D.σ⁻¹ * b * D.σ := by group

/-- 4: seen from the room `i`, a program is its copy, for both signs. -/
theorem view (e : Bool) (i : ℕ) {b : G} (hb : b ∈ D.A) :
    D.p i * D.mir e * b * (D.p i * D.mir e)⁻¹ = D.copy i b := by
  calc D.p i * D.mir e * b * (D.p i * D.mir e)⁻¹ = D.p i * (D.mir e * b * (D.mir e)⁻¹) * (D.p i)⁻¹ := by group
    _ = D.copy i b := by rw [D.mir_conj e hb, copy]

end Copying

end LocallyIndicableNonsofic.Perfect
