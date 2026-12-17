/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingConjugacyProblem.Conway
public import ContractingConjugacyProblem.Lamps
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# A contracting group with two generators that computes

Let `P > 1`, and let `u` be a function from the residues modulo `P` to the natural numbers with `P ∣ u r * r` for all
`r`. It gives the map `next u n = u n * n / P` on natural numbers, where `u n` is the value of `u` at the residue of
`n`. The number `n` *halts* if after some steps a number with `u = 0` is reached. (Maps of this kind are due to Conway,
*Unpredictable iterations*, 1972. That a contracting group can simulate a machine, such that an orbit is finite if and
only if the machine stops, is due to Bartholdi and Mitrofanov, arXiv:1710.10109. The gates here are different.)

We build two gates `q` and `x` on a finite alphabet, with a letter `o`. Every section of a generator at a letter is the
generator itself or `1`. Let `w n = q * x ^ n` (first `x ^ n`, then `q`).

* `run_total`: `(w n) ^ (3 + u n)` fixes the letter `o`, and behind it it does `w (next u n)`, if `u n > 0`. No smaller
  power fixes `o`.
* `run_halt`: if `u n = 0`, then `(w n) ^ 3` fixes `o` and does nothing behind it.
* So the orbit of `o o o ...` under `w n` is finite if and only if `n` halts: `fixes_iff_halts`.

*How it works.* From `o` the generator `q` goes to the letter `read 0`. Then `x ^ n` turns it to `read n`, so the
residue of `n` is known. If `u n > 0`, the letter runs through a loop with `u n` rounds. In the loop `x` turns a wheel
with `P` positions and passes once in every full turn. So `x ^ n` passes `u n * n / P` times in the `u n` rounds
together, and then the wheel is back at `0`. At the end of the loop `q` passes once, to the letter `undo n`. Now `x ^ n`
turns this to `undo 0`, so the residue is forgotten, and `q` goes back to `o`.

*Why it is contracting.* `x` passes from the position `-1` of the wheel to the position `0`. Then only `q` can pass (or
`x⁻¹`), and after `q` nothing but `q⁻¹`. So behind a letter a product of three generators is always a product of two:
`isTripleSet_gens`. This stays true with the lamps of the file `Lamps.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace ContractingConjugacyProblem

/-! ### The letters -/

/-- The letters of the machine. -/
inductive Letter (P : ℕ) (u : ZMod P → ℕ) : Type
  /-- The start. -/
  | o : Letter P u
  /-- The residue is being read. -/
  | read (r : ZMod P) : Letter P u
  /-- The residue is being forgotten. -/
  | undo (r : ZMod P) : Letter P u
  /-- The loop for the residue `r`, in the round `i`, with the wheel at the position `j`. -/
  | loop (r : ZMod P) (i : Fin (u r)) (j : ZMod P) : Letter P u

section Machine

variable {P : ℕ} {u : ZMod P → ℕ}

instance [NeZero P] : Finite (Letter P u) :=
  Finite.of_surjective
    (fun s : Unit ⊕ ZMod P ⊕ ZMod P ⊕ (Σ r : ZMod P, Fin (u r)) × ZMod P =>
      match s with
      | .inl _ => Letter.o
      | .inr (.inl r) => Letter.read r
      | .inr (.inr (.inl r)) => Letter.undo r
      | .inr (.inr (.inr (⟨r, i⟩, j))) => Letter.loop r i j)
    fun a => by
      cases a with
      | o => exact ⟨.inl (), rfl⟩
      | read r => exact ⟨.inr (.inl r), rfl⟩
      | undo r => exact ⟨.inr (.inr (.inl r)), rfl⟩
      | loop r i j => exact ⟨.inr (.inr (.inr (⟨r, i⟩, j))), rfl⟩

theorem pos_of_fin {n : ℕ} (i : Fin n) : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2

/-- What `q` does with the letters. -/
def qFun : Letter P u → Letter P u
  | .o => .read 0
  | .read r => if h : 0 < u r then .loop r ⟨0, h⟩ 0 else .undo r
  | .undo r => if r = 0 then .o else .read r
  | .loop r i j => if h : i.1 + 1 < u r then .loop r ⟨i.1 + 1, h⟩ j else
      if j = 0 then .undo r else .loop r ⟨0, pos_of_fin i⟩ j

/-- The inverse of `qFun`. -/
def qInv : Letter P u → Letter P u
  | .o => .undo 0
  | .read r => if r = 0 then .o else .undo r
  | .undo r => if h : 0 < u r then .loop r ⟨u r - 1, Nat.sub_lt h Nat.one_pos⟩ 0 else .read r
  | .loop r i j => if 0 < i.1 then .loop r ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j else
      if j = 0 then .read r else .loop r ⟨u r - 1, Nat.sub_lt (pos_of_fin i) Nat.one_pos⟩ j

theorem q_read_pos {r : ZMod P} (h : 0 < u r) : qFun (.read r : Letter P u) = .loop r ⟨0, h⟩ 0 := dite_eq_left h

theorem q_read_neg {r : ZMod P} (h : ¬0 < u r) : qFun (.read r : Letter P u) = .undo r := dite_eq_right h

theorem q_undo_zero : qFun (.undo 0 : Letter P u) = .o := ite_eq_left rfl

theorem q_undo_ne {r : ZMod P} (h : r ≠ 0) : qFun (.undo r : Letter P u) = .read r := ite_eq_right h

theorem q_loop_lt {r : ZMod P} {i : Fin (u r)} (j : ZMod P) (h : i.1 + 1 < u r) :
    qFun (.loop r i j : Letter P u) = .loop r ⟨i.1 + 1, h⟩ j := dite_eq_left h

theorem q_loop_end {r : ZMod P} {i : Fin (u r)} (h : ¬i.1 + 1 < u r) :
    qFun (.loop r i 0 : Letter P u) = .undo r := (dite_eq_right h).trans (ite_eq_left rfl)

theorem q_loop_back {r : ZMod P} {i : Fin (u r)} {j : ZMod P} (h : ¬i.1 + 1 < u r) (hj : j ≠ 0) :
    qFun (.loop r i j : Letter P u) = .loop r ⟨0, pos_of_fin i⟩ j := (dite_eq_right h).trans (ite_eq_right hj)

theorem qInv_loop_pos {r : ZMod P} {i : Fin (u r)} {j : ZMod P} (h : 0 < i.1) :
    qInv (.loop r i j : Letter P u) = .loop r ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j := ite_eq_left h

theorem qInv_loop_start {r : ZMod P} {i : Fin (u r)} (h : ¬0 < i.1) :
    qInv (.loop r i 0 : Letter P u) = .read r := (ite_eq_right h).trans (ite_eq_left rfl)

theorem qInv_loop_back {r : ZMod P} {i : Fin (u r)} {j : ZMod P} (h : ¬0 < i.1) (hj : j ≠ 0) :
    qInv (.loop r i j : Letter P u) = .loop r ⟨u r - 1, Nat.sub_lt (pos_of_fin i) Nat.one_pos⟩ j :=
  (ite_eq_right h).trans (ite_eq_right hj)

theorem qInv_qFun : ∀ a : Letter P u, qInv (qFun a) = a
  | .o => ite_eq_left rfl
  | .read r => by
    by_cases h : 0 < u r
    · rw [q_read_pos h]
      exact qInv_loop_start (i := ⟨0, h⟩) (Nat.lt_irrefl 0)
    · rw [q_read_neg h]
      exact dite_eq_right h
  | .undo r => by
    by_cases h : r = 0
    · subst h
      rw [q_undo_zero]
      rfl
    · rw [q_undo_ne h]
      exact ite_eq_right h
  | .loop r i j => by
    by_cases h : i.1 + 1 < u r
    · rw [q_loop_lt j h]
      exact (qInv_loop_pos (i := ⟨i.1 + 1, h⟩) (Nat.succ_pos i.1)).trans
        (congrArg (fun k => Letter.loop r k j) (Fin.ext (Nat.add_sub_cancel (n := i.1) (m := 1))))
    · have h1 : u r - 1 = i.1 := by
        have h2 := i.2
        omega
      by_cases hj : j = 0
      · subst hj
        rw [q_loop_end h]
        exact (dite_eq_left (pos_of_fin i)).trans (congrArg (fun k => Letter.loop r k 0) (Fin.ext h1))
      · rw [q_loop_back h hj]
        exact (qInv_loop_back (i := ⟨0, pos_of_fin i⟩) (Nat.lt_irrefl 0) hj).trans
          (congrArg (fun k => Letter.loop r k j) (Fin.ext h1))

/-- The permutation of the letters under `q`. -/
noncomputable def qPerm [NeZero P] : Perm (Letter P u) :=
  Equiv.ofBijective qFun (Finite.injective_iff_bijective.1 (Function.LeftInverse.injective qInv_qFun))

theorem qPerm_apply [NeZero P] (a : Letter P u) : qPerm a = qFun a := rfl

/-- The permutation of the letters under `x`. -/
def xPerm : Perm (Letter P u) where
  toFun
    | .o => .o
    | .read r => .read (r + 1)
    | .undo r => .undo (r - 1)
    | .loop r i j => .loop r i (j + 1)
  invFun
    | .o => .o
    | .read r => .read (r - 1)
    | .undo r => .undo (r + 1)
    | .loop r i j => .loop r i (j - 1)
  left_inv a := by
    cases a with
    | o => rfl
    | read r => exact congrArg Letter.read (add_sub_cancel_right r 1)
    | undo r => exact congrArg Letter.undo (sub_add_cancel r 1)
    | loop r i j => exact congrArg (Letter.loop r i) (add_sub_cancel_right j 1)
  right_inv a := by
    cases a with
    | o => rfl
    | read r => exact congrArg Letter.read (sub_add_cancel r 1)
    | undo r => exact congrArg Letter.undo (add_sub_cancel_right r 1)
    | loop r i j => exact congrArg (Letter.loop r i) (sub_add_cancel j 1)

/-- `q` passes at the end of the last round of a loop. -/
def qOut : Letter P u → Bool
  | .loop r i j => decide (¬i.1 + 1 < u r ∧ j = 0)
  | _ => false

/-- `x` passes when the wheel has made a full turn. -/
def xOut : Letter P u → Bool
  | .loop _ _ j => decide (j + 1 = 0)
  | _ => false

theorem qOut_elim : ∀ {a : Letter P u}, qOut a = true → ∃ (r : ZMod P) (i : Fin (u r)),
    a = .loop r i 0 ∧ ¬i.1 + 1 < u r
  | .o, h => absurd h Bool.false_ne_true
  | .read _, h => absurd h Bool.false_ne_true
  | .undo _, h => absurd h Bool.false_ne_true
  | .loop r i j, h => by
    obtain ⟨h1, h2⟩ : ¬i.1 + 1 < u r ∧ j = 0 := of_decide_eq_true h
    exact ⟨r, i, by rw [h2], h1⟩

theorem xOut_elim : ∀ {a : Letter P u}, xOut a = true → ∃ (r : ZMod P) (i : Fin (u r)) (j : ZMod P),
    a = .loop r i j ∧ j + 1 = 0
  | .o, h => absurd h Bool.false_ne_true
  | .read _, h => absurd h Bool.false_ne_true
  | .undo _, h => absurd h Bool.false_ne_true
  | .loop r i j, h => ⟨r, i, j, rfl, of_decide_eq_true h⟩

/-! ### Colours of letters -/

/-- A colour for the letters at which a generator can pass, or to which it goes when it passes. -/
def colour : Letter P u → ℕ
  | .o => 4
  | .read _ => 0
  | .undo _ => 3
  | .loop _ _ j => if j = 0 then 2 else if j + 1 = 0 then 1 else 0

theorem colour_loop_zero (r : ZMod P) (i : Fin (u r)) : colour (.loop r i 0 : Letter P u) = 2 := ite_eq_left rfl

theorem colour_loop_last [Fact (1 < P)] (r : ZMod P) (i : Fin (u r)) {j : ZMod P} (h : j + 1 = 0) :
    colour (.loop r i j : Letter P u) = 1 := by
  have h1 : j ≠ 0 := fun h2 => by
    rw [h2, zero_add] at h
    exact one_ne_zero h
  exact (ite_eq_right h1).trans (ite_eq_left h)

theorem colour_x_in [Fact (1 < P)] {a : Letter P u} (h : xOut a = true) : colour a = 1 := by
  obtain ⟨r, i, j, rfl, h1⟩ := xOut_elim h
  exact colour_loop_last r i h1

theorem colour_x_out {a : Letter P u} (h : xOut a = true) : colour (xPerm a) = 2 := by
  obtain ⟨r, i, j, rfl, h1⟩ := xOut_elim h
  show colour (.loop r i (j + 1) : Letter P u) = 2
  rw [h1]
  exact colour_loop_zero r i

theorem colour_q_in {a : Letter P u} (h : qOut a = true) : colour a = 2 := by
  obtain ⟨r, i, rfl, _⟩ := qOut_elim h
  exact colour_loop_zero r i

theorem colour_q_out [NeZero P] {a : Letter P u} (h : qOut a = true) : colour (qPerm a) = 3 := by
  obtain ⟨r, i, rfl, h1⟩ := qOut_elim h
  rw [qPerm_apply, q_loop_end h1]
  rfl

end Machine

/-! ### The generators, together with the lamps -/

/-- Names for the generators and their inverses. -/
inductive Gen (B : Type) : Type
  /-- The generator `q`. -/
  | q : Gen B
  /-- Its inverse. -/
  | qi : Gen B
  /-- The generator `x`. -/
  | x : Gen B
  /-- Its inverse. -/
  | xi : Gen B
  /-- The lamps with the value `b` on the ray of `o`. -/
  | b (b : B) : Gen B

instance (B : Type) [Finite B] : Finite (Gen B) :=
  Finite.of_surjective
    (fun s : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ B =>
      match s with
      | .inl (.inl _) => Gen.q
      | .inl (.inr _) => Gen.qi
      | .inr (.inl (.inl _)) => Gen.x
      | .inr (.inl (.inr _)) => Gen.xi
      | .inr (.inr b) => Gen.b b)
    fun g => by
      cases g with
      | q => exact ⟨.inl (.inl ()), rfl⟩
      | qi => exact ⟨.inl (.inr ()), rfl⟩
      | x => exact ⟨.inr (.inl (.inl ())), rfl⟩
      | xi => exact ⟨.inr (.inl (.inr ())), rfl⟩
      | b b => exact ⟨.inr (.inr b), rfl⟩

/-- A gate as an element of the group of automorphisms of the tree. -/
def treeGate {Λ : Type} (σ : Perm Λ) (D : Λ → Bool) : TreeAut Λ := ⟨gate σ D, gate_mem_treeAut σ D⟩

theorem treeGate_inv {Λ : Type} (σ : Perm Λ) (D : Λ → Bool) :
    (treeGate σ D)⁻¹ = treeGate σ⁻¹ fun y => D (σ⁻¹ y) := Subtype.ext (gate_inv σ D)

/-- `s` moves the first entry of a letter by `σ`, and its section is `s` at the letters in `I` and `1` elsewhere. -/
structure Works {Λ F : Type} (s : Perm (List (Λ × F))) (σ : Λ → Λ) (I : Λ → Prop) : Prop where
  first : ∀ p : Λ × F, ∃ f : F, s [p] = [(σ p.1, f)]
  pass : ∀ p : Λ × F, I p.1 → IsSection s [p] s
  stop : ∀ p : Λ × F, ¬I p.1 → IsSection s [p] 1

theorem works_gate {Λ : Type} (F : Type) (σ : Perm Λ) (D : Λ → Bool) :
    Works (lift F (treeGate σ D)) σ fun a => D a = true where
  first p := ⟨p.2, pair_ext _ _ (by
    rw [lift_fst]
    exact gate_single σ D p.1) (lift_snd _ _)⟩
  pass p h := lift_section (v := [p]) (gate_section_pass σ D p.1 h)
  stop p h := by
    have h1 := lift_section (F := F) (g := treeGate σ D) (h := 1) (v := [p]) (gate_section_stop σ D p.1 h)
    rwa [map_one] at h1

theorem works_lamp {Λ F B : Type} [Group B] [MulAction B F] (o : Λ) (b : B) :
    Works (lamp F (flag (ray o) b)) (fun a => a) fun a => a = o where
  first p := ⟨flag (ray o) b [] • p.2, rfl⟩
  pass p h := lamp_ray_section_pos b p h
  stop p h := lamp_ray_section_neg b p h

section Moves

variable {P : ℕ} [NeZero P] {u : ZMod P → ℕ} {B : Type}

/-- What the generators do with the letters. -/
noncomputable def move : Gen B → Letter P u → Letter P u
  | .q => qPerm
  | .qi => ⇑(qPerm⁻¹ : Perm (Letter P u))
  | .x => xPerm
  | .xi => ⇑(xPerm⁻¹ : Perm (Letter P u))
  | .b _ => fun a => a

/-- The letters at which the generators pass. -/
def passes : Gen B → Letter P u → Prop
  | .q => fun a => qOut a = true
  | .qi => fun a => qOut ((qPerm⁻¹ : Perm (Letter P u)) a) = true
  | .x => fun a => xOut a = true
  | .xi => fun a => xOut ((xPerm⁻¹ : Perm (Letter P u)) a) = true
  | .b _ => fun a => a = .o

/-- The colour of the letters at which a generator passes. -/
def colourIn : Gen B → ℕ
  | .q => 2
  | .qi => 3
  | .x => 1
  | .xi => 2
  | .b _ => 4

/-- The colour of the letters to which a generator goes when it passes. -/
def colourOut : Gen B → ℕ
  | .q => 3
  | .qi => 2
  | .x => 2
  | .xi => 1
  | .b _ => 4

theorem colour_in [Fact (1 < P)] : ∀ (g : Gen B) {a : Letter P u}, passes g a → colour a = colourIn g
  | .q, _, h => colour_q_in h
  | .qi, a, h => by
    have h1 := colour_q_out h
    rwa [perm_apply_inv] at h1
  | .x, _, h => colour_x_in h
  | .xi, a, h => by
    have h1 := colour_x_out h
    rwa [perm_apply_inv] at h1
  | .b _, a, h => by
    have h1 : a = .o := h
    rw [h1]
    rfl

theorem colour_out [Fact (1 < P)] : ∀ (g : Gen B) {a : Letter P u}, passes g a → colour (move g a) = colourOut g
  | .q, _, h => colour_q_out h
  | .qi, _, h => colour_q_in h
  | .x, _, h => colour_x_out h
  | .xi, _, h => colour_x_in h
  | .b _, a, h => by
    have h1 : a = .o := h
    rw [h1]
    rfl

end Moves

section Generators

variable {P : ℕ} [NeZero P] {u : ZMod P → ℕ} {F B : Type} [Group B] [MulAction B F]

/-- The generators as automorphisms of the tree of pairs. -/
noncomputable def ev (u : ZMod P → ℕ) (F : Type) [MulAction B F] : Gen B → Perm (List (Letter P u × F))
  | .q => lift F (treeGate qPerm qOut)
  | .qi => lift F (treeGate qPerm⁻¹ fun y => qOut (qPerm⁻¹ y))
  | .x => lift F (treeGate xPerm xOut)
  | .xi => lift F (treeGate xPerm⁻¹ fun y => xOut (xPerm⁻¹ y))
  | .b b => lamp F (flag (ray .o) b)

theorem works_ev : ∀ g : Gen B, Works (ev u F g) (move g) (passes g)
  | .q => works_gate F qPerm qOut
  | .qi => works_gate F qPerm⁻¹ fun y => qOut (qPerm⁻¹ y)
  | .x => works_gate F xPerm xOut
  | .xi => works_gate F xPerm⁻¹ fun y => xOut (xPerm⁻¹ y)
  | .b b => works_lamp (F := F) (Letter.o : Letter P u) b

theorem ev_qi : ev (B := B) u F .qi = (ev (B := B) u F .q)⁻¹ :=
  (congrArg (lift F) (treeGate_inv qPerm qOut).symm).trans (map_inv (lift F) _)

theorem ev_xi : ev (B := B) u F .xi = (ev (B := B) u F .x)⁻¹ :=
  (congrArg (lift F) (treeGate_inv xPerm xOut).symm).trans (map_inv (lift F) _)

theorem ev_b_one : ev u F (.b (1 : B)) = 1 := (congrArg (lamp F) (flag_one _)).trans (map_one _)

theorem ev_b_mul (b b' : B) : ev u F (.b b) * ev u F (.b b') = ev u F (.b (b * b')) :=
  ((congrArg (lamp F) (flag_mul _ b b')).trans (map_mul _ _ _)).symm

theorem ev_b_inv (b : B) : (ev u F (.b b))⁻¹ = ev u F (.b b⁻¹) :=
  (map_inv (lamp F) (flag (ray (Letter.o : Letter P u)) b)).symm.trans
    (congrArg (lamp F) (flag_inv (ray (Letter.o : Letter P u)) b))

/-- If `t` passes and then `s` passes, the two together are one generator, or it is `q` after `x`, or `x⁻¹` after
`q⁻¹`. -/
theorem merge_or [Fact (1 < P)] (s t : Gen B) {a : Letter P u} (ht : passes t a) (hs : passes s (move t a)) :
    (∃ g : Gen B, ev u F s * ev u F t = ev u F g) ∨ (s = .q ∧ t = .x) ∨ (s = .xi ∧ t = .qi) := by
  have h : colourOut t = colourIn s := (colour_out t ht).symm.trans (colour_in s hs)
  cases t with
  | q =>
    cases s with
    | qi => exact Or.inl ⟨.b 1, by rw [ev_qi, ev_b_one, inv_mul_cancel]⟩
    | q => exact absurd h (by simp [colourIn, colourOut])
    | x => exact absurd h (by simp [colourIn, colourOut])
    | xi => exact absurd h (by simp [colourIn, colourOut])
    | b b => exact absurd h (by simp [colourIn, colourOut])
  | qi =>
    cases s with
    | q => exact Or.inl ⟨.b 1, by rw [ev_qi, ev_b_one, mul_inv_cancel]⟩
    | xi => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | qi => exact absurd h (by simp [colourIn, colourOut])
    | x => exact absurd h (by simp [colourIn, colourOut])
    | b b => exact absurd h (by simp [colourIn, colourOut])
  | x =>
    cases s with
    | xi => exact Or.inl ⟨.b 1, by rw [ev_xi, ev_b_one, inv_mul_cancel]⟩
    | q => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | qi => exact absurd h (by simp [colourIn, colourOut])
    | x => exact absurd h (by simp [colourIn, colourOut])
    | b b => exact absurd h (by simp [colourIn, colourOut])
  | xi =>
    cases s with
    | x => exact Or.inl ⟨.b 1, by rw [ev_xi, ev_b_one, mul_inv_cancel]⟩
    | q => exact absurd h (by simp [colourIn, colourOut])
    | qi => exact absurd h (by simp [colourIn, colourOut])
    | xi => exact absurd h (by simp [colourIn, colourOut])
    | b b => exact absurd h (by simp [colourIn, colourOut])
  | b b =>
    cases s with
    | b b' => exact Or.inl ⟨.b (b' * b), ev_b_mul b' b⟩
    | q => exact absurd h (by simp [colourIn, colourOut])
    | qi => exact absurd h (by simp [colourIn, colourOut])
    | x => exact absurd h (by simp [colourIn, colourOut])
    | xi => exact absurd h (by simp [colourIn, colourOut])

/-- The generators, their inverses, and the lamps on the ray of `o`. -/
def gensSet (B : Type) [Group B] (u : ZMod P → ℕ) (F : Type) [MulAction B F] : Set (Perm (List (Letter P u × F))) :=
  Set.range fun g : Gen B => ev u F g

theorem ev_mem (g : Gen B) : ev u F g ∈ gensSet B u F := ⟨g, rfl⟩

theorem one_mem_gensSet : (1 : Perm (List (Letter P u × F))) ∈ gensSet B u F := ⟨.b 1, ev_b_one⟩

/-- The section of a generator at a letter. -/
theorem ev_letter (g : Gen B) (p : Letter P u × F) : ∃ h ∈ gensSet B u F, IsSection (ev u F g) [p] h := by
  by_cases h : passes g p.1
  · exact ⟨_, ev_mem g, (works_ev g).pass p h⟩
  · exact ⟨1, one_mem_gensSet, (works_ev g).stop p h⟩

theorem length_ev : ∀ (g : Gen B) (w : List (Letter P u × F)), (ev u F g w).length = w.length
  | .q, w => length_lift _ w
  | .qi, w => length_lift _ w
  | .x, w => length_lift _ w
  | .xi, w => length_lift _ w
  | .b _, w => length_lamp _ w

/-- **Three factors become two.** -/
theorem isTripleSet_gens [Fact (1 < P)] : IsTripleSet (gensSet B u F) where
  one_mem := one_mem_gensSet
  inv_mem := by
    rintro _ ⟨g, rfl⟩
    cases g with
    | q => exact ⟨.qi, ev_qi⟩
    | qi => exact ⟨.q, by
        show ev u F .q = (ev u F .qi)⁻¹
        rw [ev_qi, inv_inv]⟩
    | x => exact ⟨.xi, ev_xi⟩
    | xi => exact ⟨.x, by
        show ev u F .x = (ev u F .xi)⁻¹
        rw [ev_xi, inv_inv]⟩
    | b b => exact ⟨.b b⁻¹, (ev_b_inv b).symm⟩
  length_eq := by
    rintro _ ⟨g, rfl⟩ w
    exact length_ev g w
  letter := by
    rintro _ ⟨g, rfl⟩ p
    exact ev_letter g p
  triple := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ p
    obtain ⟨f, h1⟩ := (works_ev (F := F) t).first p
    obtain ⟨f', h2⟩ := (works_ev (F := F) s).first (move t p.1, f)
    have h3 : (ev u F s * ev u F t) [p] = [(move s (move t p.1), f')] := by
      rw [Perm.mul_apply, h1, h2]
    show ∃ h ∈ gensSet B u F, ∃ k ∈ gensSet B u F, IsSection (ev u F r * ev u F s * ev u F t) [p] (h * k)
    rw [mul_assoc]
    obtain ⟨r', hr', hr⟩ := ev_letter r (move s (move t p.1), f')
    have hr1 : IsSection (ev u F r) ((ev u F s * ev u F t) [p]) r' := by rwa [h3]
    by_cases ht : passes t p.1
    · have ht1 := (works_ev (F := F) t).pass p ht
      by_cases hs : passes s (move t p.1)
      · have hs1 : IsSection (ev u F s) (ev u F t [p]) (ev u F s) := by
          rw [h1]
          exact (works_ev (F := F) s).pass _ hs
        have hst := ht1.mul hs1
        by_cases hr2 : passes r (move s (move t p.1))
        · have hr3 : IsSection (ev u F r) ((ev u F s * ev u F t) [p]) (ev u F r) := by
            rw [h3]
            exact (works_ev (F := F) r).pass _ hr2
          have hrst := hst.mul hr3
          rcases merge_or (F := F) s t ht hs with ⟨g, h4⟩ | h4
          · exact ⟨_, ev_mem r, _, ev_mem g, by
              rw [← h4]
              exact hrst⟩
          · rcases merge_or (F := F) r s hs hr2 with ⟨g, h5⟩ | h5
            · refine ⟨_, ev_mem g, _, ev_mem t, ?_⟩
              rw [← h5, mul_assoc]
              exact hrst
            · exfalso
              rcases h4 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h5 with ⟨_, h6⟩ | ⟨_, h6⟩ <;> exact nomatch h6
        · have hr3 : IsSection (ev u F r) ((ev u F s * ev u F t) [p]) 1 := by
            rw [h3]
            exact (works_ev (F := F) r).stop _ hr2
          have hrst := hst.mul hr3
          rw [one_mul] at hrst
          exact ⟨_, ev_mem s, _, ev_mem t, hrst⟩
      · have hs1 : IsSection (ev u F s) (ev u F t [p]) 1 := by
          rw [h1]
          exact (works_ev (F := F) s).stop _ hs
        have hst := ht1.mul hs1
        rw [one_mul] at hst
        exact ⟨r', hr', _, ev_mem t, hst.mul hr1⟩
    · have ht1 := (works_ev (F := F) t).stop p ht
      obtain ⟨s', hs', hs⟩ := ev_letter (F := F) s (move t p.1, f)
      have hs1 : IsSection (ev u F s) (ev u F t [p]) s' := by rwa [h1]
      have hst := ht1.mul hs1
      rw [mul_one] at hst
      exact ⟨r', hr', s', hs', hst.mul hr1⟩

theorem finite_gensSet [Finite B] : (gensSet B u F).Finite := Set.finite_range _

/-- The group generated by `q`, `x` and the lamps on the ray of `o` is contracting. -/
theorem isContracting_gens [Fact (1 < P)] [Finite B] : IsContracting (Subgroup.closure (gensSet B u F)) :=
  isTripleSet_gens.isContracting finite_gensSet

theorem closure_gens_le : Subgroup.closure (gensSet B u F) ≤ bigGroup F B (.o : Letter P u) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨g, rfl⟩
  refine Subgroup.subset_closure ?_
  cases g with
  | q => exact Or.inl ⟨_, rfl⟩
  | qi => exact Or.inl ⟨_, rfl⟩
  | x => exact Or.inl ⟨_, rfl⟩
  | xi => exact Or.inl ⟨_, rfl⟩
  | b b => exact Or.inr ⟨b, rfl⟩

end Generators

/-! ### The run of the machine -/

section Wheel

variable {P : ℕ} {u : ZMod P → ℕ}

/-- The generator `x` on words of letters. -/
def xGate (u : ZMod P → ℕ) : Perm (List (Letter P u)) := gate xPerm xOut

theorem xGate_o (n : ℕ) (v : List (Letter P u)) : (xGate u ^ n) (.o :: v) = .o :: v :=
  pow_fix _ _ (gate_stop xPerm xOut .o Bool.false_ne_true v) n

theorem xGate_read (r : ZMod P) (v : List (Letter P u)) :
    ∀ n : ℕ, (xGate u ^ n) (.read r :: v) = .read (r + n) :: v
  | 0 => by rw [pow_zero, Perm.one_apply, Nat.cast_zero, add_zero]
  | n + 1 => by
    rw [pow_succ', Perm.mul_apply, xGate_read r v n, Nat.cast_succ, ← add_assoc]
    exact gate_stop xPerm xOut (.read (r + (n : ZMod P))) Bool.false_ne_true v

theorem xGate_undo (r : ZMod P) (v : List (Letter P u)) :
    ∀ n : ℕ, (xGate u ^ n) (.undo r :: v) = .undo (r - n) :: v
  | 0 => by rw [pow_zero, Perm.one_apply, Nat.cast_zero, sub_zero]
  | n + 1 => by
    rw [pow_succ', Perm.mul_apply, xGate_undo r v n, Nat.cast_succ, ← sub_sub]
    exact gate_stop xPerm xOut (.undo (r - (n : ZMod P))) Bool.false_ne_true v

/-- The wheel: `x ^ m` turns it by `m` positions and passes once in every full turn. -/
theorem xGate_loop (r : ZMod P) (i : Fin (u r)) (v : List (Letter P u)) :
    ∀ m : ℕ, (xGate u ^ m) (.loop r i 0 :: v) = .loop r i (m : ZMod P) :: (xGate u ^ (m / P)) v
  | 0 => by rw [pow_zero, Perm.one_apply, Nat.cast_zero, Nat.zero_div, pow_zero, Perm.one_apply]
  | m + 1 => by
    rw [pow_succ', Perm.mul_apply, xGate_loop r i v m]
    by_cases h : (m : ZMod P) + 1 = 0
    · have h1 : P ∣ m + 1 := (ZMod.natCast_eq_zero_iff (m + 1) P).1 (by rw [Nat.cast_succ, h])
      rw [Nat.succ_div_of_dvd h1, pow_succ', Perm.mul_apply, Nat.cast_succ]
      exact gate_pass xPerm xOut (.loop r i (m : ZMod P)) (decide_eq_true h) _
    · have h1 : ¬P ∣ m + 1 := fun h2 => h (by rw [← Nat.cast_succ, (ZMod.natCast_eq_zero_iff (m + 1) P).2 h2])
      rw [Nat.succ_div_of_not_dvd h1, Nat.cast_succ]
      exact gate_stop xPerm xOut (.loop r i (m : ZMod P)) (fun h2 => h (of_decide_eq_true h2)) _

theorem xGate_loop_add (r : ZMod P) (i : Fin (u r)) (v : List (Letter P u)) (n m : ℕ) :
    (xGate u ^ n) (.loop r i (m : ZMod P) :: (xGate u ^ (m / P)) v) =
      .loop r i ((n + m : ℕ) : ZMod P) :: (xGate u ^ ((n + m) / P)) v := by
  rw [← xGate_loop r i v m, ← Perm.mul_apply, ← pow_add, xGate_loop r i v (n + m)]

/-- Powers of an automorphism that comes back to `o` after `p` steps. -/
theorem return_pow {T T' : Perm (List (Letter P u))} {p : ℕ}
    (hT : ∀ v : List (Letter P u), (T ^ p) (.o :: v) = .o :: T' v) (v : List (Letter P u)) :
    ∀ a : ℕ, (T ^ (p * a)) (.o :: v) = .o :: (T' ^ a) v
  | 0 => by rw [Nat.mul_zero, pow_zero, Perm.one_apply, pow_zero, Perm.one_apply]
  | a + 1 => by
    rw [show p * (a + 1) = p + p * a by ring, pow_add, Perm.mul_apply, return_pow hT v a, hT, pow_succ', Perm.mul_apply]

theorem fixes_down {T T' : Perm (List (Letter P u))} {p : ℕ} (hp : 1 < p)
    (hT : ∀ v : List (Letter P u), (T ^ p) (.o :: v) = .o :: T' v)
    (hearly : ∀ k : ℕ, 0 < k → k < p → ∀ v w : List (Letter P u), (T ^ k) (.o :: v) ≠ .o :: w) {M : ℕ} (hM : 0 < M)
    (hfix : ∀ m : ℕ, (T ^ M) (List.replicate m .o) = List.replicate m .o) :
    ∃ a : ℕ, 0 < a ∧ a < M ∧ ∀ m : ℕ, (T' ^ a) (List.replicate m .o) = List.replicate m .o := by
  have h1 : ∀ v : List (Letter P u), (T ^ M) (.o :: v) = (T ^ (M % p)) (.o :: (T' ^ (M / p)) v) := fun v => by
    rw [← return_pow hT v (M / p), ← Perm.mul_apply, ← pow_add, Nat.mod_add_div]
  have h2 : M % p = 0 := by
    by_contra h3
    have h4 := hfix 1
    rw [List.replicate_succ, h1] at h4
    exact hearly (M % p) (Nat.pos_of_ne_zero h3) (Nat.mod_lt _ (by omega)) _ _ h4
  have h3 : p * (M / p) = M := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
  have h4 : 0 < M / p := Nat.pos_of_ne_zero fun h5 => by
    rw [h5, Nat.mul_zero] at h3
    omega
  refine ⟨M / p, h4, Nat.div_lt_self hM hp, fun m => ?_⟩
  have h5 := hfix (m + 1)
  rw [List.replicate_succ, h1, h2, pow_zero, Perm.one_apply] at h5
  exact (List.cons.inj h5).2

end Wheel

section Run

variable {P : ℕ} [NeZero P] {u : ZMod P → ℕ}

/-- The generator `q` on words of letters. -/
noncomputable def qGate (u : ZMod P → ℕ) : Perm (List (Letter P u)) := gate qPerm qOut

/-- The element `q x ^ n`: first `x ^ n`, then `q`. -/
noncomputable def word (u : ZMod P → ℕ) (n : ℕ) : Perm (List (Letter P u)) := qGate u * xGate u ^ n

variable {n : ℕ} {r : ZMod P}

theorem word_apply (n : ℕ) (w : List (Letter P u)) : word u n w = qGate u ((xGate u ^ n) w) := rfl

theorem run_one (n : ℕ) (v : List (Letter P u)) : word u n (.o :: v) = .read 0 :: v := by
  rw [word_apply, xGate_o]
  exact gate_stop qPerm qOut .o Bool.false_ne_true v

theorem run_two (hr : (n : ZMod P) = r) (v : List (Letter P u)) :
    (word u n ^ 2) (.o :: v) = qFun (.read r) :: v := by
  rw [pow_two, Perm.mul_apply, run_one, word_apply, xGate_read, zero_add, hr]
  exact gate_stop qPerm qOut (.read r) Bool.false_ne_true v

/-- The loop, round by round. -/
theorem run_loop (hr : (n : ZMod P) = r) (v : List (Letter P u)) : ∀ (i : ℕ) (hi : i < u r),
    (word u n ^ (2 + i)) (.o :: v) = .loop r ⟨i, hi⟩ ((i * n : ℕ) : ZMod P) :: (xGate u ^ (i * n / P)) v
  | 0, hi => by
    rw [Nat.add_zero, run_two hr, q_read_pos hi, Nat.zero_mul, Nat.cast_zero, Nat.zero_div, pow_zero, Perm.one_apply]
  | i + 1, hi => by
    rw [← Nat.add_assoc, pow_succ', Perm.mul_apply, run_loop hr v i (Nat.lt_of_succ_lt hi), word_apply,
      xGate_loop_add, show n + i * n = (i + 1) * n by ring]
    refine (gate_stop qPerm qOut _ (fun h => ?_) _).trans ?_
    · exact (of_decide_eq_true h : ¬i + 1 < u r ∧ _).1 hi
    · rw [qPerm_apply, q_loop_lt _ hi]

/-- The end of the loop: `q` passes. -/
theorem run_end (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) (hr : (n : ZMod P) = r) (h0 : 0 < u r)
    (v : List (Letter P u)) : (word u n ^ (2 + u r)) (.o :: v) = .undo r :: word u (next u n) v := by
  obtain ⟨i, hi⟩ : ∃ i, u r = i + 1 := ⟨u r - 1, by omega⟩
  have hi' : i < u r := by omega
  have h1 : ((u r * n : ℕ) : ZMod P) = 0 := by rw [Nat.cast_mul, hr, hu r]
  have h2 : n + i * n = u r * n := by
    rw [hi]
    ring
  have h3 : ¬i + 1 < u r := by omega
  have h4 : next u n = u r * n / P := by rw [next, hr]
  rw [show 2 + u r = 2 + i + 1 by omega, pow_succ', Perm.mul_apply, run_loop hr v i hi', word_apply, xGate_loop_add, h2,
    h1, h4]
  have h5 : qOut (.loop r ⟨i, hi'⟩ 0 : Letter P u) = true :=
    decide_eq_true (show ¬i + 1 < u r ∧ (0 : ZMod P) = 0 from ⟨h3, rfl⟩)
  refine (gate_pass qPerm qOut (.loop r ⟨i, hi'⟩ 0) h5 _).trans ?_
  rw [qPerm_apply, q_loop_end (u := u) (r := r) (i := ⟨i, hi'⟩) h3]
  rfl

/-- The end of the reading if there is no loop. -/
theorem run_end_zero (hr : (n : ZMod P) = r) (h0 : u r = 0) (v : List (Letter P u)) :
    (word u n ^ 2) (.o :: v) = .undo r :: v := by
  rw [run_two hr, q_read_neg (by omega)]

/-- The way back to `o`. -/
theorem run_back (hr : (n : ZMod P) = r) (v : List (Letter P u)) : word u n (.undo r :: v) = .o :: v := by
  rw [word_apply, xGate_undo, hr, sub_self]
  refine (gate_stop qPerm qOut (.undo 0) Bool.false_ne_true v).trans ?_
  rw [qPerm_apply, q_undo_zero]

/-- **One step.** `(q x ^ n) ^ (3 + u n)` fixes `o` and does `q x ^ (next u n)` behind it. -/
theorem run_total (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) (hr : (n : ZMod P) = r) (h0 : 0 < u r)
    (v : List (Letter P u)) : (word u n ^ (3 + u r)) (.o :: v) = .o :: word u (next u n) v := by
  rw [show 3 + u r = 2 + u r + 1 by omega, pow_succ', Perm.mul_apply, run_end hu hr h0, run_back hr]

/-- **The halt.** If `u n = 0`, then `(q x ^ n) ^ 3` fixes all words that begin with `o`. -/
theorem run_halt (hr : (n : ZMod P) = r) (h0 : u r = 0) (v : List (Letter P u)) :
    (word u n ^ 3) (.o :: v) = .o :: v := by
  rw [pow_succ', Perm.mul_apply, run_end_zero hr h0, run_back hr]

/-- Smaller powers do not fix the letter `o`. -/
theorem run_early (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) (hr : (n : ZMod P) = r) (h0 : 0 < u r) {k : ℕ}
    (hk : 0 < k) (hk' : k < 3 + u r) (v w : List (Letter P u)) : (word u n ^ k) (.o :: v) ≠ .o :: w := by
  rcases Nat.lt_or_ge k 2 with h1 | h1
  · obtain rfl : k = 1 := by omega
    rw [pow_one, run_one]
    exact fun h => nomatch (List.cons.inj h).1
  · obtain ⟨i, rfl⟩ : ∃ i, k = 2 + i := ⟨k - 2, by omega⟩
    rcases Nat.lt_or_ge i (u r) with h2 | h2
    · rw [run_loop hr v i h2]
      exact fun h => nomatch (List.cons.inj h).1
    · obtain rfl : i = u r := by omega
      rw [run_end hu hr h0]
      exact fun h => nomatch (List.cons.inj h).1

/-! ### The orbit of `o o o ...` is finite exactly if the number halts -/

theorem halts_of_fixes (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) : ∀ (M n : ℕ), 0 < M →
    (∀ m : ℕ, (word u n ^ M) (List.replicate m .o) = List.replicate m .o) → HaltsAt u n := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro n hM hfix
    rcases Nat.eq_zero_or_pos (u (n : ZMod P)) with h0 | h0
    · exact ⟨0, h0⟩
    · obtain ⟨a, h1, h2, h3⟩ := fixes_down (p := 3 + u (n : ZMod P)) (by omega) (run_total hu rfl h0)
        (fun k hk hk' v w => run_early hu rfl h0 hk hk' v w) hM hfix
      exact haltsAt_next n (ih a h2 (next u n) h1 h3)

theorem fixes_of_halts (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) : ∀ k n : ℕ,
    u (((next u)^[k] n : ℕ) : ZMod P) = 0 →
      ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, (word u n ^ M) (List.replicate m .o) = List.replicate m .o := by
  have hnil : ∀ (M n : ℕ), (word u n ^ M) [] = [] := fun M n => pow_fix _ _ (by
    rw [word_apply, pow_fix (xGate u) [] rfl n]
    rfl) M
  have hstop : ∀ n : ℕ, u (n : ZMod P) = 0 →
      ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, (word u n ^ M) (List.replicate m .o) = List.replicate m .o := fun n h0 =>
    ⟨3, by omega, fun m => by
      cases m with
      | zero => exact hnil 3 n
      | succ m =>
        rw [List.replicate_succ]
        exact run_halt rfl h0 _⟩
  intro k
  induction k with
  | zero => exact fun n h => hstop n h
  | succ k ih =>
    intro n h
    rcases Nat.eq_zero_or_pos (u (n : ZMod P)) with h0 | h0
    · exact hstop n h0
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨M, hM, h1⟩ := ih (next u n) h
      refine ⟨(3 + u (n : ZMod P)) * M, Nat.mul_pos (by omega) hM, fun m => ?_⟩
      cases m with
      | zero => exact hnil _ n
      | succ m =>
        rw [List.replicate_succ, return_pow (run_total hu rfl h0), h1]

/-- **The orbit of `o o o ...` under `q x ^ n` is finite if and only if `n` halts.** -/
theorem fixes_iff_halts (hu : ∀ r : ZMod P, ((u r : ℕ) : ZMod P) * r = 0) (n : ℕ) :
    (∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, (word u n ^ M) (List.replicate m .o) = List.replicate m .o) ↔ HaltsAt u n :=
  ⟨fun ⟨M, hM, h⟩ => halts_of_fixes hu M n hM h, fun ⟨k, h⟩ => fixes_of_halts hu k n h⟩

end Run

end ContractingConjugacyProblem
