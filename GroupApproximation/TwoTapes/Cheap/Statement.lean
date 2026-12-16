import GroupApproximation.Sofic.OperatorMF
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Cheap copies and a doubled switch: definitions and statement

This is the theorem of the page `cheap-copies-and-doubled-switch-are-not-mf`.  This file has the definitions and the
statement, and no proof.  To compare it with the page, read only this file; from outside it uses `IsOperatorMF` in
`Sofic/OperatorMF.lean` and Mathlib.

A group `G` contains a finitely generated group `A` that works in infinitely many rooms.  For `b` in a larger group
`P`, `copy k b` is the copy of `b` in the room `k`, and `everywhere b` does in every room what `b` does.  The element
`zoom k` carries `a` to its copy in the room `k`.  Each room `k` has a switch, which the copies in the other rooms do not
feel, and conjugation by the copy of `check` in the room `k` multiplies this switch by `c`.  A letter `t` doubles `c`.

* `CheapCopies G`: the hypotheses, with the numbers (C1) to (C4) of the page;
* `IsAsymptotic d φ`: the matrices `φ n g` are unitary and multiply better and better as `n` grows, in the operator norm;
* `Statement`: in all such matrices, those of `c` tend to `1`; and if `c ≠ 1` and `G` is countable, then `G` is not MF.

What the words of the page mean here:

* *finitely generated* is `Subgroup.FG`, *countable* is `Countable`, *infinite* is `Infinite`, all from Mathlib;
* *MF* is `IsOperatorMF`: there is an injective homomorphism from `G` to the group of all sequences of unitary matrices,
  of any positive sizes, modulo the sequences that tend to `1` in the operator norm;
* `‖ ‖` is the operator norm of a matrix, that is, its largest singular value (`Matrix.Norms.L2Operator`);
* "`A` lies in `[P, P]`" is a homomorphism `incl` from `A` to `P` with values in `[P, P]`.  On the page it is an inclusion.
  Here injectivity is not a hypothesis, because it follows from `zoom_copy`;
* `G` and `P` are types in the lowest universe.  A countable group is isomorphic to such a group.
-/

namespace GroupApproximation.TwoTapes.Cheap

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- **The hypotheses.** -/
structure CheapCopies (G : Type) [Group G] where
  /-- the group that is copied -/
  A : Subgroup G
  finGen : A.FG
  /-- a larger group, all of which is copied -/
  P : Type
  [groupP : Group P]
  incl : A →* P
  /-- `A` lies in the commutator subgroup of `P` -/
  incl_mem : ∀ a, incl a ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆
  /-- the rooms -/
  Room : Type
  [infinite : Infinite Room]
  copy : Room → P →* A
  everywhere : P →* A
  c : G
  t : G
  check : A
  zoom : Room → G
  switch : Room → G
  /-- (C1) copies in different rooms commute -/
  copy_comm : ∀ j k, j ≠ k → ∀ b b' : P, Commute (copy j b : G) (copy k b' : G)
  /-- (C1) what `everywhere b` does outside the room `k` is not felt in the room `k` -/
  everywhere_comm : ∀ (b : P) (k : Room) (b' : P),
    Commute ((everywhere b : G) * (copy k b : G)⁻¹) (copy k b' : G)
  /-- (C2) -/
  zoom_copy : ∀ (k : Room) (a : A), zoom k * (a : G) * (zoom k)⁻¹ = copy k (incl a)
  /-- (C3) a switch commutes with the copies of `A` in the other rooms -/
  switch_comm : ∀ j k, j ≠ k → ∀ a : A, Commute (switch k) (copy j (incl a) : G)
  /-- (C3) the check of a room multiplies the switch of this room by `c` -/
  check_switch : ∀ k, (copy k (incl check) : G) * switch k = c * switch k * (copy k (incl check) : G)
  c_comm : ∀ a : A, Commute c (a : G)
  c_comm_zoom : ∀ k, Commute c (zoom k)
  c_comm_switch : ∀ k, Commute c (switch k)
  /-- (C4) -/
  t_comm : ∀ a : A, Commute t (a : G)
  t_double : t * c * t⁻¹ = c ^ 2

attribute [instance] CheapCopies.groupP CheapCopies.infinite

/-- Unitary matrices `φ n g` of the sizes `d n`, for all `g` in `G`, such that the operator norm of
`φ n (g * h) - φ n g * φ n h` tends to `0` for all `g` and `h`. -/
def IsAsymptotic {G : Type} [Group G] (d : ℕ → ℕ) (φ : ∀ n, G → Matrix.unitaryGroup (Fin (d n)) ℂ) : Prop :=
  ∀ g h : G, Tendsto (fun n => ‖(φ n (g * h) : Matrix (Fin (d n)) (Fin (d n)) ℂ)
    - (φ n g : Matrix (Fin (d n)) (Fin (d n)) ℂ) * (φ n h : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖) atTop (𝓝 0)

/-- **The statement.**  It is proved in `Main.lean`. -/
def Statement : Prop :=
  (∀ (G : Type) [Group G] (H : CheapCopies G) (d : ℕ → ℕ) (φ : ∀ n, G → Matrix.unitaryGroup (Fin (d n)) ℂ),
    IsAsymptotic d φ → Tendsto (fun n => ‖(φ n H.c : Matrix (Fin (d n)) (Fin (d n)) ℂ) - 1‖) atTop (𝓝 0)) ∧
  ∀ (G : Type) [Group G] [Countable G] (H : CheapCopies G), H.c ≠ 1 → ¬ IsOperatorMF G

end GroupApproximation.TwoTapes.Cheap
