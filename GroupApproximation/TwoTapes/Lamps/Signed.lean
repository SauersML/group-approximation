import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Int.Order.Units

/-!
# Signed permutations and states of lamps

A signed permutation of a set `X` of positions is a permutation together with a sign at every position.
It moves a state, a finite set of lit lamps with a sign: the lamps are carried along, and the sign is
multiplied by the signs of the lit lamps.  So the permutations and the moves `Z J` of the text are
signed permutations.

* `move` is this action, a homomorphism to the permutations of the states;
* `switch p` switches the lamp at `p`, and `central` changes the sign;
* `move_switch_of_pos`, `move_switch_of_neg` are the only relations needed later.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Equiv
open scoped symmDiff

/-- A permutation with a sign at every position. -/
@[ext] structure SPerm (X : Type*) where
  /-- the permutation -/
  perm : Perm X
  /-- the sign collected by a lamp that stands at the given position before the move -/
  sgn : X → ℤˣ

namespace SPerm

variable {X Y T I : Type*}

instance : Mul (SPerm X) := ⟨fun u v => ⟨u.perm * v.perm, fun p => v.sgn p * u.sgn (v.perm p)⟩⟩
instance : One (SPerm X) := ⟨⟨1, fun _ => 1⟩⟩
instance : Inv (SPerm X) := ⟨fun u => ⟨u.perm⁻¹, fun p => u.sgn (u.perm⁻¹ p)⟩⟩

@[simp] theorem mul_perm (u v : SPerm X) : (u * v).perm = u.perm * v.perm := rfl
@[simp] theorem mul_sgn (u v : SPerm X) (p : X) : (u * v).sgn p = v.sgn p * u.sgn (v.perm p) := rfl
@[simp] theorem one_perm : (1 : SPerm X).perm = 1 := rfl
@[simp] theorem one_sgn (p : X) : (1 : SPerm X).sgn p = 1 := rfl

instance : Group (SPerm X) := Group.ofLeftAxioms
  (fun a b c => SPerm.ext (mul_assoc a.perm b.perm c.perm)
    (funext fun p => (mul_assoc (c.sgn p) (b.sgn (c.perm p)) (a.sgn (b.perm (c.perm p)))).symm))
  (fun a => SPerm.ext (one_mul a.perm) (funext fun p => mul_one (a.sgn p)))
  (fun a => SPerm.ext (inv_mul_cancel a.perm) (funext fun p => by
    show a.sgn p * a.sgn (a.perm⁻¹ (a.perm p)) = 1
    rw [show a.perm⁻¹ (a.perm p) = p from a.perm.symm_apply_apply p, Int.units_mul_self]))

/-- To compare two signed permutations it is enough to look at the positions in any parametrisation. -/
theorem ext_of_equiv (e : Y ≃ X) {u v : SPerm X} (h₁ : ∀ y, u.perm (e y) = v.perm (e y))
    (h₂ : ∀ y, u.sgn (e y) = v.sgn (e y)) : u = v :=
  SPerm.ext (Equiv.ext fun x => by simpa only [apply_symm_apply] using h₁ (e.symm x))
    (funext fun x => by simpa only [apply_symm_apply] using h₂ (e.symm x))

/-- A permutation, with all signs `1`. -/
def ofPerm : Perm X →* SPerm X where
  toFun f := ⟨f, fun _ => 1⟩
  map_one' := rfl
  map_mul' _ _ := SPerm.ext rfl (funext fun _ => (one_mul (1 : ℤˣ)).symm)

@[simp] theorem ofPerm_perm (f : Perm X) : (ofPerm f).perm = f := rfl
@[simp] theorem ofPerm_sgn (f : Perm X) (p : X) : (ofPerm f).sgn p = 1 := rfl

/-- The move `Z` of the whole set: every lit lamp changes the sign. -/
def neg (X : Type*) : SPerm X := ⟨1, fun _ => -1⟩

@[simp] theorem neg_perm : (neg X).perm = 1 := rfl
@[simp] theorem neg_sgn (p : X) : (neg X).sgn p = -1 := rfl

theorem neg_mul_self : neg X * neg X = 1 :=
  SPerm.ext (one_mul (1 : Perm X)) (funext fun _ => Int.units_mul_self (-1))

/-- Rename the positions. -/
def relabel (e : X ≃ Y) : SPerm X →* SPerm Y where
  toFun u := ⟨e.permCongr u.perm, fun y => u.sgn (e.symm y)⟩
  map_one' := SPerm.ext (Equiv.ext fun y => e.apply_symm_apply y) rfl
  map_mul' u v := SPerm.ext
    (Equiv.ext fun y => by
      show e (u.perm (v.perm (e.symm y))) = e (u.perm (e.symm (e (v.perm (e.symm y)))))
      rw [symm_apply_apply])
    (funext fun y => by
      show v.sgn (e.symm y) * u.sgn (v.perm (e.symm y))
        = v.sgn (e.symm y) * u.sgn (e.symm (e (v.perm (e.symm y))))
      rw [symm_apply_apply])

@[simp] theorem relabel_perm (e : X ≃ Y) (u : SPerm X) (x : X) : (relabel e u).perm (e x) = e (u.perm x) := by
  show e (u.perm (e.symm (e x))) = _
  rw [symm_apply_apply]
@[simp] theorem relabel_sgn (e : X ≃ Y) (u : SPerm X) (x : X) : (relabel e u).sgn (e x) = u.sgn x := by
  show u.sgn (e.symm (e x)) = _
  rw [symm_apply_apply]

/-- Run `f i` on the copy `{i} × T`, for all `i` at once. -/
def fibre : (I → SPerm T) →* SPerm (I × T) where
  toFun f := ⟨⟨fun q => (q.1, (f q.1).perm q.2), fun q => (q.1, (f q.1).perm.symm q.2),
    fun q => Prod.ext rfl ((f q.1).perm.symm_apply_apply q.2),
    fun q => Prod.ext rfl ((f q.1).perm.apply_symm_apply q.2)⟩, fun q => (f q.1).sgn q.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem fibre_perm (f : I → SPerm T) (i : I) (t : T) : (fibre f).perm (i, t) = (i, (f i).perm t) := rfl
@[simp] theorem fibre_sgn (f : I → SPerm T) (i : I) (t : T) : (fibre f).sgn (i, t) = (f i).sgn t := rfl

/-- Run a program on the half `b`. -/
def side (b : Bool) : SPerm T →* SPerm (Bool × T) := fibre.comp (MonoidHom.mulSingle (fun _ : Bool => SPerm T) b)

theorem side_apply (b : Bool) (u : SPerm T) : side b u = fibre (Pi.mulSingle b u) := rfl

@[simp] theorem side_perm_self (b : Bool) (u : SPerm T) (t : T) : (side b u).perm (b, t) = (b, u.perm t) := by
  rw [side_apply, fibre_perm, Pi.mulSingle_eq_same]
@[simp] theorem side_sgn_self (b : Bool) (u : SPerm T) (t : T) : (side b u).sgn (b, t) = u.sgn t := by
  rw [side_apply, fibre_sgn, Pi.mulSingle_eq_same]
theorem side_perm_ne {b b' : Bool} (h : b' ≠ b) (u : SPerm T) (t : T) : (side b u).perm (b', t) = (b', t) := by
  rw [side_apply, fibre_perm, Pi.mulSingle_eq_of_ne h, one_perm, Perm.one_apply]
theorem side_sgn_ne {b b' : Bool} (h : b' ≠ b) (u : SPerm T) (t : T) : (side b u).sgn (b', t) = 1 := by
  rw [side_apply, fibre_sgn, Pi.mulSingle_eq_of_ne h, one_sgn]

end SPerm

/-! ## States -/

variable {X : Type*}

/-- A finite set of lit lamps and a sign. -/
abbrev State (X : Type*) := Finset X × ℤˣ

/-- The lamps are carried along, and every lit lamp contributes its sign. -/
def act (u : SPerm X) (F : State X) : State X :=
  (F.1.map u.perm.toEmbedding, F.2 * ∏ p ∈ F.1, u.sgn p)

theorem act_mul (u v : SPerm X) (F : State X) : act (u * v) F = act u (act v F) := by
  refine Prod.ext ?_ ?_
  · exact (Finset.map_map v.perm.toEmbedding u.perm.toEmbedding F.1).symm
  · have h : ∏ p ∈ F.1.map v.perm.toEmbedding, u.sgn p = ∏ p ∈ F.1, u.sgn (v.perm p) :=
      Finset.prod_map F.1 v.perm.toEmbedding u.sgn
    show F.2 * ∏ p ∈ F.1, (v.sgn p * u.sgn (v.perm p))
      = F.2 * (∏ p ∈ F.1, v.sgn p) * ∏ p ∈ F.1.map v.perm.toEmbedding, u.sgn p
    rw [h, Finset.prod_mul_distrib, mul_assoc]

theorem act_one (F : State X) : act (1 : SPerm X) F = F := by
  refine Prod.ext ?_ ?_
  · show F.1.map (Equiv.refl X).toEmbedding = F.1
    exact Finset.map_refl
  · show F.2 * ∏ _p ∈ F.1, (1 : ℤˣ) = F.2
    rw [Finset.prod_const_one, mul_one]

/-- The move of the states made by a signed permutation. -/
def move : SPerm X →* Perm (State X) where
  toFun u := ⟨act u, act u⁻¹, fun F => by rw [← act_mul, inv_mul_cancel, act_one],
    fun F => by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := Equiv.ext act_one
  map_mul' u v := Equiv.ext (act_mul u v)

theorem move_apply (u : SPerm X) (F : State X) :
    move u F = (F.1.map u.perm.toEmbedding, F.2 * ∏ p ∈ F.1, u.sgn p) := rfl

/-- Change the sign, whatever the lamps do. -/
def central (X : Type*) : Perm (State X) :=
  Function.Involutive.toPerm (fun F => (F.1, -F.2)) fun F => Prod.ext rfl (neg_neg F.2)

theorem central_apply (F : State X) : central X F = (F.1, -F.2) := rfl

theorem central_ne_one : central X ≠ 1 := fun h => by
  have h1 : (-1 : ℤˣ) = 1 := congrArg (fun f : Perm (State X) => (f (∅, 1)).2) h
  exact absurd h1 (by decide)

theorem central_mul_self : central X * central X = 1 :=
  Equiv.ext fun F => Prod.ext rfl (neg_neg F.2)

theorem central_comm_move (u : SPerm X) : Commute (central X) (move u) :=
  Equiv.ext fun F => Prod.ext rfl (by
    show -(F.2 * ∏ p ∈ F.1, u.sgn p) = -F.2 * ∏ p ∈ F.1, u.sgn p
    rw [_root_.neg_mul])

/-! ## Switches -/

variable [DecidableEq X]

/-- Switch the lamp at `p` on or off. -/
def switch (p : X) : Perm (State X) :=
  Function.Involutive.toPerm (fun F => (F.1 ∆ {p}, F.2)) fun _ =>
    Prod.ext (symmDiff_symmDiff_cancel_right _ _) rfl

theorem switch_apply (p : X) (F : State X) : switch p F = (F.1 ∆ {p}, F.2) := rfl

theorem switch_mul_self (p : X) : switch p * switch p = 1 :=
  Equiv.ext fun _ => Prod.ext (symmDiff_symmDiff_cancel_right _ _) rfl

theorem central_comm_switch (p : X) : Commute (central X) (switch p) := Equiv.ext fun _ => rfl

theorem prod_symmDiff_singleton (g : X → ℤˣ) (F : Finset X) (p : X) :
    ∏ q ∈ F ∆ {p}, g q = (∏ q ∈ F, g q) * g p := by
  by_cases hp : p ∈ F
  · have h1 : F ∆ {p} = F.erase p := by
      ext q
      rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨h, h'⟩ | ⟨rfl, h⟩)
        · exact ⟨h', h⟩
        · exact absurd hp h
      · rintro ⟨h', h⟩
        exact Or.inl ⟨h, h'⟩
    rw [h1, ← Finset.prod_erase_mul F g hp, mul_assoc, Int.units_mul_self, mul_one]
  · have h1 : F ∆ {p} = insert p F := by
      ext q
      rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (rfl | h)
        · exact Or.inr ⟨rfl, hp⟩
        · exact Or.inl ⟨h, fun e => hp (e ▸ h)⟩
    rw [h1, Finset.prod_insert hp, mul_comm]

theorem map_symmDiff_singleton (e : Perm X) (F : Finset X) (p : X) :
    (F ∆ {p}).map e.toEmbedding = F.map e.toEmbedding ∆ {e p} := by
  simp only [Finset.map_eq_image, Equiv.coe_toEmbedding]
  rw [Finset.image_symmDiff _ _ e.injective, Finset.image_singleton]

/-- A signed permutation carries the switch at `p` to the switch at the image of `p`. -/
theorem move_switch_of_pos {u : SPerm X} {p : X} (h : u.sgn p = 1) :
    move u * switch p = switch (u.perm p) * move u :=
  Equiv.ext fun F => Prod.ext (map_symmDiff_singleton u.perm F.1 p) (by
    show F.2 * ∏ q ∈ F.1 ∆ {p}, u.sgn q = F.2 * ∏ q ∈ F.1, u.sgn q
    rw [prod_symmDiff_singleton, h, mul_one])

/-- If the sign at `p` is `-1`, the central element appears. -/
theorem move_switch_of_neg {u : SPerm X} {p : X} (h : u.sgn p = -1) :
    move u * switch p = central X * (switch (u.perm p) * move u) :=
  Equiv.ext fun F => Prod.ext (map_symmDiff_singleton u.perm F.1 p) (by
    show F.2 * ∏ q ∈ F.1 ∆ {p}, u.sgn q = -(F.2 * ∏ q ∈ F.1, u.sgn q)
    rw [prod_symmDiff_singleton, h, mul_neg, mul_one, mul_neg])

/-- What leaves a lamp in place, with sign `1`, commutes with its switch. -/
theorem move_comm_switch {u : SPerm X} {p : X} (h : u.sgn p = 1) (h' : u.perm p = p) :
    Commute (move u) (switch p) := by
  have h1 := move_switch_of_pos h
  rw [h'] at h1
  exact h1

end GroupApproximation.TwoTapes.Lamps
