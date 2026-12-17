/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The hotel and its moves

Let `T` be a set of words with a first letter.  There is a lamp `(false, t)` for each `t` in `T`, and a lamp `(true, t)`, which is
written `* t`.  Room `*` consists of the lamps `* t`, and the room with the number `k` of the lamps `k t`.  In a state finitely many
lamps are lit, and there is a sign, the coin.  The moves permute the states.

The rooms are the integers.  Room `k ≥ 0` has the number `2 k + 1`, and room `-1 - k < 0` has the number `2 k`.  So `evens` is the
set of the numbers of the rooms `k ≥ 0`, `odds` is the set of the numbers of the rooms `k < 0`, and room `0` has the number `1`.

* `Lamps.SPerm`: a *program* rearranges the lamps, and some lamps turn the coin if they are lit.  `Lamps.move` is the move of the
  states that a program makes, `Lamps.switch` switches one lamp, and `Lamps.central` turns the coin;
* `Lamps.Letters.part Q a`: the program `a` in all rooms with a number in `Q`;
* `Thirteen.swp`: the swap of room `*` with another room, and `Lamps.swapHalves` the swap of room `*` with all others together;
* `Thirteen.iota`: the program `ι`, which makes the small rooms `l ≥ 0` in the rooms `k ≥ 0` into the rooms below `0`;
* `Unseen.seven`: the seven programs `f`, `f'`, `ι`, `f_+`, `f'_+`, `ι_+`, `z_+`, where `b_+` is `b` in all rooms `k ≥ 0` at once;
* `Unseen.plusWord_prod`: for each of these programs `s`, also `s_+` is a product of them, because `(b_+)_+ = ι f b_+ f ι`;
* `Eleven.words`: the words are the infinite sequences of integers.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Programs and moves -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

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

/-- Change the sign, whatever the lamps do. -/
def central (X : Type*) : Perm (State X) :=
  Function.Involutive.toPerm (fun F => (F.1, -F.2)) fun F => Prod.ext rfl (neg_neg F.2)

theorem central_ne_one : central X ≠ 1 := fun h => by
  have h1 : (-1 : ℤˣ) = 1 := congrArg (fun f : Perm (State X) => (f (∅, 1)).2) h
  exact absurd h1 (by decide)

theorem central_comm_move (u : SPerm X) : Commute (central X) (move u) :=
  Equiv.ext fun F => Prod.ext rfl (by
    show -(F.2 * ∏ p ∈ F.1, u.sgn p) = -F.2 * ∏ p ∈ F.1, u.sgn p
    rw [_root_.neg_mul])

variable [DecidableEq X]

/-- Switch the lamp at `p` on or off. -/
def switch (p : X) : Perm (State X) :=
  Function.Involutive.toPerm (fun F => (F.1 ∆ {p}, F.2)) fun _ =>
    Prod.ext (symmDiff_symmDiff_cancel_right _ _) rfl

theorem switch_mul_self (p : X) : switch p * switch p = 1 :=
  Equiv.ext fun _ => Prod.ext (symmDiff_symmDiff_cancel_right _ _) rfl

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

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## Programs in rooms -/

section

set_option linter.unusedSectionVars false

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Equiv SPerm

/-- Words with a first letter, and one word. -/
structure Letters (T : Type*) where
  /-- write a letter in front of a word -/
  cons : ℕ × T ≃ T
  /-- a word -/
  o : T

namespace Letters

variable {T : Type*} (L : Letters T)

/-- Run `f i` on the copy number `i`, for all `i`. -/
def fan : (ℕ → SPerm T) →* SPerm T := (relabel L.cons).comp fibre

@[simp] theorem fan_perm (f : ℕ → SPerm T) (i : ℕ) (t : T) :
    (L.fan f).perm (L.cons (i, t)) = L.cons (i, (f i).perm t) := by
  show (relabel L.cons (fibre f)).perm (L.cons (i, t)) = _
  rw [relabel_perm, fibre_perm]

@[simp] theorem fan_sgn (f : ℕ → SPerm T) (i : ℕ) (t : T) :
    (L.fan f).sgn (L.cons (i, t)) = (f i).sgn t := by
  show (relabel L.cons (fibre f)).sgn (L.cons (i, t)) = _
  rw [relabel_sgn, fibre_sgn]

open Classical in
/-- The family that is `a` on `Q` and trivial elsewhere. -/
noncomputable def only (Q : Set ℕ) : SPerm T →* (ℕ → SPerm T) where
  toFun a i := if i ∈ Q then a else 1
  map_one' := funext fun i => by
    show (if i ∈ Q then (1 : SPerm T) else 1) = 1
    split_ifs <;> rfl
  map_mul' a b := funext fun i => by
    show (if i ∈ Q then a * b else 1) = (if i ∈ Q then a else 1) * (if i ∈ Q then b else 1)
    split_ifs
    · rfl
    · exact (mul_one 1).symm

theorem only_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) : only Q a i = a := if_pos h

theorem only_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) : only Q a i = 1 := if_neg h

/-- Run `a` on the copies in `Q`. -/
noncomputable def part (Q : Set ℕ) : SPerm T →* SPerm T := L.fan.comp (only Q)

theorem part_apply (Q : Set ℕ) (a : SPerm T) : L.part Q a = L.fan (only Q a) := rfl

theorem part_perm_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) (t : T) :
    (L.part Q a).perm (L.cons (i, t)) = L.cons (i, a.perm t) := by
  rw [part_apply, fan_perm, only_of_mem h]

theorem part_sgn_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) (t : T) :
    (L.part Q a).sgn (L.cons (i, t)) = a.sgn t := by
  rw [part_apply, fan_sgn, only_of_mem h]

theorem part_perm_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) (t : T) :
    (L.part Q a).perm (L.cons (i, t)) = L.cons (i, t) := by
  rw [part_apply, fan_perm, only_of_notMem h, one_perm, Perm.one_apply]

theorem part_sgn_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) (t : T) :
    (L.part Q a).sgn (L.cons (i, t)) = 1 := by
  rw [part_apply, fan_sgn, only_of_notMem h, one_sgn]

/-- Permute the first letters. -/
def letter (π : Perm ℕ) : Perm T := L.cons.permCongr (Equiv.prodCongr π (Equiv.refl T))

@[simp] theorem letter_cons (π : Perm ℕ) (i : ℕ) (t : T) :
    L.letter π (L.cons (i, t)) = L.cons (π i, t) := by
  show L.cons (Equiv.prodCongr π (Equiv.refl T) (L.cons.symm (L.cons (i, t)))) = _
  rw [symm_apply_apply]; rfl

theorem letter_fan (π : Perm ℕ) (f : ℕ → SPerm T) :
    ofPerm (L.letter π) * L.fan (fun i => f (π i)) = L.fan f * ofPerm (L.letter π) := by
  refine ext_of_equiv L.cons ?_ ?_
  · rintro ⟨i, t⟩
    simp only [mul_perm, Perm.mul_apply, ofPerm_perm, fan_perm, letter_cons]
  · rintro ⟨i, t⟩
    simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, fan_sgn, letter_cons, mul_one, one_mul]

/-- A permutation of the first letters moves the copies. -/
theorem letter_part (π : Perm ℕ) (P : Set ℕ) (a : SPerm T) :
    ofPerm (L.letter π) * L.part P a = L.part (π '' P) a * ofPerm (L.letter π) := by
  have h : (fun i => only (π '' P) a (π i)) = only P a := by
    funext i
    by_cases hi : i ∈ P
    · rw [only_of_mem hi, only_of_mem (Set.mem_image_of_mem π hi)]
    · have hi' : π i ∉ π '' P := fun h => hi (π.injective.mem_set_image.1 h)
      rw [only_of_notMem hi, only_of_notMem hi']
  have h1 := L.letter_fan π (only (π '' P) a)
  rw [h] at h1
  exact h1

end Letters

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## Exchanges -/

section

set_option linter.unusedSectionVars false

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Equiv SPerm

section Exchange

variable {T X : Type*}

open Classical in
/-- Exchange `f t` and `g t`, for all `t`. -/
noncomputable def exchFun (f g : T → X) (x : X) : X :=
  if h : ∃ t, f t = x then g h.choose else if h : ∃ t, g t = x then f h.choose else x

variable {f g : T → X}

theorem exchFun_left (hf : Function.Injective f) (t : T) : exchFun f g (f t) = g t := by
  have h : ∃ t', f t' = f t := ⟨t, rfl⟩
  rw [exchFun, dif_pos h, hf h.choose_spec]

theorem exchFun_right (hg : Function.Injective g) (h : ∀ s t, f s ≠ g t) (t : T) :
    exchFun f g (g t) = f t := by
  have h1 : ¬ ∃ t', f t' = g t := fun ⟨t', h'⟩ => h t' t h'
  have h2 : ∃ t', g t' = g t := ⟨t, rfl⟩
  rw [exchFun, dif_neg h1, dif_pos h2, hg h2.choose_spec]

theorem exchFun_other {x : X} (hf : ∀ t, f t ≠ x) (hg : ∀ t, g t ≠ x) : exchFun f g x = x := by
  have h1 : ¬ ∃ t, f t = x := fun ⟨t, h⟩ => hf t h
  have h2 : ¬ ∃ t, g t = x := fun ⟨t, h⟩ => hg t h
  rw [exchFun, dif_neg h1, dif_neg h2]

theorem exchFun_involutive (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s ≠ g t) : Function.Involutive (exchFun f g) := fun x => by
  by_cases h1 : ∃ t, f t = x
  · obtain ⟨t, rfl⟩ := h1
    rw [exchFun_left hf, exchFun_right hg h]
  · by_cases h2 : ∃ t, g t = x
    · obtain ⟨t, rfl⟩ := h2
      rw [exchFun_right hg h, exchFun_left hf]
    · have h3 : exchFun f g x = x := exchFun_other (fun t e => h1 ⟨t, e⟩) fun t e => h2 ⟨t, e⟩
      rw [h3, h3]

/-- The exchange as a permutation. -/
noncomputable def exch (f g : T → X) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s ≠ g t) : Perm X := (exchFun_involutive hf hg h).toPerm (exchFun f g)

end Exchange

variable {T : Type*} (L : Letters T)

theorem word_injective (b : Bool) (k : ℕ) : Function.Injective fun t : T => (b, L.cons (k, t)) :=
  fun _ _ e => (Prod.mk.inj (L.cons.injective (Prod.mk.inj e).2)).2

variable {L}

theorem ne_word {k l : ℕ} (h : k ≠ l) (b : Bool) (s t : T) : (b, L.cons (k, s)) ≠ (b, L.cons (l, t)) :=
  fun e => h (Prod.mk.inj (L.cons.injective (Prod.mk.inj e).2)).1

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## A mirror -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Equiv SPerm Letters

variable {T : Type*} {L : Letters T}

/-- Exchange `0 1`, `2 3`, `4 5`, ... -/
def stepEven : Perm ℕ := Function.Involutive.toPerm (fun k => if k % 2 = 0 then k + 1 else k - 1)
  fun k => by
    dsimp only
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (by omega : ¬ (k + 1) % 2 = 0), Nat.add_sub_cancel]
    · rw [if_neg h, if_pos (by omega : (k - 1) % 2 = 0), Nat.sub_add_cancel (by omega)]

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## The swap `σ` -/

section

set_option linter.unusedSectionVars false

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Equiv SPerm

variable {T : Type*} [DecidableEq T] (L : Letters T) (A : Subgroup (SPerm T))

/-- Exchange the two halves. -/
def swapHalves (T : Type*) : Perm (Bool × T) :=
  Function.Involutive.toPerm (fun p => (!p.1, p.2)) fun p => Prod.ext (Bool.not_not p.1) rfl

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## The swaps `σ` and `p_k` -/

section

namespace HotelGroupNotHyperlinear.Proof.Thirteen

open Equiv Lamps Lamps.SPerm Lamps.Letters

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### The swaps `σ` and `p_k` -/

theorem ne_ft : (false : Bool) ≠ true := by decide

theorem ne_tf : (true : Bool) ≠ false := by decide

theorem swapHalves_false (t : T) : swapHalves T (false, t) = (true, t) := rfl

theorem swapHalves_true (t : T) : swapHalves T (true, t) = (false, t) := rfl

theorem swapHalves_sq : swapHalves T * swapHalves T = 1 :=
  Equiv.ext fun x => (swapHalves T).symm_apply_apply x

/-- Exchange room `*` with the room that has the number `k`. -/
noncomputable def swp (k : ℕ) : Perm (Bool × T) :=
  exch (fun t => (true, t)) (fun t => (false, L.cons (k, t))) (fun _ _ h => (Prod.mk.inj h).2)
    (word_injective L false k) fun _ _ h => ne_tf (Prod.mk.inj h).1

theorem swp_sq (k : ℕ) : swp L k * swp L k = 1 := Equiv.ext fun x => (swp L k).symm_apply_apply x

theorem swp_zero (k : ℕ) (t : T) : swp L k (true, t) = (false, L.cons (k, t)) :=
  exchFun_left (f := fun t => (true, t)) (g := fun t => (false, L.cons (k, t)))
    (fun _ _ h => (Prod.mk.inj h).2) t

theorem swp_same (k : ℕ) (t : T) : swp L k (false, L.cons (k, t)) = (true, t) :=
  exchFun_right (f := fun t => (true, t)) (g := fun t => (false, L.cons (k, t)))
    (word_injective L false k) (fun _ _ h => ne_tf (Prod.mk.inj h).1) t

theorem swp_other {k i : ℕ} (h : i ≠ k) (t : T) :
    swp L k (false, L.cons (i, t)) = (false, L.cons (i, t)) :=
  exchFun_other (f := fun t => (true, t)) (g := fun t => (false, L.cons (k, t)))
    (fun _ h' => ne_tf (Prod.mk.inj h').1) fun s => ne_word h.symm false s t

/-- To compare two moves of the lamps, look at every room. -/
theorem ext_rooms {u v : SPerm (Bool × T)}
    (h0 : ∀ t, u.perm (true, t) = v.perm (true, t) ∧ u.sgn (true, t) = v.sgn (true, t))
    (h1 : ∀ i t, u.perm (false, L.cons (i, t)) = v.perm (false, L.cons (i, t)) ∧
      u.sgn (false, L.cons (i, t)) = v.sgn (false, L.cons (i, t))) : u = v := by
  have key : ∀ x, u.perm x = v.perm x ∧ u.sgn x = v.sgn x := by
    rintro ⟨b, s⟩
    cases b
    · obtain ⟨⟨i, t⟩, rfl⟩ := L.cons.surjective s
      exact h1 i t
    · exact h0 s
  exact SPerm.ext (Equiv.ext fun x => (key x).1) (funext fun x => (key x).2)

/-! ### Programs work outside room `*` -/

/-- What works outside room `*` and what works in room `*` commute. -/
theorem side_comm (a b : SPerm T) : Commute (side false a) (side true b) := by
  have h : Commute (Pi.mulSingle false a : Bool → SPerm T) (Pi.mulSingle true b) :=
    Pi.mulSingle_commute (f := fun _ : Bool => SPerm T) ne_ft a b
  exact h.map fibre

/-- `σ` brings a program into room `*`. -/
theorem mirror (a : SPerm T) :
    ofPerm (swapHalves T) * side false a * ofPerm (swapHalves T) = side true a := by
  have key : ∀ x, (ofPerm (swapHalves T) * side false a * ofPerm (swapHalves T)).perm x = (side true a).perm x ∧
      (ofPerm (swapHalves T) * side false a * ofPerm (swapHalves T)).sgn x = (side true a).sgn x := by
    rintro ⟨b, t⟩
    cases b
    · constructor
      · show swapHalves T ((side false a).perm (swapHalves T (false, t))) = (side true a).perm (false, t)
        rw [swapHalves_false, side_perm_ne ne_tf, swapHalves_true, side_perm_ne ne_ft]
      · show (1 : ℤˣ) * ((side false a).sgn (swapHalves T (false, t)) * 1) = (side true a).sgn (false, t)
        rw [swapHalves_false, side_sgn_ne ne_tf, side_sgn_ne ne_ft, one_mul, mul_one]
    · constructor
      · show swapHalves T ((side false a).perm (swapHalves T (true, t))) = (side true a).perm (true, t)
        rw [swapHalves_true, side_perm_self, swapHalves_false, side_perm_self]
      · show (1 : ℤˣ) * ((side false a).sgn (swapHalves T (true, t)) * 1) = (side true a).sgn (true, t)
        rw [swapHalves_true, side_sgn_self, side_sgn_self, one_mul, mul_one]
  exact SPerm.ext (Equiv.ext fun x => (key x).1) (funext fun x => (key x).2)

/-- From room `*` the swap `p_k` brings the program into the room with the number `k`. -/
theorem swp_side (k : ℕ) (a : SPerm T) :
    ofPerm (swp L k) * side true a * ofPerm (swp L k) = side false (L.part {k} a) := by
  refine ext_rooms L (fun t => ⟨?_, ?_⟩) fun i t => ?_
  · show swp L k ((side true a).perm (swp L k (true, t))) = (side false (L.part {k} a)).perm (true, t)
    rw [swp_zero, side_perm_ne ne_ft, swp_same, side_perm_ne ne_tf]
  · show (1 : ℤˣ) * ((side true a).sgn (swp L k (true, t)) * 1) = (side false (L.part {k} a)).sgn (true, t)
    rw [swp_zero, side_sgn_ne ne_ft, side_sgn_ne ne_tf, one_mul, mul_one]
  · by_cases h : i = k
    · subst h
      have hi : i ∈ ({i} : Set ℕ) := Set.mem_singleton i
      constructor
      · show swp L i ((side true a).perm (swp L i (false, L.cons (i, t))))
          = (side false (L.part {i} a)).perm (false, L.cons (i, t))
        rw [swp_same, side_perm_self, side_perm_self, swp_zero, L.part_perm_of_mem hi]
      · show (1 : ℤˣ) * ((side true a).sgn (swp L i (false, L.cons (i, t))) * 1)
          = (side false (L.part {i} a)).sgn (false, L.cons (i, t))
        rw [swp_same, side_sgn_self, side_sgn_self, L.part_sgn_of_mem hi, one_mul, mul_one]
    · have hi : i ∉ ({k} : Set ℕ) := fun h' => h (Set.mem_singleton_iff.1 h')
      constructor
      · show swp L k ((side true a).perm (swp L k (false, L.cons (i, t))))
          = (side false (L.part {k} a)).perm (false, L.cons (i, t))
        rw [swp_other L h, side_perm_ne ne_ft, swp_other L h, side_perm_self, L.part_perm_of_notMem hi]
      · show (1 : ℤˣ) * ((side true a).sgn (swp L k (false, L.cons (i, t))) * 1)
          = (side false (L.part {k} a)).sgn (false, L.cons (i, t))
        rw [swp_other L h, side_sgn_ne ne_ft, side_sgn_self, L.part_sgn_of_notMem hi, one_mul, mul_one]

/-! ### The moves of the states -/

/-- Names for the three moves that are not programs. -/
inductive Extra
  | σ | p | x
  deriving Fintype, DecidableEq

/-- The move of the states made by a program. -/
def run : SPerm T →* Perm (State (Bool × T)) := move.comp (side false)

theorem run_apply (a : SPerm T) : run a = move (side false a) := rfl

theorem run_mirror (a : SPerm T) :
    move (ofPerm (swapHalves T)) * run a * move (ofPerm (swapHalves T)) = move (side true a) := by
  rw [run_apply, ← map_mul, ← map_mul, mirror]

/-- The copy in the room `k`, for the moves of the states. -/
theorem run_copy (k : ℕ) (a : SPerm T) :
    move (ofPerm (swp L k)) * (move (ofPerm (swapHalves T)) * run a * move (ofPerm (swapHalves T)))
      * move (ofPerm (swp L k)) = run (L.part {k} a) := by
  rw [run_mirror, ← map_mul, ← map_mul, swp_side, run_apply]

theorem move_sq {u : SPerm (Bool × T)} (h : u * u = 1) : move u * move u = 1 := by
  rw [← map_mul, h, map_one]

end HotelGroupNotHyperlinear.Proof.Thirteen

end

/-! ## The program `ι` -/

section

namespace HotelGroupNotHyperlinear.Proof.Thirteen

open Equiv Lamps Lamps.SPerm Lamps.Letters

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### The rooms from `0` on, and the rooms below `0` -/

/-- The numbers of the rooms `0, 1, 2, …`. -/
def evens : Set ℕ := {k | k % 2 = 1}

/-- The numbers of the rooms `-1, -2, -3, …`. -/
def odds : Set ℕ := {k | k % 2 = 0}

theorem odd_mem_evens (i : ℕ) : 2 * i + 1 ∈ evens := by show (2 * i + 1) % 2 = 1; omega

theorem even_notMem_evens (i : ℕ) : 2 * i ∉ evens := by show ¬ (2 * i) % 2 = 1; omega

theorem even_mem_odds (i : ℕ) : 2 * i ∈ odds := by show (2 * i) % 2 = 0; omega

theorem odd_notMem_odds (i : ℕ) : 2 * i + 1 ∉ odds := by show ¬ (2 * i + 1) % 2 = 0; omega

/-- The mirror `f` exchanges the rooms from `0` on and the rooms below `0`. -/
theorem image_stepEven : stepEven '' odds = evens := Set.ext fun k => by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m % 2 = 0 := hm
    show (if m % 2 = 0 then m + 1 else m - 1) % 2 = 1
    rw [if_pos hm']
    omega
  · intro hk
    have hk' : k % 2 = 1 := hk
    have h1 : (k - 1) % 2 = 0 := by omega
    refine ⟨k - 1, h1, ?_⟩
    show (if (k - 1) % 2 = 0 then k - 1 + 1 else k - 1 - 1) = k
    rw [if_pos h1]
    omega

/-! ### Involutions -/

theorem stepEven_sq : stepEven * stepEven = 1 := Equiv.ext fun k => stepEven.symm_apply_apply k

theorem ofPerm_sq {X : Type*} {g : Perm X} (h : g * g = 1) : ofPerm g * ofPerm g = 1 := by
  rw [← map_mul, h, map_one]

theorem letter_one : L.letter 1 = 1 := Equiv.ext fun x => by
  obtain ⟨⟨k, t⟩, rfl⟩ := L.cons.surjective x
  simp only [letter_cons, Perm.one_apply]

theorem letter_mul (π ρ : Perm ℕ) : L.letter (π * ρ) = L.letter π * L.letter ρ := Equiv.ext fun x => by
  obtain ⟨⟨k, t⟩, rfl⟩ := L.cons.surjective x
  simp only [letter_cons, Perm.mul_apply]

theorem letter_sq {π : Perm ℕ} (h : π * π = 1) : L.letter π * L.letter π = 1 := by
  rw [← letter_mul, h, letter_one]

/-! ### The program `ι` -/

/-- The lamps in the small room `l ≥ 0` of the room `k ≥ 0`. -/
def deep (q : (ℕ × ℕ) × T) : T := L.cons (2 * q.1.1 + 1, L.cons (2 * q.1.2 + 1, q.2))

/-- The lamps in a room below `0`. -/
def flat (q : (ℕ × ℕ) × T) : T := L.cons (2 * e q.1, q.2)

theorem deep_injective : Function.Injective (deep L) := by
  rintro ⟨⟨i, j⟩, t⟩ ⟨⟨i', j'⟩, t'⟩ h
  have h1 : (2 * i + 1, L.cons (2 * j + 1, t)) = (2 * i' + 1, L.cons (2 * j' + 1, t')) := L.cons.injective h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 : (2 * j + 1, t) = (2 * j' + 1, t') := L.cons.injective h3
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have e1 : i = i' := by omega
  have e2 : j = j' := by omega
  subst e1; subst e2; subst h6; rfl

theorem flat_injective : Function.Injective (flat L e) := by
  rintro ⟨q, t⟩ ⟨q', t'⟩ h
  have h1 : (2 * e q, t) = (2 * e q', t') := L.cons.injective h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have e1 : q = q' := e.injective (by omega)
  subst e1; subst h3; rfl

theorem deep_ne_flat (q q' : (ℕ × ℕ) × T) : deep L q ≠ flat L e q' := fun h => by
  have h1 : (2 * q.1.1 + 1, L.cons (2 * q.1.2 + 1, q.2)) = (2 * e q'.1, q'.2) := L.cons.injective h
  have h2 := (Prod.mk.inj h1).1
  omega

/-- The program `ι`: it exchanges the small room `l ≥ 0` of the room `k ≥ 0` with a room below `0`. -/
noncomputable def iota : Perm T :=
  exch (deep L) (flat L e) (deep_injective L) (flat_injective L e) (deep_ne_flat L e)

theorem iota_sq : iota L e * iota L e = 1 := Equiv.ext fun x => (iota L e).symm_apply_apply x

theorem iota_deep (i j : ℕ) (t : T) :
    iota L e (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) = L.cons (2 * e (i, j), t) :=
  exchFun_left (f := deep L) (g := flat L e) (deep_injective L) ((i, j), t)

theorem iota_flat (m : ℕ) (t : T) :
    iota L e (L.cons (2 * m, t)) = L.cons (2 * (e.symm m).1 + 1, L.cons (2 * (e.symm m).2 + 1, t)) := by
  have h1 : flat L e (e.symm m, t) = L.cons (2 * m, t) := by
    show L.cons (2 * e (e.symm m), t) = _
    rw [apply_symm_apply]
  have h2 := exchFun_right (f := deep L) (g := flat L e) (flat_injective L e) (deep_ne_flat L e) (e.symm m, t)
  rw [h1] at h2
  exact h2

theorem iota_other (i j : ℕ) (t : T) :
    iota L e (L.cons (2 * i + 1, L.cons (2 * j, t))) = L.cons (2 * i + 1, L.cons (2 * j, t)) := by
  refine exchFun_other (f := deep L) (g := flat L e) (fun q h => ?_) fun q h => ?_
  · have h1 : (2 * q.1.1 + 1, L.cons (2 * q.1.2 + 1, q.2)) = (2 * i + 1, L.cons (2 * j, t)) :=
      L.cons.injective h
    have h2 : (2 * q.1.2 + 1, q.2) = (2 * j, t) := L.cons.injective (Prod.mk.inj h1).2
    have h3 := (Prod.mk.inj h2).1
    omega
  · have h1 : (2 * e q.1, q.2) = (2 * i + 1, L.cons (2 * j, t)) := L.cons.injective h
    have h2 := (Prod.mk.inj h1).1
    omega

/-- To compare two programs, look at the lamps in the rooms below `0`, and at the two sorts of small rooms, from `0` on and
below `0`, in the rooms from `0` on. -/
theorem ext_two {u v : SPerm T}
    (h1 : ∀ i j t, u.perm (L.cons (2 * i + 1, L.cons (2 * j + 1, t)))
        = v.perm (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) ∧
      u.sgn (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) = v.sgn (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
    (h2 : ∀ i j t, u.perm (L.cons (2 * i + 1, L.cons (2 * j, t)))
        = v.perm (L.cons (2 * i + 1, L.cons (2 * j, t))) ∧
      u.sgn (L.cons (2 * i + 1, L.cons (2 * j, t))) = v.sgn (L.cons (2 * i + 1, L.cons (2 * j, t))))
    (h3 : ∀ m t, u.perm (L.cons (2 * m, t)) = v.perm (L.cons (2 * m, t)) ∧
      u.sgn (L.cons (2 * m, t)) = v.sgn (L.cons (2 * m, t))) : u = v := by
  have key : ∀ x, u.perm x = v.perm x ∧ u.sgn x = v.sgn x := by
    intro x
    obtain ⟨⟨k, s⟩, rfl⟩ := L.cons.surjective x
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact h3 m s
    · obtain ⟨⟨l, t⟩, rfl⟩ := L.cons.surjective s
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' l
      · exact h2 m j t
      · exact h1 m j t
  exact SPerm.ext (Equiv.ext fun x => (key x).1) (funext fun x => (key x).2)

/-- `ι` carries what runs in all small rooms from `0` on, in all rooms from `0` on, to what runs in all rooms below `0`. -/
theorem iota_part (a : SPerm T) :
    ofPerm (iota L e) * L.part evens (L.part evens a) = L.part odds a * ofPerm (iota L e) := by
  refine ext_two L (fun i j t => ⟨?_, ?_⟩) (fun i j t => ⟨?_, ?_⟩) fun m t => ⟨?_, ?_⟩
  · show iota L e ((L.part evens (L.part evens a)).perm (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
      = (L.part odds a).perm (iota L e (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
    rw [L.part_perm_of_mem (odd_mem_evens i), L.part_perm_of_mem (odd_mem_evens j), iota_deep, iota_deep,
      L.part_perm_of_mem (even_mem_odds _)]
  · show (L.part evens (L.part evens a)).sgn (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) * 1
      = 1 * (L.part odds a).sgn (iota L e (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
    rw [L.part_sgn_of_mem (odd_mem_evens i), L.part_sgn_of_mem (odd_mem_evens j), iota_deep,
      L.part_sgn_of_mem (even_mem_odds _), one_mul, mul_one]
  · show iota L e ((L.part evens (L.part evens a)).perm (L.cons (2 * i + 1, L.cons (2 * j, t))))
      = (L.part odds a).perm (iota L e (L.cons (2 * i + 1, L.cons (2 * j, t))))
    rw [L.part_perm_of_mem (odd_mem_evens i), L.part_perm_of_notMem (even_notMem_evens j), iota_other,
      L.part_perm_of_notMem (odd_notMem_odds i)]
  · show (L.part evens (L.part evens a)).sgn (L.cons (2 * i + 1, L.cons (2 * j, t))) * 1
      = 1 * (L.part odds a).sgn (iota L e (L.cons (2 * i + 1, L.cons (2 * j, t))))
    rw [L.part_sgn_of_mem (odd_mem_evens i), L.part_sgn_of_notMem (even_notMem_evens j), iota_other,
      L.part_sgn_of_notMem (odd_notMem_odds i)]
  · show iota L e ((L.part evens (L.part evens a)).perm (L.cons (2 * m, t)))
      = (L.part odds a).perm (iota L e (L.cons (2 * m, t)))
    rw [L.part_perm_of_notMem (even_notMem_evens m), iota_flat, L.part_perm_of_notMem (odd_notMem_odds _)]
  · show (L.part evens (L.part evens a)).sgn (L.cons (2 * m, t)) * 1
      = 1 * (L.part odds a).sgn (iota L e (L.cons (2 * m, t)))
    rw [L.part_sgn_of_notMem (even_notMem_evens m), iota_flat, L.part_sgn_of_notMem (odd_notMem_odds _)]

/-! ### Swaps of rooms -/

section Mem

variable {L} {A : Subgroup (SPerm T)}

/-- Programs in two disjoint sets of rooms. -/
theorem part_mul_part {P Q : Set ℕ} (h : ∀ k, k ∈ P → k ∉ Q) (a : SPerm T) :
    L.part P a * L.part Q a = L.part (P ∪ Q) a := by
  have h1 : only P a * only Q a = only (P ∪ Q) a := by
    funext k
    show only P a k * only Q a k = only (P ∪ Q) a k
    by_cases hP : k ∈ P
    · have hU : k ∈ P ∪ Q := Or.inl hP
      rw [only_of_mem hP, only_of_notMem (h k hP), only_of_mem hU, mul_one]
    · by_cases hQ : k ∈ Q
      · have hU : k ∈ P ∪ Q := Or.inr hQ
        rw [only_of_notMem hP, only_of_mem hQ, only_of_mem hU, one_mul]
      · have hU : k ∉ P ∪ Q := fun h' => h'.elim hP hQ
        rw [only_of_notMem hP, only_of_notMem hQ, only_of_notMem hU, mul_one]
  rw [part_apply, part_apply, part_apply, ← map_mul, h1]

end Mem

end HotelGroupNotHyperlinear.Proof.Thirteen

end

/-! ## The mirrors and the check -/

section

namespace HotelGroupNotHyperlinear.Proof.Eleven

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### Two mirrors -/

/-- The reflection `k ↦ -k` of the integers, for the numbers of the rooms.  The reflection `k ↦ -1 - k` is
`stepEven`. -/
def turn : Perm ℕ where
  toFun m := if m = 1 then 1 else if m % 2 = 0 then m + 3 else m - 3
  invFun m := if m = 1 then 1 else if m % 2 = 0 then m + 3 else m - 3
  left_inv m := by dsimp only; split_ifs <;> omega
  right_inv m := by dsimp only; split_ifs <;> omega

theorem turn_sq : turn * turn = 1 := Equiv.ext fun k => turn.symm_apply_apply k

theorem stepEven_odd (i : ℕ) : stepEven (2 * i + 1) = 2 * i := by
  show (if (2 * i + 1) % 2 = 0 then 2 * i + 1 + 1 else 2 * i + 1 - 1) = 2 * i
  split_ifs <;> omega

theorem turn_even (i : ℕ) : turn (2 * i) = 2 * i + 3 := by
  show (if 2 * i = 1 then 1 else if (2 * i) % 2 = 0 then 2 * i + 3 else 2 * i - 3) = 2 * i + 3
  split_ifs <;> omega

/-- First `k ↦ -1 - k`, then `k ↦ -k`: every room `k ≥ 0` goes to the room `k + 1`. -/
theorem shift_odd (i : ℕ) : (turn * stepEven) (2 * i + 1) = 2 * i + 3 := by
  rw [Perm.mul_apply, stepEven_odd, turn_even]

/-! ### The eight programs -/

/-- Names for the first four programs. -/
inductive Four
  | z | f | f' | ι
  deriving Fintype, DecidableEq

/-- The check `z`, the reflections `f` and `f'` of the rooms, and `ι`. -/
noncomputable def four : Four → SPerm T
  | .z => neg T
  | .f => ofPerm (L.letter stepEven)
  | .f' => ofPerm (L.letter turn)
  | .ι => ofPerm (iota L e)

/-- The four programs, and the programs that run them in all rooms `k ≥ 0` at once. -/
noncomputable def eight : Bool × Four → SPerm T
  | (false, i) => four L e i
  | (true, i) => L.part evens (four L e i)

theorem four_sq : ∀ i, four L e i * four L e i = 1
  | .z => neg_mul_self
  | .f => ofPerm_sq (letter_sq L stepEven_sq)
  | .f' => ofPerm_sq (letter_sq L turn_sq)
  | .ι => ofPerm_sq (iota_sq L e)

theorem eight_sq : ∀ q, eight L e q * eight L e q = 1
  | (false, i) => four_sq L e i
  | (true, i) => by
    show L.part evens (four L e i) * L.part evens (four L e i) = 1
    rw [← map_mul, four_sq, map_one]

/-! ### Swaps and permutations of the rooms -/

/-- A permutation of the rooms carries the swap `p_k` to the swap for the image of `k`. -/
theorem swp_letter (π : Perm ℕ) (k : ℕ) : side false (ofPerm (L.letter π)) * ofPerm (swp L k)
    = ofPerm (swp L (π k)) * side false (ofPerm (L.letter π)) := by
  have hf : ∀ i t, (side false (ofPerm (L.letter π))).perm (false, L.cons (i, t)) = (false, L.cons (π i, t)) :=
    fun i t => by rw [side_perm_self, ofPerm_perm, letter_cons]
  have ht : ∀ t, (side false (ofPerm (L.letter π))).perm (true, t) = (true, t) := fun t => side_perm_ne ne_tf _ t
  have hs : ∀ x, (side false (ofPerm (L.letter π))).sgn x = 1 := by
    rintro ⟨b, t⟩
    cases b
    · rw [side_sgn_self, ofPerm_sgn]
    · exact side_sgn_ne ne_tf _ t
  have hsgn : ∀ x, (side false (ofPerm (L.letter π)) * ofPerm (swp L k)).sgn x
      = (ofPerm (swp L (π k)) * side false (ofPerm (L.letter π))).sgn x := fun x => by
    simp only [mul_sgn, hs, ofPerm_sgn]
  refine ext_rooms L (fun t => ⟨?_, hsgn _⟩) fun i t => ⟨?_, hsgn _⟩
  · show (side false (ofPerm (L.letter π))).perm (swp L k (true, t))
      = swp L (π k) ((side false (ofPerm (L.letter π))).perm (true, t))
    rw [swp_zero, hf, ht, swp_zero]
  · show (side false (ofPerm (L.letter π))).perm (swp L k (false, L.cons (i, t)))
      = swp L (π k) ((side false (ofPerm (L.letter π))).perm (false, L.cons (i, t)))
    by_cases h : i = k
    · subst h
      rw [swp_same, ht, hf, swp_same]
    · rw [swp_other L h, hf, swp_other L fun h' => h (π.injective h')]

end HotelGroupNotHyperlinear.Proof.Eleven

end

/-! ## Copies -/

section

namespace HotelGroupNotHyperlinear.Proof.Unseen

open Filter Topology

open scoped Matrix.Norms.L2Operator

/-- The copy `p σ b σ p` of `b`. -/
def copyBy {G : Type} [Group G] (σ p b : G) : G := p * (σ * b * σ) * p

end HotelGroupNotHyperlinear.Proof.Unseen

end

/-! ## The seven programs -/

section

namespace HotelGroupNotHyperlinear.Proof.Unseen

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen

open Eleven (Four four eight turn shift_odd stepEven_odd swp_letter)

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### The seven programs -/

/-- Names for the elements of `S`. -/
inductive Seven
  | f | f' | ι | fPlus | f'Plus | ιPlus | zPlus
  deriving Fintype, DecidableEq

/-- The eight programs `b` and `b_+` have names; `S` has all of them but `z`. -/
def Seven.name : Seven → Bool × Four
  | .f => (false, .f)
  | .f' => (false, .f')
  | .ι => (false, .ι)
  | .fPlus => (true, .f)
  | .f'Plus => (true, .f')
  | .ιPlus => (true, .ι)
  | .zPlus => (true, .z)

/-- **The set `S`:** the reflections `f` and `f'` of the rooms, `ι`, and the programs that run `f`, `f'`, `ι` and the check
`z` in all rooms `k ≥ 0` at once. -/
noncomputable def seven (i : Seven) : SPerm T := eight L e i.name

theorem seven_sq (i : Seven) : seven L e i * seven L e i = 1 := Eleven.eight_sq L e i.name

/-! ### `A` contains all copies -/

/-- `b_-`, which runs `b` in all rooms `k < 0`, is `f b_+ f`. -/
theorem part_minus (a : SPerm T) : L.part odds a = four L e .f * L.part evens a * four L e .f := by
  have h1 := L.letter_part stepEven odds a
  rw [image_stepEven] at h1
  have h2 := Eleven.four_sq L e .f
  change four L e .f * L.part odds a = L.part evens a * four L e .f at h1
  rw [mul_assoc, ← h1, ← mul_assoc, h2, one_mul]

/-- `(b_+)_+ = ι f b_+ f ι`. -/
theorem part_plus_plus (a : SPerm T) : L.part evens (L.part evens a)
    = four L e .ι * (four L e .f * L.part evens a * four L e .f) * four L e .ι := by
  have h1 := iota_part L e a
  have h2 := Eleven.four_sq L e .ι
  change four L e .ι * L.part evens (L.part evens a) = L.part odds a * four L e .ι at h1
  rw [← part_minus L e a, mul_assoc, ← h1, ← mul_assoc, h2, one_mul]

/-- The factors of `s_+`: one of them if `s` is `f`, `f'` or `ι`, and five if `s = b_+`. -/
def plusWord : Seven → List Seven
  | .f => [.fPlus]
  | .f' => [.f'Plus]
  | .ι => [.ιPlus]
  | .fPlus => [.ι, .f, .fPlus, .f, .ι]
  | .f'Plus => [.ι, .f, .f'Plus, .f, .ι]
  | .ιPlus => [.ι, .f, .ιPlus, .f, .ι]
  | .zPlus => [.ι, .f, .zPlus, .f, .ι]

/-- The product of these factors is `s_+`. -/
theorem plusWord_prod (i : Seven) : ((plusWord i).map (seven L e)).prod = L.part evens (seven L e i) := by
  have h : ∀ b : Four, four L e .ι * (four L e .f * (L.part evens (four L e b) * (four L e .f * four L e .ι)))
      = L.part evens (L.part evens (four L e b)) := fun b => by
    rw [part_plus_plus L e]
    simp only [mul_assoc]
  cases i <;> simp only [plusWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · rfl
  · rfl
  · rfl
  · exact h .f
  · exact h .f'
  · exact h .ι
  · exact h .z

/-! ### The ten moves -/

variable [DecidableEq T]

/-- **The ten moves:** the seven programs in `S`, and `σ`, `p₀` and `x`.  The switch `x` is for the lamp `0 o` in room `0`,
which is the lamp `000…` if `o = 000…`. -/
noncomputable def ten : Seven ⊕ Extra → Perm (State (Bool × T))
  | .inl i => run (seven L e i)
  | .inr .σ => move (ofPerm (swapHalves T))
  | .inr .p => move (ofPerm (swp L 1))
  | .inr .x => switch (false, L.cons (1, L.o))

/-- Each of the ten moves undoes itself. -/
theorem ten_sq : ∀ i, ten L e i * ten L e i = 1
  | .inl i => by
    show run (seven L e i) * run (seven L e i) = 1
    rw [← map_mul, seven_sq, map_one]
  | .inr .σ => move_sq (ofPerm_sq swapHalves_sq)
  | .inr .p => move_sq (ofPerm_sq (swp_sq L 1))
  | .inr .x => switch_mul_self _

end HotelGroupNotHyperlinear.Proof.Unseen

end

/-! ## Infinite sequences of integers -/

section

namespace HotelGroupNotHyperlinear.Proof.Eleven

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen

/-- The sequence `k t`: first the integer `k`, then the sequence `t`. -/
def push (k : ℤ) (t : ℕ → ℤ) : ℕ → ℤ
  | 0 => k
  | n + 1 => t n

/-- Every sequence has a first integer, and then goes on. -/
def pushEquiv : ℤ × (ℕ → ℤ) ≃ (ℕ → ℤ) where
  toFun q := push q.1 q.2
  invFun t := (t 0, fun n => t (n + 1))
  left_inv _ := rfl
  right_inv t := funext fun n => by
    cases n with
    | zero => rfl
    | succ n => rfl

/-- The integer with the number `m`: the integers `0, 1, 2, …` have the numbers `1, 3, 5, …`, and `-1, -2, -3, …` have the
numbers `0, 2, 4, …`. -/
def num : ℕ ≃ ℤ where
  toFun m := if m % 2 = 1 then ((m / 2 : ℕ) : ℤ) else -1 - ((m / 2 : ℕ) : ℤ)
  invFun k := if 0 ≤ k then 2 * k.toNat + 1 else 2 * (-1 - k).toNat
  left_inv m := by dsimp only; split_ifs <;> omega
  right_inv k := by dsimp only; split_ifs <;> omega

/-- The infinite sequences of integers, and the sequence `0, 0, 0, …`. -/
def words : Letters (ℕ → ℤ) := ⟨(num.prodCongr (Equiv.refl (ℕ → ℤ))).trans pushEquiv, fun _ => 0⟩

variable (e : ℕ × ℕ ≃ ℕ)

/-! ### The moves `σ`, `p₀` and `x` -/

noncomputable section

/-- Whether two sequences are equal is decided by the law of excluded middle. -/
local instance decSeq : DecidableEq (ℕ → ℤ) := Classical.decEq _

end

end HotelGroupNotHyperlinear.Proof.Eleven

end
