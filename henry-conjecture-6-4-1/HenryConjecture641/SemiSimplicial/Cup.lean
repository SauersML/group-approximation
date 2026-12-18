/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The cup product of cochains on a semi-simplicial set

The cup product of a cochain `x` of degree `p` and a cochain `y` of degree `q` takes a simplex of
dimension `p + q` to the product of the value of `x` on the front face (the first `p + 1` vertices)
and the value of `y` on the back face (the last `q + 1` vertices). This is the formula of Alexander
and Whitney. The cup product of two cocycles is a cocycle (`δ_cup`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace SSSet

/-! ### Front and back faces -/

/-- The inclusion of the first `p + 1` vertices. -/
def front {p n : ℕ} (h : p ≤ n) : SemiSimplexCategory.mk p ⟶ SemiSimplexCategory.mk n :=
  SemiSimplexCategory.homEquiv.symm (Fin.castLEOrderEmb (Nat.succ_le_succ h))

/-- The inclusion of the last `q + 1` vertices. -/
def back {q n : ℕ} (h : q ≤ n) : SemiSimplexCategory.mk q ⟶ SemiSimplexCategory.mk n :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun x : Fin (q + 1) => (⟨x.val + (n - q), by omega⟩ : Fin (n + 1)))
    (fun x y hxy => Nat.add_lt_add_right (show x.val < y.val from hxy) (n - q)))

theorem vert_front {p n : ℕ} (h : p ≤ n) (x : Fin (p + 1)) : (vert (front h) x).val = x.val := by
  unfold vert front
  rw [Equiv.apply_symm_apply]
  rfl

theorem vert_back {q n : ℕ} (h : q ≤ n) (x : Fin (q + 1)) :
    (vert (back h) x).val = x.val + (n - q) := by
  unfold vert back
  rw [Equiv.apply_symm_apply]
  rfl

theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (a : Fin n) :
    (i.succAbove a).val = if a.val < i.val then a.val else a.val + 1 := by
  rcases Fin.castSucc_lt_or_lt_succ i a with h | h
  · have h' : a.val < i.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h']
    rfl
  · have h' : i.val < a.val + 1 := h
    rw [Fin.succAbove_of_lt_succ _ _ h, ite_eq_right (by omega)]
    rfl

variable {X : SSSet}

theorem map_map {k l m : SemiSimplexCategory} (α : k ⟶ l) (β : l ⟶ m) (z : X.obj (op m)) :
    X.map α.op (X.map β.op z) = X.map (α ≫ β).op z := by
  rw [op_comp]
  exact (Functor.map_comp_apply X β.op α.op z).symm

/-- Two ways to go to a face agree if they have the same vertices. -/
theorem map_map_eq {k l l' m : SemiSimplexCategory} {α : k ⟶ l} {β : l ⟶ m} {α' : k ⟶ l'}
    {β' : l' ⟶ m} (h : ∀ x, (vert β (vert α x)).val = (vert β' (vert α' x)).val)
    (z : X.obj (op m)) : X.map α.op (X.map β.op z) = X.map α'.op (X.map β'.op z) := by
  rw [map_map, map_map]
  refine congrArg (fun γ : k ⟶ m => X.map γ.op z) (hom_ext_vert fun x => Fin.ext ?_)
  rw [vert_comp, vert_comp]
  exact h x

theorem map_map_eq_map {k l m : SemiSimplexCategory} {α : k ⟶ l} {β : l ⟶ m} {γ : k ⟶ m}
    (h : ∀ x, (vert β (vert α x)).val = (vert γ x).val) (z : X.obj (op m)) :
    X.map α.op (X.map β.op z) = X.map γ.op z := by
  rw [map_map]
  refine congrArg (fun γ : k ⟶ m => X.map γ.op z) (hom_ext_vert fun x => Fin.ext ?_)
  rw [vert_comp]
  exact h x

section Faces

variable {p q n : ℕ} (z : X.obj (op ⟨n + 1⟩))

/-- A facet opposite to one of the first vertices, seen from the front. -/
theorem front_face (hp : p ≤ n) {i : Fin (n + 2)} {j : Fin (p + 2)} (h : i.val = j.val) :
    X.map (front hp).op (X.face i z) = X.face j (X.map (front (Nat.succ_le_succ hp)).op z) := by
  refine map_map_eq (fun x => ?_) z
  rw [vert_coface, val_succAbove, vert_front, vert_front, vert_coface, val_succAbove, h]

/-- The front face does not see what happens behind it. -/
theorem front_face_gt (hp : p ≤ n) {i : Fin (n + 2)} (h : p < i.val) :
    X.map (front hp).op (X.face i z) = X.map (front (hp.trans n.le_succ)).op z := by
  refine map_map_eq_map (fun x => ?_) z
  rw [vert_coface, val_succAbove, vert_front, vert_front, ite_eq_left (by omega)]

/-- The back face does not see what happens before it. -/
theorem back_face_le (hq : q ≤ n) {i : Fin (n + 2)} (h : i.val ≤ n - q) :
    X.map (back hq).op (X.face i z) = X.map (back (hq.trans n.le_succ)).op z := by
  refine map_map_eq_map (fun x => ?_) z
  rw [vert_coface, val_succAbove, vert_back, vert_back, ite_eq_right (by omega)]
  omega

/-- A facet opposite to one of the last vertices, seen from the back. -/
theorem back_face (hq : q ≤ n) {i : Fin (n + 2)} {j : Fin (q + 2)} (h : i.val = j.val + (n - q)) :
    X.map (back hq).op (X.face i z) = X.face j (X.map (back (Nat.succ_le_succ hq)).op z) := by
  refine map_map_eq (fun x => ?_) z
  rw [vert_coface, val_succAbove, vert_back, vert_back, vert_coface, val_succAbove, h]
  split_ifs <;> omega

theorem face_last_front (hp : p ≤ n) :
    X.face (Fin.last (p + 1)) (X.map (front (Nat.succ_le_succ hp)).op z) =
      X.map (front (hp.trans n.le_succ)).op z := by
  refine map_map_eq_map (fun x => ?_) z
  rw [vert_front, vert_front, vert_coface, val_succAbove, ite_eq_left (by rw [Fin.val_last]; omega)]

theorem face_zero_back (hq : q ≤ n) :
    X.face (0 : Fin (q + 2)) (X.map (back (Nat.succ_le_succ hq)).op z) =
      X.map (back (hq.trans n.le_succ)).op z := by
  refine map_map_eq_map (fun x => ?_) z
  rw [vert_back, vert_back, vert_coface, val_succAbove, ite_eq_right (by rw [Fin.val_zero]; omega)]
  omega

end Faces

/-! ### The cup product -/

variable {R : Type*} [CommRing R] {p q n : ℕ}

/-- The cup product: `x` on the front face times `y` on the back face. -/
def cup (h : p + q = n) (x : X.obj (op ⟨p⟩) → R) (y : X.obj (op ⟨q⟩) → R) :
    X.obj (op ⟨n⟩) → R := fun z =>
  x (X.map (front (Nat.le.intro h)).op z) *
    y (X.map (back (Nat.le.intro ((Nat.add_comm q p).trans h))).op z)

/-- The coboundary, with the signs in the ring. -/
theorem δ_eq_sum_mul (n : ℕ) (c : X.obj (op ⟨n⟩) → R) (z : X.obj (op ⟨n + 1⟩)) :
    δ n c z = ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * c (X.face i z) := by
  rw [δ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **The cup product of two cocycles is a cocycle.** -/
theorem δ_cup (h : p + q = n) {x : X.obj (op ⟨p⟩) → R} {y : X.obj (op ⟨q⟩) → R}
    (hx : δ p x = 0) (hy : δ q y = 0) : δ n (cup h x y) = 0 := by
  funext z
  have hp : p ≤ n := Nat.le.intro h
  have hq : q ≤ n := Nat.le.intro ((Nat.add_comm q p).trans h)
  let F := X.map (front (Nat.succ_le_succ hp)).op z
  let B := X.map (back (Nat.succ_le_succ hq)).op z
  let u : R := x (X.map (front (hp.trans n.le_succ)).op z)
  let v : R := y (X.map (back (hq.trans n.le_succ)).op z)
  have ex : ∑ i : Fin (p + 1), (-1 : R) ^ (i : ℕ) * x (X.face i.castSucc F) +
      (-1) ^ (p + 1) * u = 0 := by
    have e : δ p x F = 0 := congrFun hx F
    rw [δ_eq_sum_mul, Fin.sum_univ_castSucc, face_last_front z hp] at e
    exact e
  have ey : v + ∑ j : Fin (q + 1), (-1 : R) ^ (j.val + 1) * y (X.face j.succ B) = 0 := by
    have e : δ q y B = 0 := congrFun hy B
    rw [δ_eq_sum_mul, Fin.sum_univ_succ, face_zero_back z hq, Fin.val_zero, pow_zero,
      one_mul] at e
    exact e
  have hn : p + 1 + (q + 1) = n + 2 := by omega
  let g : Fin (n + 2) → R := fun i => (-1 : R) ^ (i : ℕ) * cup h x y (X.face i z)
  have h₁ : ∀ i : Fin (p + 1), g (finCongr hn (Fin.castAdd (q + 1) i)) =
      (-1 : R) ^ (i : ℕ) * x (X.face i.castSucc F) * v := by
    intro i
    have hi : (finCongr hn (Fin.castAdd (q + 1) i)).val = i.val := rfl
    change (-1 : R) ^ (finCongr hn (Fin.castAdd (q + 1) i)).val *
      (x (X.map (front _).op (X.face _ z)) * y (X.map (back _).op (X.face _ z))) = _
    rw [front_face z hp (j := i.castSucc) hi, back_face_le z hq (by omega), hi, mul_assoc]
  have h₂ : ∀ j : Fin (q + 1), g (finCongr hn (Fin.natAdd (p + 1) j)) =
      (-1) ^ p * u * ((-1 : R) ^ (j.val + 1) * y (X.face j.succ B)) := by
    intro j
    have hj : (finCongr hn (Fin.natAdd (p + 1) j)).val = p + 1 + j.val := rfl
    change (-1 : R) ^ (finCongr hn (Fin.natAdd (p + 1) j)).val *
      (x (X.map (front _).op (X.face _ z)) * y (X.map (back _).op (X.face _ z))) = _
    rw [front_face_gt z hp (by omega),
      back_face z hq (j := j.succ) (by rw [hj, Fin.val_succ]; omega), hj]
    change (-1 : R) ^ (p + 1 + j.val) * (u * y (X.face j.succ B)) = _
    ring
  have e₁ : ∑ i : Fin (p + 1), (-1 : R) ^ (i : ℕ) * x (X.face i.castSucc F) = (-1) ^ p * u := by
    rw [eq_neg_of_add_eq_zero_left ex]
    ring
  have e₂ := eq_neg_of_add_eq_zero_right ey
  rw [δ_eq_sum_mul]
  change ∑ i, g i = 0
  rw [← Equiv.sum_comp (finCongr hn) g, Fin.sum_univ_add,
    Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_congr rfl fun j _ => h₂ j,
    ← Finset.sum_mul, ← Finset.mul_sum, e₁, e₂]
  ring

/-- The cup product is natural. -/
theorem cup_app {Y : SSSet} (f : X ⟶ Y) (h : p + q = n) (x : Y.obj (op ⟨p⟩) → R)
    (y : Y.obj (op ⟨q⟩) → R) (z : X.obj (op ⟨n⟩)) :
    cup h (fun z => x (f.app (op ⟨p⟩) z)) (fun z => y (f.app (op ⟨q⟩) z)) z =
      cup h x y (f.app (op ⟨n⟩) z) :=
  congrArg₂ (· * ·) (congrArg x (NatTrans.naturality_apply f (front (Nat.le.intro h)).op z))
    (congrArg y (NatTrans.naturality_apply f
      (back (Nat.le.intro ((Nat.add_comm q p).trans h))).op z))

end SSSet

end HenryConjecture641.Lib
