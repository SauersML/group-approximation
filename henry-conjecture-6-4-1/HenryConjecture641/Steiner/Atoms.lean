/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Cells

/-!
# Atoms

The atom of a basis element (R. Steiner, arXiv:math/0403237, Definition 3.2): the smallest arrow
that contains it. Going down from `b` one takes again and again one half of the boundary. Proved
here: this is an arrow of `νK` if the basis is unital; below `b` its two halves have no basis
element in common; and in a strongly loop-free basis the source half comes before `b` and the target
half after `b` (the heart of Steiner's Proposition 3.7).
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable (K : DirCx)

theorem half_true (c : K.B → ℕ) (a : K.B) :
    K.half true c a = (K.bdz (fun b => (c b : ℤ)) a).toNat := by
  simp [half, bdz]

theorem half_false (c : K.B → ℕ) (a : K.B) :
    K.half false c a = (-K.bdz (fun b => (c b : ℤ)) a).toNat := by
  simp [half, bdz]

/-- The atom of `b`, `j` dimensions below `b`. -/
def low (b : K.B) (e : Bool) (j : ℕ) : K.B → ℕ := (K.half e)^[j] (Pi.single b 1)

theorem low_zero (b : K.B) (e : Bool) (a : K.B) : K.low b e 0 a = if a = b then 1 else 0 := by
  simp [low, Pi.single_apply]

theorem low_succ (b : K.B) (e : Bool) (j : ℕ) : K.low b e (j + 1) = K.half e (K.low b e j) :=
  Function.iterate_succ_apply' ..

theorem low_succ_true (b : K.B) (j : ℕ) (a : K.B) :
    K.low b true (j + 1) a = (K.bdz (fun c => (K.low b true j c : ℤ)) a).toNat := by
  rw [low_succ, half_true]

theorem low_succ_false (b : K.B) (j : ℕ) (a : K.B) :
    K.low b false (j + 1) a = (-K.bdz (fun c => (K.low b false j c : ℤ)) a).toNat := by
  rw [low_succ, half_false]

/-- The source half and the target half have the same boundary. -/
theorem bdz_low (b : K.B) (j : ℕ) (a : K.B) :
    K.bdz (fun c => (K.low b true j c : ℤ)) a = K.bdz (fun c => (K.low b false j c : ℤ)) a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    have h1 : (fun c => (K.low b true (j + 1) c : ℤ)) = fun c => (K.low b false (j + 1) c : ℤ) +
        K.bdz (fun c => (K.low b true j c : ℤ)) c := by
      funext c
      rw [low_succ_true, low_succ_false, ← ih c]
      omega
    calc K.bdz (fun c => (K.low b true (j + 1) c : ℤ)) a
        = K.bdz (fun c => (K.low b false (j + 1) c : ℤ) +
            K.bdz (fun c => (K.low b true j c : ℤ)) c) a := by rw [h1]
      _ = K.bdz (fun c => (K.low b false (j + 1) c : ℤ)) a +
            K.bdz (K.bdz (fun c => (K.low b true j c : ℤ))) a := K.bdz_add _ _ a
      _ = _ := by rw [K.bdz_bdz, add_zero]

/-- The coefficients of the atom of `b` in all dimensions. -/
def atomX (b : K.B) (e : Bool) (a : K.B) : ℕ :=
  if K.dim a ≤ K.dim b then K.low b e (K.dim b - K.dim a) a else 0

variable {K}

theorem atomX_gt {b a : K.B} (e : Bool) (h : K.dim b < K.dim a) : K.atomX b e a = 0 :=
  ite_eq_right (not_le.2 h)

theorem atomX_top {b a : K.B} (e : Bool) (h : K.dim a = K.dim b) :
    K.atomX b e a = if a = b then 1 else 0 := by
  rw [atomX, ite_eq_left h.le, h, Nat.sub_self, low_zero]

theorem atomX_self (b : K.B) (e : Bool) : K.atomX b e b = 1 := by
  rw [atomX_top e rfl, ite_eq_left rfl]

theorem atomX_low {b a : K.B} (e : Bool) {j : ℕ} (h : K.dim b = K.dim a + j) :
    K.atomX b e a = K.low b e j a := by
  rw [atomX, ite_eq_left (by omega), show K.dim b - K.dim a = j by omega]

theorem bdz_atomX_low {b a : K.B} (e : Bool) {j : ℕ} (h : K.dim b = K.dim a + j + 1) :
    K.bdz (fun c => (K.atomX b e c : ℤ)) a = K.bdz (fun c => (K.low b e j c : ℤ)) a :=
  K.bdz_congr fun _ hc => congrArg Nat.cast (atomX_low e (by omega))

theorem bdz_atomX (b : K.B) (e : Bool) (a : K.B) :
    K.bdz (fun c => (K.atomX b e c : ℤ)) a = (K.atomX b true a : ℤ) - K.atomX b false a := by
  rcases Nat.lt_or_ge (K.dim a) (K.dim b) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h
    have h1 := K.bdz_low b j a
    rw [bdz_atomX_low e hj, atomX_low true (j := j + 1) hj, atomX_low false (j := j + 1) hj,
      low_succ_true, low_succ_false]
    cases e <;> omega
  · rw [K.bdz_eq_zero fun c hc => by rw [atomX_gt e (by omega), Nat.cast_zero]]
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [atomX_top true h'.symm, atomX_top false h'.symm, sub_self]
    · rw [atomX_gt true h', atomX_gt false h', sub_self]

/-- Below `b` the two halves of the atom have nothing in common. -/
theorem atomX_disj {b a : K.B} (h : K.dim a < K.dim b) :
    K.atomX b true a = 0 ∨ K.atomX b false a = 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h
  have h1 := K.bdz_low b j a
  rw [atomX_low true (j := j + 1) hj, atomX_low false (j := j + 1) hj, low_succ_true,
    low_succ_false]
  omega

/-- The atom of `b`, an arrow of `νK`. -/
def atom (hK : K.Good) (b : K.B) : K.Cell where
  x := K.atomX b
  aug e := by
    refine (Finset.sum_congr rfl fun a ha => ?_).trans (hK.unital e b)
    exact atomX_low e (by rw [dim_eq_zero_of_mem ha, zero_add])
  bdry := bdz_atomX b

theorem atom_injective (hK : K.Good) {b b' : K.B} (h : atom hK b = atom hK b') : b = b' := by
  have h1 : ∀ a, K.atomX b true a = K.atomX b' true a :=
    fun a => congrFun (congrFun (congrArg Cell.x h) true) a
  have h2 := h1 b
  have h3 := h1 b'
  rw [atomX_self] at h2 h3
  rcases lt_trichotomy (K.dim b) (K.dim b') with hd | hd | hd
  · rw [atomX_gt true hd] at h3
    exact absurd h3 zero_ne_one
  · by_contra hne
    rw [atomX_top true hd, ite_eq_right hne] at h2
    exact absurd h2 one_ne_zero
  · rw [atomX_gt true hd] at h2
    exact absurd h2 one_ne_zero

/-! ### The order -/

variable (K) in
/-- `r` is an order as in Steiner's Definition 3.6. -/
def IsOrder (r : K.B → ℕ) : Prop :=
  ∀ a b, (K.bd false b a ≠ 0 → r a < r b) ∧ (K.bd true b a ≠ 0 → r b < r a)

theorem exists_of_bdz_neg {u : K.B → ℕ} {a : K.B} (h : K.bdz (fun c => (u c : ℤ)) a < 0) :
    ∃ c, u c ≠ 0 ∧ K.bd false c a ≠ 0 := by
  by_contra hcon
  refine absurd h (not_lt.2 (Finset.sum_nonneg fun c _ => ?_))
  by_cases hu : u c = 0
  · simp [hu]
  · have h0 : K.bd false c a = 0 := by
      by_contra h0
      exact hcon ⟨c, hu, h0⟩
    rw [d, h0, Nat.cast_zero, sub_zero]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem exists_of_bdz_pos {u : K.B → ℕ} {a : K.B} (h : 0 < K.bdz (fun c => (u c : ℤ)) a) :
    ∃ c, u c ≠ 0 ∧ K.bd true c a ≠ 0 := by
  by_contra hcon
  refine absurd h (not_lt.2 (Finset.sum_nonpos fun c _ => ?_))
  by_cases hu : u c = 0
  · simp [hu]
  · have h0 : K.bd true c a = 0 := by
      by_contra h0
      exact hcon ⟨c, hu, h0⟩
    rw [d, h0, Nat.cast_zero, zero_sub, mul_neg]
    exact Int.neg_nonpos_of_nonneg
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

theorem low_false_lt {r : K.B → ℕ} (hr : K.IsOrder r) {b : K.B} (j : ℕ) {a : K.B}
    (h : K.low b false (j + 1) a ≠ 0) : r a < r b := by
  induction j generalizing a with
  | zero =>
    rw [low_succ_false] at h
    obtain ⟨c, hc, hca⟩ := exists_of_bdz_neg (u := K.low b false 0) (a := a) (by omega)
    rw [low_zero] at hc
    have hcb : c = b := by
      by_contra hne
      exact hc (ite_eq_right hne)
    exact hcb ▸ (hr a c).1 hca
  | succ j ih =>
    rw [low_succ_false] at h
    obtain ⟨c, hc, hca⟩ := exists_of_bdz_neg (u := K.low b false (j + 1)) (a := a) (by omega)
    exact ((hr a c).1 hca).trans (ih hc)

theorem low_true_lt {r : K.B → ℕ} (hr : K.IsOrder r) {b : K.B} (j : ℕ) {a : K.B}
    (h : K.low b true (j + 1) a ≠ 0) : r b < r a := by
  induction j generalizing a with
  | zero =>
    rw [low_succ_true] at h
    obtain ⟨c, hc, hca⟩ := exists_of_bdz_pos (u := K.low b true 0) (a := a) (by omega)
    rw [low_zero] at hc
    have hcb : c = b := by
      by_contra hne
      exact hc (ite_eq_right hne)
    exact hcb ▸ (hr a c).2 hca
  | succ j ih =>
    rw [low_succ_true] at h
    obtain ⟨c, hc, hca⟩ := exists_of_bdz_pos (u := K.low b true (j + 1)) (a := a) (by omega)
    exact (ih hc).trans ((hr a c).2 hca)

/-- The source half of the atom of `b` comes before `b`. -/
theorem atomX_false_lt {r : K.B → ℕ} (hr : K.IsOrder r) {b a : K.B} (hd : K.dim a < K.dim b)
    (h : K.atomX b false a ≠ 0) : r a < r b := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hd
  rw [atomX_low false (j := j + 1) hj] at h
  exact low_false_lt hr j h

/-- The target half of the atom of `b` comes after `b`. -/
theorem atomX_true_lt {r : K.B → ℕ} (hr : K.IsOrder r) {b a : K.B} (hd : K.dim a < K.dim b)
    (h : K.atomX b true a ≠ 0) : r b < r a := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hd
  rw [atomX_low true (j := j + 1) hj] at h
  exact low_true_lt hr j h

end DirCx

end HenryConjecture641.Lib
