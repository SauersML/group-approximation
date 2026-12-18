/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Free
public import HenryConjecture641.StrictCat.EM
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Sets

/-!
# Functors into `EM A n` are cocycles

Let `K` be a good complex (a finite augmented directed complex with a unital, strongly loop-free
basis, in R. Steiner's words, arXiv:math/0403237), and `νK` its category. A strict functor from
`νK` to `EM A n` is the same as a cocycle of degree `n` on `K` with values in `A`: a function on the
basis elements of dimension `n` that vanishes on boundaries.

* From a cocycle `c` one gets a functor: an arrow `x` goes to the sum of `c` over the source half of
  `x` in dimension `n` (`DirCx.toHom`). The target half gives the same sum, since `c` is a cocycle.
* From a functor one gets the function `b ↦` element of the atom of `b`. That it is a cocycle, and
  that it determines the functor, uses that every arrow of `νK` is a composite of atoms
  (Steiner's Theorem 5.6, `DirCx.gen_atoms`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

variable {K : DirCx} {A : Type} [AddCommGroup A] {n : ℕ}

/-- Cocycles of degree `n` with values in `A`. -/
def Cocycle (K : DirCx) (A : Type) [AddCommGroup A] (n : ℕ) : Type :=
  {c : {b // K.dim b = n} → A // ∀ e, K.dim e = n + 1 → ∑ b, K.d e b.1 • c b = 0}

/-! ### The sum of a function over one half of an arrow -/

/-- The sum of `c` over the half `s` of `x` in dimension `n`. -/
def eval (c : {b // K.dim b = n} → A) (s : Bool) (x : K.Cell) : A :=
  ∑ b : {b // K.dim b = n}, x.x s b.1 • c b

variable (c : {b // K.dim b = n} → A)

theorem eval_congr {s t : Bool} {x y : K.Cell} (h : ∀ b, K.dim b = n → x.x s b = y.x t b) :
    eval c s x = eval c t y :=
  Finset.sum_congr rfl fun b _ => by rw [h b.1 b.2]

theorem eval_eq_zero {s : Bool} {x : K.Cell} (h : ∀ b, K.dim b = n → x.x s b = 0) :
    eval c s x = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [h b.1 b.2, zero_smul]

theorem eval_of_dim_lt {s : Bool} {m : ℕ} {x : K.Cell} (h : K.cat.HasDim m x) (hm : m < n) :
    eval c s x = 0 :=
  eval_eq_zero c fun b hb => (hasDim_iff.1 h).1 s b (by omega)

theorem eval_cut_lt {s t : Bool} {k : ℕ} (hk : k < n) (x : K.Cell) :
    eval c t (x.cut s k) = 0 :=
  eval_eq_zero c fun _ hb => Cell.cut_gt x t (by omega)

theorem eval_cut_gt {s t : Bool} {k : ℕ} (hk : n < k) (x : K.Cell) :
    eval c t (x.cut s k) = eval c t x :=
  eval_congr c fun _ hb => Cell.cut_lt x t (by omega)

theorem eval_cut_self {s t : Bool} (x : K.Cell) : eval c t (x.cut s n) = eval c s x :=
  eval_congr c fun _ hb => Cell.cut_eq x t hb

theorem eval_comp_lt {s : Bool} {k : ℕ} (hk : k < n) (x y : K.Cell)
    (h : x.cut true k = y.cut false k) :
    eval c s (x.comp k y h) = eval c s x + eval c s y := by
  unfold eval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Cell.comp_gt h s (by rw [b.2]; exact hk), add_smul]

theorem eval_comp_ge {k : ℕ} (hk : n ≤ k) (x y : K.Cell) (h : x.cut true k = y.cut false k) :
    eval c false (x.comp k y h) = eval c false x :=
  eval_congr c fun b hb => by
    rcases Nat.lt_or_eq_of_le hk with h' | h'
    · exact Cell.comp_lt h false (by omega)
    · exact Cell.comp_false h (by omega)

theorem eval_atom {x : K.Cell} (b : {b // K.dim b = n}) (h : IsAtom x b.1) (s : Bool) :
    eval c s x = c b := by
  unfold eval
  rw [Finset.sum_eq_single b]
  · rw [h.top s b.1 rfl, ite_eq_left rfl, one_smul]
  · intro a _ hab
    rw [h.top s a.1 (a.2.trans b.2.symm), ite_eq_right fun e => hab (Subtype.ext e), zero_smul]
  · exact fun hb => absurd (Finset.mem_univ b) hb

/-- The halves of an atom one dimension further down are the halves of the boundary. -/
theorem IsAtom.boundary {x : K.Cell} {b : K.B} (h : IsAtom x b) {a : K.B}
    (ha : K.dim a + 1 = K.dim b) : (x.x true a : ℤ) - x.x false a = K.d b a := by
  rw [← x.bdry false a, Finset.sum_eq_single b]
  · rw [h.top false b rfl, ite_eq_left rfl, Nat.cast_one, one_mul]
  · intro e _ he
    by_cases hd : K.dim e = K.dim b
    · rw [h.top false e hd, ite_eq_right he, Nat.cast_zero, zero_mul]
    · rw [d_eq_zero fun h' => hd (h'.symm.trans ha), mul_zero]
  · exact fun hb => absurd (Finset.mem_univ b) hb

theorem eval_sub (x : K.Cell) : eval c true x - eval c false x =
    ∑ a : {b // K.dim b = n}, ((x.x true a.1 : ℤ) - x.x false a.1) • c a := by
  unfold eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_smul, natCast_zsmul, natCast_zsmul]

/-- A cocycle has the same sum over both halves of an arrow. -/
theorem eval_true (c : K.Cocycle A n) (x : K.Cell) : eval c.1 true x = eval c.1 false x := by
  refine sub_eq_zero.mp ?_
  rw [eval_sub]
  calc ∑ a : {b // K.dim b = n}, ((x.x true a.1 : ℤ) - x.x false a.1) • c.1 a
      = ∑ a : {b // K.dim b = n}, ∑ b, (x.x false b : ℤ) • K.d b a.1 • c.1 a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← x.bdry false a.1, Finset.sum_smul]
        exact Finset.sum_congr rfl fun b _ => mul_smul _ _ _
    _ = ∑ b, (x.x false b : ℤ) • ∑ a : {b // K.dim b = n}, K.d b a.1 • c.1 a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.smul_sum.symm
    _ = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : K.dim b = n + 1
        · rw [c.2 b hb, smul_zero]
        · have z : ∑ a : {b // K.dim b = n}, K.d b a.1 • c.1 a = 0 :=
            Finset.sum_eq_zero fun a _ => by
              rw [d_eq_zero (by rw [a.2]; exact fun h => hb h.symm), zero_smul]
          rw [z, smul_zero]

/-! ### The dimension of an arrow -/

/-- The dimension of an arrow of `νK`. -/
noncomputable def cellDim (x : K.Cell) : ℕ := (K.cat.exists_hasDim x).choose

theorem hasDim_cellDim (x : K.Cell) : K.cat.HasDim (cellDim x) x :=
  (K.cat.exists_hasDim x).choose_spec

theorem cellDim_eq {m : ℕ} {x : K.Cell} (h : K.cat.HasDim m x) : cellDim x = m :=
  (hasDim_cellDim x).unique h

theorem cellDim_cut (hK : K.Good) (s : Bool) (k : ℕ) (x : K.Cell) :
    cellDim (x.cut s k) = min k (cellDim x) := by
  have h := hasDim_cellDim x
  rcases Nat.lt_or_ge k (cellDim x) with hk | hk
  · rw [cellDim_eq (hK.cut_dim (s := s) h hk)]
    omega
  · have e : x.cut s k = x :=
      cut_eq_self_iff.2 fun e b hb => (hasDim_iff.1 h).1 e b (by omega)
    rw [e]
    omega

/-! ### From a cocycle to a functor -/

/-- The arrow of `EM A n` that belongs to an arrow of `νK`. -/
noncomputable def toArrow (c : K.Cocycle A n) (x : K.Cell) : (EM A n).carrier :=
  EM.mk (cellDim x) (eval c.1 false x) fun h => eval_of_dim_lt c.1 (hasDim_cellDim x) h

theorem toArrow_cut (hK : K.Good) (c : K.Cocycle A n) (s : Bool) (k : ℕ) (x : K.Cell) :
    toArrow c (x.cut s k) = (EM A n).str.src k (toArrow c x) := by
  refine EM.ext ?_ ?_
  · exact cellDim_cut hK s k x
  · change eval c.1 false (x.cut s k) = _
    rcases Nat.lt_trichotomy k n with hk | hk | hk
    · rw [eval_cut_lt c.1 hk, EM.val_src_lt hk]
    · subst hk
      rw [eval_cut_self, EM.val_src le_rfl]
      cases s
      · rfl
      · exact eval_true c x
    · rw [eval_cut_gt c.1 hk, EM.val_src hk.le]
      rfl

/-- The functor of a cocycle. -/
noncomputable def toHom (hK : K.Good) (c : K.Cocycle A n) : K.nu hK ⟶ EM A n :=
  NUCat.Hom.mk (C := K.nu hK) (D := EM A n) (toArrow c)
    (fun k x => toArrow_cut hK c false k x)
    (fun k x => toArrow_cut hK c true k x)
    (fun k x y h => by
      have h' : (EM A n).str.tgt k (toArrow c x) = (EM A n).str.src k (toArrow c y) :=
        (toArrow_cut hK c true k x).symm.trans
          ((congrArg (toArrow c) h).trans (toArrow_cut hK c false k y))
      refine ⟨h', EM.ext ?_ ?_⟩
      · exact cellDim_eq (comp_dim h (hasDim_cellDim x) (hasDim_cellDim y))
      · rcases Nat.lt_or_ge k n with hk | hk
        · rw [EM.val_comp_lt hk]
          exact eval_comp_lt c.1 hk x y h
        · rw [EM.val_comp_ge hk]
          exact eval_comp_ge c.1 hk x y h)
    (fun _ _ h => EM.hasDim_iff.mpr (cellDim_eq h))

/-! ### From a functor to a cocycle -/

section Functor

variable {hK : K.Good} (F : K.nu hK ⟶ EM A n)

/-- The values of a functor on the atoms of dimension `n`. -/
noncomputable def onAtoms (b : {b // K.dim b = n}) : A := EM.value F (atom hK b.1)

theorem value_of_le {x : K.Cell} (hx : K.cat.Gen (atom hK) x) :
    ∀ m, K.cat.HasDim m x → m ≤ n → EM.value F x = eval (onAtoms F) false x := by
  induction hx with
  | gen b =>
    intro m hm hmn
    have e : K.dim b = m := (isAtom_atom hK b).hasDim.unique hm
    rcases Nat.lt_or_eq_of_le hmn with h | h
    · rw [eval_of_dim_lt _ hm h]
      exact EM.value_eq_zero F hm h
    · exact (eval_atom (onAtoms F) ⟨b, e.trans h⟩ (isAtom_atom hK b) false).symm
  | @comp k x y z hz _ _ hx hy =>
    intro m hm hmn
    obtain ⟨h, rfl⟩ := hz
    have hp := hasDim_cellDim x
    have hq := hasDim_cellDim y
    have e : max (cellDim x) (cellDim y) = m := (comp_dim h hp hq).unique hm
    have ex := hx _ hp (by omega)
    have ey := hy _ hq (by omega)
    rcases Nat.lt_or_ge k n with hk | hk
    · refine (EM.value_comp_lt F hk x y h).trans ?_
      rw [ex, ey]
      exact (eval_comp_lt _ hk x y h).symm
    · refine (EM.value_comp_ge F hk x y h).trans ?_
      rw [ex]
      exact (eval_comp_ge _ hk x y h).symm

/-- Above dimension `n` a functor gives the sum over either half. -/
theorem value_of_gt {m : ℕ} {x : K.Cell} (h : K.cat.HasDim m x)
    (hm : n < m) (s : Bool) : EM.value F x = eval (onAtoms F) s x := by
  have e := value_of_le F (gen_atoms hK (x.cut s n)) n (hK.cut_dim h hm) le_rfl
  rw [eval_cut_self] at e
  rw [← e]
  cases s
  · exact (EM.value_src F le_rfl x).symm
  · exact (EM.value_tgt F le_rfl x).symm

/-- A functor is determined by its values on the atoms of dimension `n`. -/
theorem value_eq (x : K.Cell) :
    EM.value F x = eval (onAtoms F) false x := by
  rcases Nat.lt_or_ge n (cellDim x) with h | h
  · exact value_of_gt F (hasDim_cellDim x) h false
  · exact value_of_le F (gen_atoms hK x) _ (hasDim_cellDim x) h

theorem onAtoms_cocycle (e : K.B) (he : K.dim e = n + 1) :
    ∑ b : {b // K.dim b = n}, K.d e b.1 • onAtoms F b = 0 := by
  have ha := isAtom_atom hK e
  have hm : n < K.dim e := by omega
  have h : eval (onAtoms F) true (atom hK e) - eval (onAtoms F) false (atom hK e) = 0 := by
    rw [← value_of_gt F ha.hasDim hm true, ← value_of_gt F ha.hasDim hm false, sub_self]
  rw [eval_sub] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ha.boundary (by rw [b.2, he])]

end Functor

end DirCx

/-- **Strict functors from `νK` to `EM A n` are cocycles** of degree `n` on `K`. -/
noncomputable def EM_homEquiv {K : DirCx} (hK : K.Good) (A : Type) [AddCommGroup A] (n : ℕ) :
    (K.nu hK ⟶ EM A n) ≃ K.Cocycle A n where
  toFun F := ⟨DirCx.onAtoms F, DirCx.onAtoms_cocycle F⟩
  invFun c := DirCx.toHom hK c
  left_inv F := NUCat.hom_ext fun x => EM.ext
    (EM.dim_toFun F (DirCx.hasDim_cellDim x)).symm (DirCx.value_eq F x).symm
  right_inv c := Subtype.ext
    (funext fun b => DirCx.eval_atom c.1 b (DirCx.isAtom_atom hK b.1) false)

end HenryConjecture641.Lib
