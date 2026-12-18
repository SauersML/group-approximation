/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.EM

/-!
# A category over `EM A n` in which every sphere can be filled

An auxiliary category for the proof that `EM A n` is fibrant. An arrow of `EMPath A n` has a
dimension `m`, an element `val` of `A` and a second element `dif`; below dimension `n` both are
zero, and in dimension `n` the second one is zero. In a dimension above `n` such an arrow goes from
the `n`-arrow `val` to the `n`-arrow `val + dif`. So two arrows of dimension `n` with different
elements, which are the ends of no arrow of `EM A n`, are the ends of an arrow here.

* `EMPath.exists_fills`: every pair of parallel arrows is the pair of ends of an arrow. Hence every
  functor to `EMPath A n` extends to a freely added cell.
* `EMPath.eq_of_parallel`: parallel arrows of dimension greater than `n` are equal.
* `EM.diag`: the functor `EM A n → EMPath A n` with `dif = 0`. It is injective.

The definition of a category is S. Henry, arXiv:1711.00744, Definition 1.1.1 and A.5.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

/-- An arrow of `EMPath A n`: from `val` to `val + dif`. -/
@[ext] structure PathCell (A : Type u) [AddCommGroup A] (n : ℕ) where
  dim : ℕ
  val : A
  dif : A
  low : dim < n → val = 0
  flat : dim ≤ n → dif = 0

namespace PathCell

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- The source in dimension `k`. -/
def src (k : ℕ) (x : PathCell A n) : PathCell A n where
  dim := min k x.dim
  val := if k < n then 0 else x.val
  dif := if k ≤ n then 0 else x.dif
  low h := by
    split_ifs with hk
    · rfl
    · exact x.low (by omega)
  flat h := by
    split_ifs with hk
    · rfl
    · exact x.flat (by omega)

/-- The target in dimension `k`. -/
def tgt (k : ℕ) (x : PathCell A n) : PathCell A n where
  dim := min k x.dim
  val := if k < n then 0 else if k = n then x.val + x.dif else x.val
  dif := if k ≤ n then 0 else x.dif
  low h := by
    split_ifs with hk hk'
    · rfl
    · rw [x.low (by omega), x.flat (by omega), add_zero]
    · exact x.low (by omega)
  flat h := by
    split_ifs with hk
    · rfl
    · exact x.flat (by omega)

/-- The composite in direction `k`. -/
def comp (k : ℕ) (x y : PathCell A n) : PathCell A n where
  dim := max x.dim y.dim
  val := if k < n then x.val + y.val else x.val
  dif := if k ≤ n then x.dif + y.dif else x.dif
  low h := by
    have hx := x.low (by omega)
    have hy := y.low (by omega)
    split_ifs
    · rw [hx, hy, add_zero]
    · exact hx
  flat h := by
    have hx := x.flat (by omega)
    have hy := y.flat (by omega)
    split_ifs
    · rw [hx, hy, add_zero]
    · exact hx

/-! ### The elements of the ends and of the composite -/

section Elements

variable {k : ℕ} (x y : PathCell A n)

theorem src_val_lt (hk : k < n) : (src k x).val = 0 := ite_eq_left hk

theorem src_val_ge (hk : n ≤ k) : (src k x).val = x.val := ite_eq_right (Nat.not_lt.mpr hk)

theorem src_dif_le (hk : k ≤ n) : (src k x).dif = 0 := ite_eq_left hk

theorem src_dif_gt (hk : n < k) : (src k x).dif = x.dif := ite_eq_right (Nat.not_le.mpr hk)

theorem tgt_val_lt (hk : k < n) : (tgt k x).val = 0 := ite_eq_left hk

theorem tgt_val_eq (hk : k = n) : (tgt k x).val = x.val + x.dif := by
  change (if k < n then 0 else if k = n then x.val + x.dif else x.val) = _
  rw [ite_eq_right (Nat.not_lt.mpr hk.symm.le), ite_eq_left hk]

theorem tgt_val_gt (hk : n < k) : (tgt k x).val = x.val := by
  change (if k < n then 0 else if k = n then x.val + x.dif else x.val) = _
  rw [ite_eq_right (Nat.not_lt.mpr hk.le), ite_eq_right hk.ne']

theorem tgt_dif_le (hk : k ≤ n) : (tgt k x).dif = 0 := ite_eq_left hk

theorem tgt_dif_gt (hk : n < k) : (tgt k x).dif = x.dif := ite_eq_right (Nat.not_le.mpr hk)

theorem comp_val_lt (hk : k < n) : (comp k x y).val = x.val + y.val := ite_eq_left hk

theorem comp_val_ge (hk : n ≤ k) : (comp k x y).val = x.val := ite_eq_right (Nat.not_lt.mpr hk)

theorem comp_dif_le (hk : k ≤ n) : (comp k x y).dif = x.dif + y.dif := ite_eq_left hk

theorem comp_dif_gt (hk : n < k) : (comp k x y).dif = x.dif := ite_eq_right (Nat.not_le.mpr hk)

/-- An arrow with `dif = 0` has the same element at both ends. -/
theorem tgt_val_of_dif (hk : n ≤ k) (h : x.dif = 0) : (tgt k x).val = x.val := by
  rcases Nat.lt_or_eq_of_le hk with hk | hk
  · exact tgt_val_gt x hk
  · rw [tgt_val_eq x hk.symm, h, add_zero]

end Elements

/-- What it means that two arrows can be composed. -/
theorem glue_iff {k : ℕ} {x y : PathCell A n} : tgt k x = src k y ↔
    min k x.dim = min k y.dim ∧ (k = n → x.val + x.dif = y.val) ∧
      (n < k → x.val = y.val ∧ x.dif = y.dif) := by
  constructor
  · intro h
    refine ⟨congrArg PathCell.dim h, fun hk => ?_, fun hk => ⟨?_, ?_⟩⟩
    · rw [← tgt_val_eq x hk, h, src_val_ge y hk.symm.le]
    · rw [← tgt_val_gt x hk, h, src_val_ge y hk.le]
    · rw [← tgt_dif_gt x hk, h, src_dif_gt y hk]
  · rintro ⟨h, h₁, h₂⟩
    refine PathCell.ext h ?_ ?_
    · rcases Nat.lt_trichotomy k n with hk | hk | hk
      · rw [tgt_val_lt x hk, src_val_lt y hk]
      · rw [tgt_val_eq x hk, src_val_ge y hk.symm.le, h₁ hk]
      · rw [tgt_val_gt x hk, src_val_ge y hk.le, (h₂ hk).1]
    · rcases Nat.lt_or_ge n k with hk | hk
      · rw [tgt_dif_gt x hk, src_dif_gt y hk, (h₂ hk).2]
      · rw [tgt_dif_le x hk, src_dif_le y hk]

/-! ### The laws -/

section Laws

variable {k m : ℕ} (x y z w : PathCell A n)

theorem src_src_lt (h : k < m) : src k (src m x) = src k x := by
  refine PathCell.ext ?_ ?_ ?_
  · change min k (min m x.dim) = min k x.dim
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [src_val_lt _ hk, src_val_lt _ hk]
    · rw [src_val_ge _ hk, src_val_ge _ (Nat.le_trans hk h.le), src_val_ge _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [src_dif_gt _ hk, src_dif_gt _ (hk.trans h), src_dif_gt _ hk]
    · rw [src_dif_le _ hk, src_dif_le _ hk]

theorem src_tgt_lt (h : k < m) : src k (tgt m x) = src k x := by
  refine PathCell.ext ?_ ?_ ?_
  · change min k (min m x.dim) = min k x.dim
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [src_val_lt _ hk, src_val_lt _ hk]
    · rw [src_val_ge _ hk, tgt_val_gt _ (Nat.lt_of_le_of_lt hk h), src_val_ge _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [src_dif_gt _ hk, tgt_dif_gt _ (hk.trans h), src_dif_gt _ hk]
    · rw [src_dif_le _ hk, src_dif_le _ hk]

theorem tgt_src_lt (h : k < m) : tgt k (src m x) = tgt k x := by
  refine PathCell.ext ?_ ?_ ?_
  · change min k (min m x.dim) = min k x.dim
    omega
  · rcases Nat.lt_trichotomy k n with hk | hk | hk
    · rw [tgt_val_lt _ hk, tgt_val_lt _ hk]
    · rw [tgt_val_eq _ hk, tgt_val_eq _ hk, src_val_ge _ (hk.symm.trans_lt h).le,
        src_dif_gt _ (hk.symm.trans_lt h)]
    · rw [tgt_val_gt _ hk, src_val_ge _ (hk.trans h).le, tgt_val_gt _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [tgt_dif_gt _ hk, src_dif_gt _ (hk.trans h), tgt_dif_gt _ hk]
    · rw [tgt_dif_le _ hk, tgt_dif_le _ hk]

theorem tgt_tgt_lt (h : k < m) : tgt k (tgt m x) = tgt k x := by
  refine PathCell.ext ?_ ?_ ?_
  · change min k (min m x.dim) = min k x.dim
    omega
  · rcases Nat.lt_trichotomy k n with hk | hk | hk
    · rw [tgt_val_lt _ hk, tgt_val_lt _ hk]
    · rw [tgt_val_eq _ hk, tgt_val_eq _ hk, tgt_val_gt _ (hk.symm.trans_lt h),
        tgt_dif_gt _ (hk.symm.trans_lt h)]
    · rw [tgt_val_gt _ hk, tgt_val_gt _ (hk.trans h), tgt_val_gt _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [tgt_dif_gt _ hk, tgt_dif_gt _ (hk.trans h), tgt_dif_gt _ hk]
    · rw [tgt_dif_le _ hk, tgt_dif_le _ hk]

variable {x} in
theorem src_of_le (h : x.dim ≤ k) : src k x = x := by
  refine PathCell.ext (Nat.min_eq_right h) ?_ ?_
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [src_val_lt _ hk, x.low (h.trans_lt hk)]
    · rw [src_val_ge _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [src_dif_gt _ hk]
    · rw [src_dif_le _ hk, x.flat (h.trans hk)]

variable {x} in
theorem tgt_of_le (h : x.dim ≤ k) : tgt k x = x := by
  refine PathCell.ext (Nat.min_eq_right h) ?_ ?_
  · rcases Nat.lt_trichotomy k n with hk | hk | hk
    · rw [tgt_val_lt _ hk, x.low (h.trans_lt hk)]
    · rw [tgt_val_eq _ hk, x.flat (h.trans hk.le), add_zero]
    · rw [tgt_val_gt _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [tgt_dif_gt _ hk]
    · rw [tgt_dif_le _ hk, x.flat (h.trans hk)]

theorem comp_src_self (k : ℕ) : comp k (src k x) x = x := by
  refine PathCell.ext ?_ ?_ ?_
  · change max (min k x.dim) x.dim = x.dim
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [comp_val_lt _ _ hk, src_val_lt _ hk, zero_add]
    · rw [comp_val_ge _ _ hk, src_val_ge _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [comp_dif_gt _ _ hk, src_dif_gt _ hk]
    · rw [comp_dif_le _ _ hk, src_dif_le _ hk, zero_add]

theorem comp_tgt_self (k : ℕ) : comp k x (tgt k x) = x := by
  refine PathCell.ext ?_ ?_ ?_
  · change max x.dim (min k x.dim) = x.dim
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [comp_val_lt _ _ hk, tgt_val_lt _ hk, add_zero]
    · rw [comp_val_ge _ _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [comp_dif_gt _ _ hk]
    · rw [comp_dif_le _ _ hk, tgt_dif_le _ hk, add_zero]

variable {x y} in
theorem src_comp (h : tgt k x = src k y) : src k (comp k x y) = src k x := by
  have h₀ := (glue_iff.mp h).1
  refine PathCell.ext ?_ ?_ ?_
  · change min k (max x.dim y.dim) = min k x.dim
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [src_val_lt _ hk, src_val_lt _ hk]
    · rw [src_val_ge _ hk, comp_val_ge _ _ hk, src_val_ge _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [src_dif_gt _ hk, comp_dif_gt _ _ hk, src_dif_gt _ hk]
    · rw [src_dif_le _ hk, src_dif_le _ hk]

variable {x y} in
theorem tgt_comp (h : tgt k x = src k y) : tgt k (comp k x y) = tgt k y := by
  obtain ⟨h₀, h₁, h₂⟩ := glue_iff.mp h
  refine PathCell.ext ?_ ?_ ?_
  · change min k (max x.dim y.dim) = min k y.dim
    omega
  · rcases Nat.lt_trichotomy k n with hk | hk | hk
    · rw [tgt_val_lt _ hk, tgt_val_lt _ hk]
    · rw [tgt_val_eq _ hk, tgt_val_eq _ hk, comp_val_ge _ _ hk.symm.le, comp_dif_le _ _ hk.le,
        ← h₁ hk, add_assoc]
    · rw [tgt_val_gt _ hk, comp_val_ge _ _ hk.le, tgt_val_gt _ hk, (h₂ hk).1]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [tgt_dif_gt _ hk, comp_dif_gt _ _ hk, tgt_dif_gt _ hk, (h₂ hk).2]
    · rw [tgt_dif_le _ hk, tgt_dif_le _ hk]

theorem src_comp_lt (h : k < m) : src m (comp k x y) = comp k (src m x) (src m y) := by
  refine PathCell.ext ?_ ?_ ?_
  · change min m (max x.dim y.dim) = max (min m x.dim) (min m y.dim)
    omega
  · rcases Nat.lt_or_ge m n with hm | hm
    · rw [src_val_lt _ hm, comp_val_lt _ _ (h.trans hm), src_val_lt _ hm, src_val_lt _ hm,
        add_zero]
    · rcases Nat.lt_or_ge k n with hk | hk
      · rw [src_val_ge _ hm, comp_val_lt _ _ hk, comp_val_lt _ _ hk, src_val_ge _ hm,
          src_val_ge _ hm]
      · rw [src_val_ge _ hm, comp_val_ge _ _ hk, comp_val_ge _ _ hk, src_val_ge _ hm]
  · rcases Nat.lt_or_ge n m with hm | hm
    · rcases Nat.lt_or_ge n k with hk | hk
      · rw [src_dif_gt _ hm, comp_dif_gt _ _ hk, comp_dif_gt _ _ hk, src_dif_gt _ hm]
      · rw [src_dif_gt _ hm, comp_dif_le _ _ hk, comp_dif_le _ _ hk, src_dif_gt _ hm,
          src_dif_gt _ hm]
    · rw [src_dif_le _ hm, comp_dif_le _ _ (h.le.trans hm), src_dif_le _ hm, src_dif_le _ hm,
        add_zero]

theorem tgt_comp_lt (h : k < m) : tgt m (comp k x y) = comp k (tgt m x) (tgt m y) := by
  refine PathCell.ext ?_ ?_ ?_
  · change min m (max x.dim y.dim) = max (min m x.dim) (min m y.dim)
    omega
  · rcases Nat.lt_trichotomy m n with hm | hm | hm
    · rw [tgt_val_lt _ hm, comp_val_lt _ _ (h.trans hm), tgt_val_lt _ hm, tgt_val_lt _ hm,
        add_zero]
    · have hk : k < n := h.trans_eq hm
      rw [tgt_val_eq _ hm, comp_val_lt _ _ hk, comp_dif_le _ _ hk.le, comp_val_lt _ _ hk,
        tgt_val_eq _ hm, tgt_val_eq _ hm]
      exact add_add_add_comm _ _ _ _
    · rcases Nat.lt_or_ge k n with hk | hk
      · rw [tgt_val_gt _ hm, comp_val_lt _ _ hk, comp_val_lt _ _ hk, tgt_val_gt _ hm,
          tgt_val_gt _ hm]
      · rw [tgt_val_gt _ hm, comp_val_ge _ _ hk, comp_val_ge _ _ hk, tgt_val_gt _ hm]
  · rcases Nat.lt_or_ge n m with hm | hm
    · rcases Nat.lt_or_ge n k with hk | hk
      · rw [tgt_dif_gt _ hm, comp_dif_gt _ _ hk, comp_dif_gt _ _ hk, tgt_dif_gt _ hm]
      · rw [tgt_dif_gt _ hm, comp_dif_le _ _ hk, comp_dif_le _ _ hk, tgt_dif_gt _ hm,
          tgt_dif_gt _ hm]
    · rw [tgt_dif_le _ hm, comp_dif_le _ _ (h.le.trans hm), tgt_dif_le _ hm, tgt_dif_le _ hm,
        add_zero]

theorem comp_assoc (k : ℕ) : comp k x (comp k y z) = comp k (comp k x y) z := by
  refine PathCell.ext (Nat.max_assoc x.dim y.dim z.dim).symm ?_ ?_
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [comp_val_lt _ _ hk, comp_val_lt _ _ hk, comp_val_lt _ _ hk, comp_val_lt _ _ hk,
        add_assoc]
    · rw [comp_val_ge _ _ hk, comp_val_ge _ _ hk, comp_val_ge _ _ hk]
  · rcases Nat.lt_or_ge n k with hk | hk
    · rw [comp_dif_gt _ _ hk, comp_dif_gt _ _ hk, comp_dif_gt _ _ hk]
    · rw [comp_dif_le _ _ hk, comp_dif_le _ _ hk, comp_dif_le _ _ hk, comp_dif_le _ _ hk,
        add_assoc]

theorem comp_comp (h : k < m) :
    comp k (comp m x y) (comp m z w) = comp m (comp k x z) (comp k y w) := by
  refine PathCell.ext ?_ ?_ ?_
  · change max (max x.dim y.dim) (max z.dim w.dim) = max (max x.dim z.dim) (max y.dim w.dim)
    omega
  · rcases Nat.lt_or_ge m n with hm | hm
    · have hk : k < n := h.trans hm
      rw [comp_val_lt _ _ hk, comp_val_lt _ _ hm, comp_val_lt _ _ hm, comp_val_lt _ _ hm,
        comp_val_lt _ _ hk, comp_val_lt _ _ hk]
      exact add_add_add_comm _ _ _ _
    · rcases Nat.lt_or_ge k n with hk | hk
      · rw [comp_val_lt _ _ hk, comp_val_ge _ _ hm, comp_val_ge _ _ hm, comp_val_ge _ _ hm,
          comp_val_lt _ _ hk]
      · rw [comp_val_ge _ _ hk, comp_val_ge _ _ hm, comp_val_ge _ _ hm, comp_val_ge _ _ hk]
  · rcases Nat.lt_or_ge n m with hm | hm
    · rcases Nat.lt_or_ge n k with hk | hk
      · rw [comp_dif_gt _ _ hk, comp_dif_gt _ _ hm, comp_dif_gt _ _ hm, comp_dif_gt _ _ hk]
      · rw [comp_dif_le _ _ hk, comp_dif_gt _ _ hm, comp_dif_gt _ _ hm, comp_dif_gt _ _ hm,
          comp_dif_le _ _ hk]
    · have hk : k ≤ n := h.le.trans hm
      rw [comp_dif_le _ _ hk, comp_dif_le _ _ hm, comp_dif_le _ _ hm, comp_dif_le _ _ hm,
        comp_dif_le _ _ hk, comp_dif_le _ _ hk]
      exact add_add_add_comm _ _ _ _

variable {x y} in
/-- The lower ends of a composite are those of its first and of its second member. -/
theorem ends_comp (h : k < m) (h' : tgt m x = src m y) :
    (src k (comp m x y) = src k x ∧ tgt k (comp m x y) = tgt k x) ∧
      (src k (comp m x y) = src k y ∧ tgt k (comp m x y) = tgt k y) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← src_src_lt (comp m x y) h, src_comp h', src_src_lt x h]
  · rw [← tgt_src_lt (comp m x y) h, src_comp h', tgt_src_lt x h]
  · rw [← src_tgt_lt (comp m x y) h, tgt_comp h', src_tgt_lt y h]
  · rw [← tgt_tgt_lt (comp m x y) h, tgt_comp h', tgt_tgt_lt y h]

end Laws

/-- The laws of a strict infinity-category. -/
def infCat (A : Type u) [AddCommGroup A] (n : ℕ) : InfCat (PathCell A n) where
  src := src
  tgt := tgt
  comp k x y _ := comp k x y
  exists_dim x := ⟨x.dim, src_of_le le_rfl, tgt_of_le le_rfl⟩
  src_src_lt x h := src_src_lt x h
  src_tgt_lt x h := src_tgt_lt x h
  tgt_src_lt x h := tgt_src_lt x h
  tgt_tgt_lt x h := tgt_tgt_lt x h
  src_src_ge _ h := src_of_le ((Nat.min_le_left _ _).trans h)
  src_tgt_ge _ h := src_of_le ((Nat.min_le_left _ _).trans h)
  tgt_src_ge _ h := tgt_of_le ((Nat.min_le_left _ _).trans h)
  tgt_tgt_ge _ h := tgt_of_le ((Nat.min_le_left _ _).trans h)
  src_comp_self k x _ := comp_src_self x k
  comp_tgt_self k x _ := comp_tgt_self x k
  src_comp _ _ _ h := src_comp h
  tgt_comp _ _ _ h := tgt_comp h
  src_comp_gt x y h hk := by
    refine ⟨?_, src_comp_lt x y hk⟩
    rw [tgt_src_lt _ hk, src_src_lt _ hk, h]
  tgt_comp_gt x y h hk := by
    refine ⟨?_, tgt_comp_lt x y hk⟩
    rw [tgt_tgt_lt _ hk, src_tgt_lt _ hk, h]
  assoc k x y z h₁ h₂ := by
    have h₃ : tgt k x = src k y := h₂.trans (src_comp h₁)
    exact ⟨h₃, (tgt_comp h₃).trans h₁, comp_assoc x y z k⟩
  assoc' k x y z h₃ h₄ := by
    have h₁ : tgt k y = src k z := (tgt_comp h₃).symm.trans h₄
    exact ⟨h₁, h₃.trans (src_comp h₁).symm, (comp_assoc x y z k).symm⟩
  interchange := @fun k m x y z w h₁ h₂ h₃ hk => by
    have e : tgt k (comp m x y) = src k (comp m z w) := h₃
    have a := ends_comp hk h₁
    have b := ends_comp hk h₂
    have h₆ : tgt m (comp k x z) = src m (comp k y w) := by
      have e₁ : tgt m x = src m y := h₁
      have e₂ : tgt m z = src m w := h₂
      rw [tgt_comp_lt _ _ hk, src_comp_lt _ _ hk, e₁, e₂]
    exact ⟨(a.1.2.symm.trans e).trans b.1.1, (a.2.2.symm.trans e).trans b.2.1, h₆,
      comp_comp x y z w hk⟩

theorem hasDim_iff {m : ℕ} {x : PathCell A n} : (infCat A n).HasDim m x ↔ x.dim = m := by
  constructor
  · rintro ⟨h, h'⟩
    have h₁ : min m x.dim = x.dim := congrArg PathCell.dim h
    by_contra hne
    exact h' x.dim (by omega) (src_of_le le_rfl)
  · rintro rfl
    refine ⟨src_of_le le_rfl, fun l hl e => ?_⟩
    have h₁ : min l x.dim = x.dim := congrArg PathCell.dim e
    omega

theorem nonUnital (A : Type u) [AddCommGroup A] (n : ℕ) : (infCat A n).NonUnital where
  src_dim k m x h hk := by
    rw [hasDim_iff] at h ⊢
    exact (congrArg (min k) h).trans (Nat.min_eq_left hk.le)
  tgt_dim k m x h hk := by
    rw [hasDim_iff] at h ⊢
    exact (congrArg (min k) h).trans (Nat.min_eq_left hk.le)
  comp_dim k l m x y h hx hy := by
    rw [hasDim_iff] at hx hy ⊢
    exact congrArg₂ max hx hy

/-- The arrow from an element to itself. -/
def diag (x : EMCell A n) : PathCell A n := ⟨x.dim, x.val, 0, x.low, fun _ => rfl⟩

theorem diag_src (k : ℕ) (x : EMCell A n) : diag (EMCell.bd k x) = src k (diag x) :=
  PathCell.ext rfl rfl (ite_self (0 : A)).symm

theorem diag_tgt (k : ℕ) (x : EMCell A n) : diag (EMCell.bd k x) = tgt k (diag x) := by
  refine PathCell.ext rfl ?_ (ite_self (0 : A)).symm
  rcases Nat.lt_or_ge k n with hk | hk
  · exact (EMCell.val_bd_lt hk x).trans (tgt_val_lt (diag x) hk).symm
  · exact (EMCell.val_bd_ge hk x).trans (tgt_val_of_dif (diag x) hk rfl).symm

theorem diag_comp (k : ℕ) (x y : EMCell A n) :
    diag (EMCell.cp k x y) = comp k (diag x) (diag y) := by
  refine PathCell.ext rfl rfl ?_
  change (0 : A) = if k ≤ n then (0 : A) + 0 else 0
  rw [add_zero, ite_self]

end PathCell

/-- The auxiliary category: arrows of dimension above `n` go from one element to another. -/
def EMPath (A : Type u) [AddCommGroup A] (n : ℕ) : NUCat.{u} :=
  ⟨PathCell A n, PathCell.infCat A n, PathCell.nonUnital A n⟩

namespace EMPath

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- The element at the source. -/
def val (x : (EMPath A n).carrier) : A := PathCell.val x

/-- The element at the target minus the element at the source. -/
def dif (x : (EMPath A n).carrier) : A := PathCell.dif x

/-- **Parallel arrows of dimension greater than `n` are equal.** -/
theorem eq_of_parallel {l : ℕ} (hl : n < l) {s t : (EMPath A n).carrier}
    (h : (EMPath A n).Parallel l s t) : s = t := by
  obtain ⟨hs, ht, h⟩ := h
  have ds : PathCell.dim s = l := PathCell.hasDim_iff.mp hs
  have dt : PathCell.dim t = l := PathCell.hasDim_iff.mp ht
  have e₁ : PathCell.src n s = PathCell.src n t := (h n hl).1
  have e₂ : PathCell.tgt n s = PathCell.tgt n t := (h n hl).2
  have h₁ : PathCell.val s = PathCell.val t := by
    rw [← PathCell.src_val_ge s le_rfl, e₁, PathCell.src_val_ge t le_rfl]
  have h₂ : PathCell.val s + PathCell.dif s = PathCell.val t + PathCell.dif t := by
    rw [← PathCell.tgt_val_eq s rfl, e₂, PathCell.tgt_val_eq t rfl]
  rw [h₁] at h₂
  exact PathCell.ext (ds.trans dt.symm) h₁ (add_left_cancel h₂)

/-- **Every sphere can be filled.** -/
theorem exists_fills {m : ℕ} (σ : (EMPath A n).Sphere m) : ∃ d, (EMPath A n).Fills m σ d := by
  cases m with
  | zero =>
    let d : PathCell A n := ⟨0, 0, 0, fun _ => rfl, fun _ => rfl⟩
    have hd : (PathCell.infCat A n).HasDim 0 d := PathCell.hasDim_iff.mpr rfl
    exact ⟨d, hd⟩
  | succ l =>
    obtain ⟨⟨s, t⟩, h⟩ := σ
    have ds : PathCell.dim s = l := PathCell.hasDim_iff.mp h.1
    have dt : PathCell.dim t = l := PathCell.hasDim_iff.mp h.2.1
    suffices H : ∃ d : PathCell A n, d.dim = l + 1 ∧ PathCell.src l d = s ∧
        PathCell.tgt l d = t by
      obtain ⟨d, h₁, h₂, h₃⟩ := H
      have hd : (PathCell.infCat A n).HasDim (l + 1) d := PathCell.hasDim_iff.mpr h₁
      exact ⟨d, hd, h₂, h₃⟩
    rcases Nat.lt_trichotomy l n with hl | hl | hl
    · refine ⟨⟨l + 1, 0, 0, fun _ => rfl, fun _ => rfl⟩, rfl, ?_, ?_⟩
      · refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans ds.symm) ?_ ?_
        · rw [PathCell.src_val_lt _ hl, PathCell.low s (ds.trans_lt hl)]
        · rw [PathCell.src_dif_le _ hl.le, PathCell.flat s (ds.trans_le hl.le)]
      · refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans dt.symm) ?_ ?_
        · rw [PathCell.tgt_val_lt _ hl, PathCell.low t (dt.trans_lt hl)]
        · rw [PathCell.tgt_dif_le _ hl.le, PathCell.flat t (dt.trans_le hl.le)]
    · refine ⟨⟨l + 1, PathCell.val s, PathCell.val t - PathCell.val s, fun h' => ?_,
        fun h' => ?_⟩, rfl, ?_, ?_⟩
      · exact absurd h' (by omega)
      · exact absurd h' (by omega)
      · refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans ds.symm) ?_ ?_
        · exact PathCell.src_val_ge _ hl.symm.le
        · rw [PathCell.src_dif_le _ hl.le, PathCell.flat s (ds.trans_le hl.le)]
      · refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans dt.symm) ?_ ?_
        · rw [PathCell.tgt_val_eq _ hl]
          exact add_sub_cancel _ _
        · rw [PathCell.tgt_dif_le _ hl.le, PathCell.flat t (dt.trans_le hl.le)]
    · have e : s = t := eq_of_parallel hl h
      refine ⟨⟨l + 1, PathCell.val s, PathCell.dif s, fun h' => ?_, fun h' => ?_⟩, rfl, ?_, ?_⟩
      · exact absurd h' (by omega)
      · exact absurd h' (by omega)
      · refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans ds.symm) ?_ ?_
        · exact PathCell.src_val_ge _ hl.le
        · exact PathCell.src_dif_gt _ hl
      · refine Eq.trans ?_ e
        refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans ds.symm) ?_ ?_
        · exact PathCell.tgt_val_gt _ hl
        · exact PathCell.tgt_dif_gt _ hl

end EMPath

/-- The functor that takes an element to the arrow from it to itself. -/
def EM.diag (A : Type u) [AddCommGroup A] (n : ℕ) : NUCat.Hom (EM A n) (EMPath A n) where
  toFun := PathCell.diag
  map_src := PathCell.diag_src
  map_tgt := PathCell.diag_tgt
  map_comp k x y h := ⟨(PathCell.diag_tgt k x).symm.trans
    ((congrArg PathCell.diag h).trans (PathCell.diag_src k y)), PathCell.diag_comp k x y⟩
  map_dim _ _ h := PathCell.hasDim_iff.mpr (EMCell.hasDim_iff.mp h)

end HenryConjecture641.Lib
