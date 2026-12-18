/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.CatMathlib
public import HenryConjecture641.Steiner.Atoms
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Positivity

/-!
# The category of a good complex has no identities

The mathematics is R. Steiner's, *Omega-categories and chain complexes*, arXiv:math/0403237,
sections 2 and 3. The condition on dimensions is A.5 in S. Henry, arXiv:1711.00744.

* `DirCx.hasDim_iff`: the dimension of an arrow is the highest dimension in which it is not zero.
* `DirCx.nonUnital`, `DirCx.nu`: for a good basis the arrows form a category without identities.
* `DirCx.IsAtom`: the atom of a basis element, described by three properties. They determine it
  (`IsAtom.eq_atom`), and if every basis element has such an arrow, the basis is unital
  (`IsAtom.unital`). For the simplex and for joins this is the way to the atoms.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable {K : DirCx}

theorem d_eq_zero {b a : K.B} (h : K.dim a + 1 ≠ K.dim b) : K.d b a = 0 :=
  Classical.byContradiction fun h' => h (K.dim_of_d_ne_zero h')

theorem cell_eq {x y : K.Cell} (h : ∀ e b, x.x e b = y.x e b) : x = y :=
  Cell.ext (funext fun e => funext fun b => h e b)

/-- The values of the source (`s = false`) and the target (`s = true`) in direction `k`. -/
theorem cut_x (s : Bool) (k : ℕ) (x : K.Cell) (e : Bool) (b : K.B) :
    (x.cut s k).x e b = if K.dim b < k then x.x e b else if K.dim b = k then x.x s b else 0 :=
  rfl

/-- The values of the composite in direction `k`. -/
theorem comp_x (k : ℕ) (x y : K.Cell) (h : x.cut true k = y.cut false k) (e : Bool) (b : K.B) :
    (x.comp k y h).x e b = if K.dim b < k then x.x e b else
      if K.dim b = k then cond e (y.x true b) (x.x false b) else x.x e b + y.x e b := by
  cases e <;> rfl

/-! ## Dimension -/

/-- Where nothing lies above, source and target half agree. -/
theorem Cell.flat (x : K.Cell) {n : ℕ} (h : ∀ e b, n < K.dim b → x.x e b = 0) {b : K.B}
    (hb : K.dim b = n) : x.x true b = x.x false b :=
  x.halves_eq b fun c hc => h true c (by omega)

theorem cut_eq_self_iff {s : Bool} {n : ℕ} {x : K.Cell} :
    x.cut s n = x ↔ ∀ e b, n < K.dim b → x.x e b = 0 := by
  constructor
  · intro h e b hb
    rw [← h]
    exact Cell.cut_gt x e hb
  · intro h
    refine cell_eq fun e b => ?_
    rcases Nat.lt_trichotomy (K.dim b) n with hb | hb | hb
    · exact Cell.cut_lt x e hb
    · rw [Cell.cut_eq x e hb]
      have hf := x.flat h hb
      cases s <;> cases e
      · rfl
      · exact hf.symm
      · exact hf
      · rfl
    · rw [Cell.cut_gt x e hb, h e b hb]

theorem hasDim_iff_exists {n : ℕ} {x : K.Cell} : K.cat.HasDim n x ↔
    (∀ e b, n < K.dim b → x.x e b = 0) ∧ ∃ e b, K.dim b = n ∧ x.x e b ≠ 0 := by
  constructor
  · rintro ⟨h, h'⟩
    have h₀ : ∀ e b, n < K.dim b → x.x e b = 0 := cut_eq_self_iff.1 h
    refine ⟨h₀, Classical.byContradiction fun no => ?_⟩
    have z (e : Bool) (b : K.B) (hb : K.dim b = n) : x.x e b = 0 :=
      Classical.byContradiction fun hx => no ⟨e, b, hb, hx⟩
    cases n with
    | zero =>
      have a : ∑ b with K.dim b = 0, x.x false b = 0 :=
        Finset.sum_eq_zero fun b hb => z false b (dim_eq_zero_of_mem hb)
      rw [x.aug false] at a
      exact one_ne_zero a
    | succ m =>
      have e₀ : x.cut false m = x := cut_eq_self_iff.2 fun e b hb => by
        rcases Nat.lt_or_ge (m + 1) (K.dim b) with hb' | hb'
        · exact h₀ e b hb'
        · exact z e b (by omega)
      exact h' m (Nat.lt_succ_self m) e₀
  · rintro ⟨h, e, b, hb, hx⟩
    refine ⟨cut_eq_self_iff.2 h, fun m hm h' => hx ?_⟩
    have h'' : x.cut false m = x := h'
    exact cut_eq_self_iff.1 h'' e b (by omega)

/-- The dimension of an arrow is the highest dimension in which it is not zero. -/
theorem hasDim_iff {n : ℕ} {x : K.Cell} : K.cat.HasDim n x ↔
    (∀ e b, n < K.dim b → x.x e b = 0) ∧ ∃ b, K.dim b = n ∧ x.x false b ≠ 0 := by
  rw [hasDim_iff_exists]
  refine and_congr_right fun h => ⟨?_, fun ⟨b, hb, hx⟩ => ⟨false, b, hb, hx⟩⟩
  rintro ⟨e, b, hb, hx⟩
  refine ⟨b, hb, ?_⟩
  cases e
  · exact hx
  · rwa [← x.flat h hb]

/-! ## Atoms by their properties -/

/-- `x` is the atom of the basis element `b` (Steiner, 3.2): zero above `b`, only `b` in the
dimension of `b`, and further down no element lies in both halves. -/
structure IsAtom (x : K.Cell) (b : K.B) : Prop where
  above : ∀ e a, K.dim b < K.dim a → x.x e a = 0
  top : ∀ e a, K.dim a = K.dim b → x.x e a = if a = b then 1 else 0
  disj : ∀ a, K.dim a < K.dim b → x.x false a = 0 ∨ x.x true a = 0

/-- The three properties fix all values. -/
theorem IsAtom.x_eq {x : K.Cell} {b : K.B} (h : IsAtom x b) (e : Bool) (a : K.B) :
    x.x e a = K.atomX b e a := by
  have key (j : ℕ) : ∀ a, K.dim b ≤ K.dim a + j → ∀ e, x.x e a = K.atomX b e a := by
    induction j with
    | zero =>
      intro a ha e
      rcases Nat.lt_or_ge (K.dim b) (K.dim a) with h' | h'
      · rw [h.above e a h', atomX_gt e h']
      · rw [h.top e a (by omega), atomX_top e (by omega)]
    | succ j ih =>
      intro a ha e
      rcases Nat.lt_or_ge (K.dim a) (K.dim b) with h' | h'
      · have a₁ := x.bdz_eq true a
        have a₂ := bdz_atomX b true a
        rw [K.bdz_congr (v := fun c => (K.atomX b true c : ℤ)) fun c hc => by
          rw [ih c (by omega) true], a₂] at a₁
        have a₃ := h.disj a h'
        have a₄ := atomX_disj h'
        cases e <;> omega
      · exact ih a (by omega) e
  exact key (K.dim b) a (by omega) e

/-- If the basis element `b` has an atom in `νK`, then both ends of `b` are one point. -/
theorem IsAtom.unital {x : K.Cell} {b : K.B} (h : IsAtom x b) (e : Bool) :
    ∑ a with K.dim a = 0, (K.half e)^[K.dim b] (Pi.single b 1) a = 1 := by
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (x.aug e)
  rw [h.x_eq e a]
  exact (atomX_low e (by rw [dim_eq_zero_of_mem ha, zero_add])).symm

theorem isAtom_atom (hK : K.Good) (b : K.B) : IsAtom (atom hK b) b where
  above e _ h := atomX_gt e h
  top e _ h := atomX_top e h
  disj _ h := (atomX_disj h).symm

theorem IsAtom.eq_atom {x : K.Cell} {b : K.B} (h : IsAtom x b) (hK : K.Good) : x = atom hK b :=
  cell_eq h.x_eq

theorem IsAtom.hasDim {x : K.Cell} {b : K.B} (h : IsAtom x b) : K.cat.HasDim (K.dim b) x :=
  hasDim_iff.2 ⟨h.above, b, rfl, by rw [h.top false b rfl, ite_eq_left rfl]; exact one_ne_zero⟩

/-! ## A good complex has no identities -/

/-- If an arrow is not zero in dimension `k + 1`, then neither half is zero in dimension `k`. -/
theorem Good.lower (hK : K.Good) (x : K.Cell) {k : ℕ} {e : Bool}
    (h : ∃ b, K.dim b = k + 1 ∧ x.x e b ≠ 0) (s : Bool) : ∃ a, K.dim a = k ∧ x.x s a ≠ 0 := by
  obtain ⟨r, hr⟩ := hK.order
  obtain ⟨b₀, hb₀, hx₀⟩ := h
  let S : Finset K.B := Finset.univ.filter fun b => K.dim b = k + 1 ∧ x.x e b ≠ 0
  have mem {b : K.B} : b ∈ S ↔ K.dim b = k + 1 ∧ x.x e b ≠ 0 := by simp [S]
  have hS : S.Nonempty := ⟨b₀, mem.2 ⟨hb₀, hx₀⟩⟩
  cases s
  · obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image S r hS
    obtain ⟨hbk, hbx⟩ := mem.1 hb
    obtain ⟨a, ha⟩ := hK.pos false b (by omega)
    have hak := K.bd_dim _ _ _ ha
    refine ⟨a, by omega, ?_⟩
    have neg : ∑ c, (x.x e c : ℤ) * K.d c a < ∑ _c : K.B, (0 : ℤ) := by
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
      · by_cases hc : c ∈ S
        · have t : K.bd true c a = 0 := by
            by_contra t
            have h₁ := (hr a c).2 t
            have h₂ := (hr a b).1 ha
            have h₃ := hmin c hc
            omega
          rw [d, t, Nat.cast_zero, zero_sub, mul_neg]
          exact neg_nonpos.2 (by positivity)
        · by_cases hck : K.dim c = k + 1
          · have z : x.x e c = 0 := Classical.byContradiction fun h => hc (mem.2 ⟨hck, h⟩)
            exact le_of_eq (by rw [z, Nat.cast_zero, zero_mul])
          · exact le_of_eq (by rw [d_eq_zero (by omega), mul_zero])
      · have t : K.bd true b a = 0 := (K.bd_disj b a).resolve_left ha
        rw [d, t, Nat.cast_zero, zero_sub, mul_neg]
        exact neg_lt_zero.2 (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hbx))
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha)))
    rw [x.bdry e a, Finset.sum_const_zero] at neg
    omega
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S r hS
    obtain ⟨hbk, hbx⟩ := mem.1 hb
    obtain ⟨a, ha⟩ := hK.pos true b (by omega)
    have hak := K.bd_dim _ _ _ ha
    refine ⟨a, by omega, ?_⟩
    have pos : ∑ _c : K.B, (0 : ℤ) < ∑ c, (x.x e c : ℤ) * K.d c a := by
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
      · by_cases hc : c ∈ S
        · have t : K.bd false c a = 0 := by
            by_contra t
            have h₁ := (hr a c).1 t
            have h₂ := (hr a b).2 ha
            have h₃ := hmax c hc
            omega
          rw [d, t, Nat.cast_zero, sub_zero]
          positivity
        · by_cases hck : K.dim c = k + 1
          · have z : x.x e c = 0 := Classical.byContradiction fun h => hc (mem.2 ⟨hck, h⟩)
            exact le_of_eq (by rw [z, Nat.cast_zero, zero_mul])
          · exact le_of_eq (by rw [d_eq_zero (by omega), mul_zero])
      · have t : K.bd false b a = 0 := (K.bd_disj b a).resolve_right ha
        rw [d, t, Nat.cast_zero, sub_zero]
        exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hbx))
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha))
    rw [x.bdry e a, Finset.sum_const_zero] at pos
    omega

/-- Below its dimension an arrow is nowhere zero. -/
theorem Good.descend (hK : K.Good) (x : K.Cell) (m : ℕ) :
    ∀ e : Bool, (∃ b, K.dim b = m ∧ x.x e b ≠ 0) → ∀ n < m, ∀ s, ∃ b, K.dim b = n ∧
      x.x s b ≠ 0 := by
  induction m with
  | zero => exact fun _ _ n hn => absurd hn (Nat.not_lt_zero n)
  | succ m ih =>
    intro e h n hn s
    rcases Nat.lt_or_ge n m with h' | h'
    · exact ih false (hK.lower x h false) n h' s
    · obtain rfl : n = m := by omega
      exact hK.lower x h s

theorem Good.cut_dim (hK : K.Good) {s : Bool} {n m : ℕ} {x : K.Cell} (h : K.cat.HasDim m x)
    (hn : n < m) : K.cat.HasDim n (x.cut s n) := by
  obtain ⟨_, h₁⟩ := hasDim_iff.1 h
  obtain ⟨b, hb, hx⟩ := hK.descend x m false h₁ n hn s
  refine hasDim_iff.2 ⟨fun e a ha => Cell.cut_gt x e ha, b, hb, ?_⟩
  rwa [Cell.cut_eq x false hb]

/-- The dimension of a composite is the larger of the two dimensions. (True for every complex.) -/
theorem comp_dim {k n m : ℕ} {x y : K.Cell} (h : x.cut true k = y.cut false k)
    (hx : K.cat.HasDim n x) (hy : K.cat.HasDim m y) : K.cat.HasDim (max n m) (x.comp k y h) := by
  obtain ⟨hx₀, b, hb, hxb⟩ := hasDim_iff.1 hx
  obtain ⟨hy₀, c, hc, hyc⟩ := hasDim_iff.1 hy
  refine hasDim_iff_exists.2 ⟨fun e a ha => ?_, ?_⟩
  · have a₁ := hx₀ e a (by omega)
    have a₂ := hy₀ e a (by omega)
    have a₃ := hx₀ false a (by omega)
    have a₄ := hy₀ true a (by omega)
    cases e <;> simp only [comp_x, Bool.cond_true, Bool.cond_false] <;> split_ifs <;> omega
  · rcases Nat.le_total n m with hnm | hnm
    · refine ⟨true, c, by omega, ?_⟩
      have g := Cell.glue_iff.1 h c
      have f := y.flat hy₀ hc
      simp only [comp_x, Bool.cond_true]
      split_ifs <;> omega
    · refine ⟨false, b, by omega, ?_⟩
      simp only [comp_x, Bool.cond_false]
      split_ifs <;> omega

theorem nonUnital (hK : K.Good) : K.cat.NonUnital where
  src_dim _ _ _ h hn := hK.cut_dim h hn
  tgt_dim _ _ _ h hn := hK.cut_dim h hn
  comp_dim _ _ _ _ _ h hx hy := comp_dim h hx hy

/-- The category of a good complex. It has no identities. Its arrows are all of Steiner's `νK`, none
is taken out: in the definition with one sort an identity is the arrow itself, and only the way to
read the set changes (S. Henry, arXiv:1711.00744, after A.5). -/
def nu (K : DirCx) (hK : K.Good) : NUCat.{0} := ⟨K.Cell, K.cat, nonUnital hK⟩

end DirCx

end HenryConjecture641.Lib
