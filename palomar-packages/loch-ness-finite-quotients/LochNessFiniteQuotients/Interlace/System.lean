/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Interlace.Frame
public import LochNessFiniteQuotients.Projection.Weak

/-!
# The projection system of a family of simple closed curves

`F` is a group with a faithful map to the integral matrices of determinant one, up to sign
(`IsRep`). `Cr x y` says that the axes of `x` and `y` cross.

A `Family` is a set `W` of closed curves on the surface: each `w : W` is a class `rep w` of elements
of `F`, closed under conjugation, and any two elements of a class are conjugate up to inversion.
Different curves have disjoint classes. No two elements of one class cross (the curve is simple),
and any two different classes contain elements that cross. The group `G` acts on `W` by
automorphisms of `F` that keep crossing.

`Family.weakSystem`: the largest twist number of representatives, plus one, is a projection system
in the sense of `Twist.WeakSystem`, with the constant 5.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.Interlace

open Matrix

/-! ### Three integers in a row -/

theorem exists_three {a b : ℝ} (h : 3 ≤ (between a b).ncard) :
    ∃ i : ℤ, i - 1 ∈ between a b ∧ i ∈ between a b ∧ i + 1 ∈ between a b := by
  have key : ∀ {x y : ℝ}, x ≤ y → 3 ≤ (between x y).ncard →
      ∃ i : ℤ, i - 1 ∈ between x y ∧ i ∈ between x y ∧ i + 1 ∈ between x y := by
    intro x y hxy h1
    rw [ncard_between_of_le hxy] at h1
    refine ⟨⌊x⌋ + 2, ?_⟩
    rw [between_eq hxy, Finset.coe_Ioo]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rcases le_total a b with h1 | h1
  · exact key h1 h
  · rw [between_comm] at h ⊢
    exact key h1 h

/-! ### Matrices up to sign -/

/-- Equal up to sign. -/
def Same (A B : SpecialLinearGroup (Fin 2) ℝ) : Prop := B.1 = A.1 ∨ B.1 = -A.1

theorem Same.refl (A : SpecialLinearGroup (Fin 2) ℝ) : Same A A := Or.inl rfl

theorem Same.symm {A B : SpecialLinearGroup (Fin 2) ℝ} (h : Same A B) : Same B A := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem Same.trans {A B C : SpecialLinearGroup (Fin 2) ℝ} (h : Same A B) (h' : Same B C) :
    Same A C := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h'.trans h)
  · exact Or.inr (by rw [h', h])
  · exact Or.inr (h'.trans h)
  · exact Or.inl (by rw [h', h, neg_neg])

theorem Same.mul {A B A' B' : SpecialLinearGroup (Fin 2) ℝ} (h : Same A A') (h' : Same B B') :
    Same (A * B) (A' * B') := by
  have e : (A' * B').1 = A'.1 * B'.1 := rfl
  have e' : (A * B).1 = A.1 * B.1 := rfl
  unfold Same
  rw [e, e']
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h']
  · exact Or.inl rfl
  · exact Or.inr (Matrix.mul_neg _ _)
  · exact Or.inr (Matrix.neg_mul _ _)
  · exact Or.inl (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg])

/-- Left factors cancel. -/
theorem Same.cancel {A B C : SpecialLinearGroup (Fin 2) ℝ} (h : Same (A * B) (A * C)) :
    Same B C := by
  have h1 := (Same.refl A⁻¹).mul h
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h1

theorem comDet_neg_left (A B : Matrix (Fin 2) (Fin 2) ℝ) : comDet (-A) B = comDet A B := by
  rw [comDet_eq, comDet_eq]
  simp only [Matrix.neg_apply]
  ring

theorem Same.cross {A B A' B' : SpecialLinearGroup (Fin 2) ℝ} (h : Same A A') (h' : Same B B') :
    Cross A' B' ↔ Cross A B := by
  unfold Cross
  have e : comDet A'.1 B'.1 = comDet A.1 B.1 := by
    rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h']
    · rw [comDet_comm, comDet_neg_left, comDet_comm]
    · rw [comDet_neg_left]
    · rw [comDet_neg_left, comDet_comm, comDet_neg_left, comDet_comm]
  rw [e]

theorem Same.tr_sq {A B : SpecialLinearGroup (Fin 2) ℝ} (h : Same A B) : tr B ^ 2 = tr A ^ 2 := by
  unfold tr
  rcases h with h | h <;> rw [h]
  simp only [Matrix.neg_apply]
  ring

theorem comDet_inv_left (A B : SpecialLinearGroup (Fin 2) ℝ) :
    comDet (A⁻¹).1 B.1 = comDet A.1 B.1 := by
  have e0 : (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
    rw [← Matrix.adjugate_fin_two]
    exact Matrix.SpecialLinearGroup.coe_inv A
  have i00 : (A⁻¹).1 0 0 = A.1 1 1 := by rw [e0]; rfl
  have i01 : (A⁻¹).1 0 1 = -A.1 0 1 := by rw [e0]; rfl
  have i10 : (A⁻¹).1 1 0 = -A.1 1 0 := by rw [e0]; rfl
  have i11 : (A⁻¹).1 1 1 = A.1 0 0 := by rw [e0]; rfl
  rw [comDet_eq, comDet_eq, i00, i01, i10, i11]
  ring

theorem tr_inv (A : SpecialLinearGroup (Fin 2) ℝ) : tr A⁻¹ = tr A := by
  have e0 : (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
    rw [← Matrix.adjugate_fin_two]
    exact Matrix.SpecialLinearGroup.coe_inv A
  have i00 : (A⁻¹).1 0 0 = A.1 1 1 := by rw [e0]; rfl
  have i11 : (A⁻¹).1 1 1 = A.1 0 0 := by rw [e0]; rfl
  unfold tr
  rw [i00, i11, add_comm]

/-! ### A group of matrices up to sign -/

/-- A faithful map to integral matrices up to sign. -/
structure IsRep {F : Type*} [Group F] (M : F → SpecialLinearGroup (Fin 2) ℤ) : Prop where
  mul : ∀ g h, Same (toReal (M g) * toReal (M h)) (toReal (M (g * h)))
  inj : ∀ g h, Same (toReal (M g)) (toReal (M h)) → g = h

section Rep

variable {F : Type*} [Group F] {M : F → SpecialLinearGroup (Fin 2) ℤ}

/-- The axes of `x` and `y` cross. -/
def Cr (M : F → SpecialLinearGroup (Fin 2) ℤ) (x y : F) : Prop :=
  Cross (toReal (M x)) (toReal (M y))

/-- The number of integers `i` for which the translate of `z` by `x ^ i` crosses `w`. It is `0` if
there are infinitely many. -/
def tw (M : F → SpecialLinearGroup (Fin 2) ℤ) (x z w : F) : ℕ :=
  {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) w}.ncard

omit [Group F] in
theorem Cr.symm {x y : F} (h : Cr M x y) : Cr M y x := cross_comm.1 h

namespace IsRep

variable (hM : IsRep M)
include hM

theorem one : Same 1 (toReal (M 1)) := by
  have h := hM.mul 1 1
  rw [mul_one] at h
  have h1 : Same (toReal (M 1) * toReal (M 1)) (toReal (M 1) * 1) := by rwa [mul_one]
  exact h1.cancel.symm

theorem inv (x : F) : Same (toReal (M x))⁻¹ (toReal (M x⁻¹)) := by
  have h := hM.mul x x⁻¹
  rw [mul_inv_cancel] at h
  refine Same.cancel (A := toReal (M x)) ?_
  rw [mul_inv_cancel]
  exact hM.one.trans h.symm

theorem pow (x : F) (n : ℕ) : Same (toReal (M x) ^ n) (toReal (M (x ^ n))) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hM.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ih.mul (Same.refl _)).trans (hM.mul _ _)

theorem zpow (x : F) (i : ℤ) : Same (toReal (M x) ^ i) (toReal (M (x ^ i))) := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]
    exact hM.pow x n
  · rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    have h := hM.inv (x ^ n)
    refine Same.trans ?_ h
    have h1 := hM.pow x n
    refine Same.cancel (A := toReal (M x) ^ n) ?_
    rw [mul_inv_cancel]
    have h2 := h1.symm.mul (Same.refl (toReal (M (x ^ n)))⁻¹)
    rw [mul_inv_cancel] at h2
    exact h2

theorem conj (g x : F) :
    Same (MulAut.conj (toReal (M g)) (toReal (M x))) (toReal (M (g * x * g⁻¹))) := by
  rw [MulAut.conj_apply]
  exact (((hM.mul g x).mul (hM.inv g))).trans (hM.mul _ _)

theorem cr_conj (g : F) {x y : F} : Cr M (g * x * g⁻¹) (g * y * g⁻¹) ↔ Cr M x y :=
  ((hM.conj g x).cross (hM.conj g y)).trans (cross_conj _)

theorem cr_inv_left {x y : F} : Cr M x⁻¹ y ↔ Cr M x y := by
  refine ((hM.inv x).cross (Same.refl _)).trans ?_
  unfold Cross
  rw [comDet_inv_left]
  exact Iff.rfl

theorem cr_inv_right {x y : F} : Cr M x y⁻¹ ↔ Cr M x y :=
  ⟨fun h => (hM.cr_inv_left.1 h.symm).symm, fun h => (hM.cr_inv_left.2 h.symm).symm⟩

theorem tr_conj (g x : F) : tr (toReal (M (g * x * g⁻¹))) ^ 2 = tr (toReal (M x)) ^ 2 := by
  rw [(hM.conj g x).tr_sq, Interlace.tr_conj]

theorem tr_inv (x : F) : tr (toReal (M x⁻¹)) ^ 2 = tr (toReal (M x)) ^ 2 := by
  rw [(hM.inv x).tr_sq, Interlace.tr_inv]

/-- The matrix of a translate, up to sign. -/
theorem translate (x z : F) (i : ℤ) :
    Same (toReal (M x) ^ i * toReal (M z) * (toReal (M x) ^ i)⁻¹)
      (toReal (M (x ^ i * z * (x ^ i)⁻¹))) := by
  have h1 := hM.zpow x i
  have h2 : Same (toReal (M x) ^ i)⁻¹ (toReal (M (x ^ i)))⁻¹ := by
    refine Same.cancel (A := toReal (M x) ^ i) ?_
    rw [mul_inv_cancel]
    have h3 := h1.symm.mul (Same.refl (toReal (M (x ^ i)))⁻¹)
    rwa [mul_inv_cancel] at h3
  refine ((h1.mul (Same.refl (toReal (M z)))).mul h2).trans ?_
  have h4 := hM.conj (x ^ i) z
  rwa [MulAut.conj_apply] at h4

theorem cr_translate (x z w : F) (i : ℤ) : Cr M (x ^ i * z * (x ^ i)⁻¹) w ↔
    Cross (toReal (M x) ^ i * toReal (M z) * (toReal (M x) ^ i)⁻¹) (toReal (M w)) :=
  (hM.translate x z i).cross (Same.refl _)

theorem tw_eq (x z w : F) : tw M x z w = twistNo (toReal (M x)) (toReal (M z)) (toReal (M w)) := by
  unfold tw twistNo
  congr 1
  ext i
  exact hM.cr_translate x z w i

theorem tw_triangle {x z v w : F} (hz : Cr M x z) (hv : Cr M x v) (hw : Cr M x w) :
    tw M x z w ≤ tw M x z v + tw M x v w + 1 := by
  obtain ⟨C⟩ := coords_of_cross hz
  rw [hM.tw_eq, hM.tw_eq, hM.tw_eq]
  exact C.twistNo_triangle hz hv hw

theorem tw_comm {x z w : F} (hz : Cr M x z) (hw : Cr M x w) : tw M x z w = tw M x w z := by
  obtain ⟨C⟩ := coords_of_cross hz
  rw [hM.tw_eq, hM.tw_eq]
  exact C.twistNo_comm hz hw

theorem tw_conj (g x z w : F) : tw M (g * x * g⁻¹) (g * z * g⁻¹) (g * w * g⁻¹) = tw M x z w := by
  unfold tw
  congr 1
  ext i
  have e : (g * x * g⁻¹) ^ i * (g * z * g⁻¹) * ((g * x * g⁻¹) ^ i)⁻¹ =
      g * (x ^ i * z * (x ^ i)⁻¹) * g⁻¹ := by
    rw [conj_zpow]
    group
  change Cr M ((g * x * g⁻¹) ^ i * (g * z * g⁻¹) * ((g * x * g⁻¹) ^ i)⁻¹) (g * w * g⁻¹) ↔ _
  rw [e]
  exact hM.cr_conj g

omit hM in
theorem tw_inv (x z w : F) : tw M x⁻¹ z w = tw M x z w := by
  unfold tw
  have e : {i : ℤ | Cr M (x⁻¹ ^ i * z * (x⁻¹ ^ i)⁻¹) w} =
      (Equiv.neg ℤ) '' {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) w} := by
    ext i
    constructor
    · intro h
      refine ⟨-i, ?_, neg_neg i⟩
      change Cr M (x ^ (-i) * z * (x ^ (-i))⁻¹) w
      rw [← _root_.inv_zpow']
      exact h
    · rintro ⟨j, h, rfl⟩
      change Cr M (x⁻¹ ^ (-j) * z * (x⁻¹ ^ (-j))⁻¹) w
      rw [_root_.inv_zpow', neg_neg]
      exact h
  rw [e]
  exact Set.ncard_image_of_injective _ (Equiv.neg ℤ).injective

theorem tw_inv_right (x z w : F) : tw M x z w⁻¹ = tw M x z w := by
  unfold tw
  congr 1
  ext i
  exact hM.cr_inv_right

omit hM in
/-- Shifting `z` by a power of `x` shifts the set that is counted. -/
theorem tw_shift (x z w : F) (j : ℤ) : tw M x (x ^ j * z * (x ^ j)⁻¹) w = tw M x z w := by
  unfold tw
  have e : {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) w} =
      (Equiv.addRight j) '' {i : ℤ | Cr M (x ^ i * (x ^ j * z * (x ^ j)⁻¹) * (x ^ i)⁻¹) w} := by
    have k : ∀ i : ℤ, x ^ i * (x ^ j * z * (x ^ j)⁻¹) * (x ^ i)⁻¹ =
        x ^ (i + j) * z * (x ^ (i + j))⁻¹ := by
      intro i
      rw [_root_.zpow_add]
      group
    ext i
    constructor
    · intro h
      refine ⟨i - j, ?_, sub_add_cancel i j⟩
      change Cr M (x ^ (i - j) * (x ^ j * z * (x ^ j)⁻¹) * (x ^ (i - j))⁻¹) w
      rw [k, sub_add_cancel]
      exact h
    · rintro ⟨n, h, rfl⟩
      change Cr M (x ^ n * (x ^ j * z * (x ^ j)⁻¹) * (x ^ n)⁻¹) w at h
      rw [k] at h
      exact h
  rw [e]
  exact (Set.ncard_image_of_injective _ (Equiv.addRight j).injective).symm

/-- Three translates in a row that cross `w`. -/
theorem exists_three {x z w : F} (hz : Cr M x z) (hw : Cr M x w) (h : 3 ≤ tw M x z w) :
    ∃ i : ℤ, Cr M (x ^ (i - 1) * z * (x ^ (i - 1))⁻¹) w ∧ Cr M (x ^ i * z * (x ^ i)⁻¹) w ∧
      Cr M (x ^ (i + 1) * z * (x ^ (i + 1))⁻¹) w := by
  obtain ⟨C⟩ := coords_of_cross hz
  rw [hM.tw_eq, C.twistNo_eq hz hw] at h
  obtain ⟨i, h1, h2, h3⟩ := Interlace.exists_three h
  exact ⟨i, (hM.cr_translate x z w _).2 ((C.cross_iff hz hw _).2 h1),
    (hM.cr_translate x z w _).2 ((C.cross_iff hz hw _).2 h2),
    (hM.cr_translate x z w _).2 ((C.cross_iff hz hw _).2 h3)⟩

/-- Up to conjugation by powers of `v` only finitely many elements of bounded trace cross `v`. -/
theorem finite_crossing (v : F) (T : ℝ) : ∃ S : Set F, S.Finite ∧
    ∀ x, Cr M v x → tr (toReal (M x)) ^ 2 ≤ T → ∃ i : ℤ, v ^ i * x * (v ^ i)⁻¹ ∈ S := by
  by_cases h : ∃ x, Cr M v x
  · obtain ⟨x₀, h0⟩ := h
    have h1 : 4 < tr (toReal (M v)) ^ 2 := Cross.four_lt h0
    obtain ⟨R, hR⟩ := bounded (lower_ne_zero h1) h1 T
    have hinj : Function.Injective M := fun x y e => hM.inj x y (by rw [e]; exact Same.refl _)
    refine ⟨M ⁻¹' {X | ∀ a b, |(toReal X).1 a b| ≤ R},
      (finite_bounded R).preimage hinj.injOn, fun x hx hT => ?_⟩
    obtain ⟨i, hi⟩ := hR _ hx hT
    suffices h7 : ∀ a b, |(toReal (M (v ^ i * x * (v ^ i)⁻¹))).1 a b| ≤ R from ⟨i, h7⟩
    intro a b
    have h5 := hM.translate v x i
    have h6 := hi a b
    rcases h5 with h5 | h5
    · rw [h5]
      exact h6
    · rw [h5, Matrix.neg_apply, abs_neg]
      exact h6
  · exact ⟨∅, Set.finite_empty, fun x hx _ => absurd ⟨x, hx⟩ h⟩

end IsRep

end Rep

/-! ### Families of curves -/

/-- A family of simple closed curves of which any two cross. -/
structure Family (F G W : Type*) [Group F] [Group G] [MulAction G W]
    (M : F → SpecialLinearGroup (Fin 2) ℤ) where
  /-- the elements that belong to a curve -/
  rep : W → Set F
  nonempty : ∀ w, (rep w).Nonempty
  conj_mem : ∀ {w x} (g : F), x ∈ rep w → g * x * g⁻¹ ∈ rep w
  conj_eq : ∀ {w x y}, x ∈ rep w → y ∈ rep w → ∃ g : F, y = g * x * g⁻¹ ∨ y = g * x⁻¹ * g⁻¹
  eq_of_mem : ∀ {w w' x}, x ∈ rep w → x ∈ rep w' → w = w'
  simple : ∀ {w x y}, x ∈ rep w → y ∈ rep w → ¬ Cr M x y
  cross : ∀ {w w'}, w ≠ w' → ∃ x ∈ rep w, ∃ y ∈ rep w', Cr M x y
  act : ∀ g : G, ∃ ψ : F ≃* F, (∀ w, ∀ x ∈ rep w, ψ x ∈ rep (g • w)) ∧
    ∀ w w', ∀ x ∈ rep w, ∀ y ∈ rep w', (Cr M (ψ x) (ψ y) ↔ Cr M x y)

namespace Family

variable {F G W : Type*} [Group F] [Group G] [MulAction G W]
  {M : F → SpecialLinearGroup (Fin 2) ℤ} (Φ : Family F G W M)

/-- The twist numbers of all representatives, plus one. -/
def values (X Z V : W) : Set ℕ :=
  {n | ∃ x ∈ Φ.rep X, ∃ z ∈ Φ.rep Z, ∃ v ∈ Φ.rep V, Cr M x z ∧ Cr M x v ∧ n = tw M x z v + 1}

/-- The distance of the projections of `Z` and `V` to `X`. -/
def dist (X Z V : W) : ℕ := sSup (Φ.values X Z V)

variable (hM : IsRep M)
include hM

/-- One may choose the representative of `X`. -/
theorem exists_same {X Z V : W} {x x' z v : F} (hx : x ∈ Φ.rep X) (hx' : x' ∈ Φ.rep X)
    (hz : z ∈ Φ.rep Z) (hv : v ∈ Φ.rep V) (h1 : Cr M x' z) (h2 : Cr M x' v) :
    ∃ z' ∈ Φ.rep Z, ∃ v' ∈ Φ.rep V, Cr M x z' ∧ Cr M x v' ∧ tw M x z' v' = tw M x' z v := by
  obtain ⟨g, hg⟩ := Φ.conj_eq hx hx'
  have k : ∀ y : F, y = g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ := fun y => by group
  have hz' := Φ.conj_mem g⁻¹ hz
  have hv' := Φ.conj_mem g⁻¹ hv
  generalize hze : g⁻¹ * z * g⁻¹⁻¹ = z' at hz'
  generalize hve : g⁻¹ * v * g⁻¹⁻¹ = v' at hv'
  have ez : z = g * z' * g⁻¹ := by rw [← hze]; exact k z
  have ev : v = g * v' * g⁻¹ := by rw [← hve]; exact k v
  refine ⟨z', hz', v', hv', ?_⟩
  rw [ez] at h1
  rw [ev] at h2
  rw [ez, ev]
  rcases hg with hg | hg
  · rw [hg] at h1 h2 ⊢
    exact ⟨(hM.cr_conj g).1 h1, (hM.cr_conj g).1 h2, (hM.tw_conj g _ _ _).symm⟩
  · rw [hg] at h1 h2 ⊢
    refine ⟨hM.cr_inv_left.1 ((hM.cr_conj g).1 h1), hM.cr_inv_left.1 ((hM.cr_conj g).1 h2), ?_⟩
    rw [hM.tw_conj, IsRep.tw_inv]

omit hM in
/-- Two representatives of the same curve have twist number zero. -/
theorem tw_self {Z : W} {x z z' : F} (hz : z ∈ Φ.rep Z) (hz' : z' ∈ Φ.rep Z) :
    tw M x z z' = 0 := by
  have e : {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) z'} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i h => Φ.simple (Φ.conj_mem (x ^ i) hz) hz' h
  unfold tw
  rw [e, Set.ncard_empty]

/-- The twist number depends on the representatives only up to 2. -/
theorem tw_le_add_two {X Z V : W} {x x' z z' v v' : F} (hx : x ∈ Φ.rep X) (hx' : x' ∈ Φ.rep X)
    (hz : z ∈ Φ.rep Z) (hz' : z' ∈ Φ.rep Z) (hv : v ∈ Φ.rep V) (hv' : v' ∈ Φ.rep V)
    (h1 : Cr M x z) (h2 : Cr M x v) (h1' : Cr M x' z') (h2' : Cr M x' v') :
    tw M x' z' v' ≤ tw M x z v + 2 := by
  obtain ⟨z₁, hz₁, v₁, hv₁, h3, h4, h5⟩ := Φ.exists_same hM hx hx' hz' hv' h1' h2'
  rw [← h5]
  have h6 := hM.tw_triangle h3 h1 h4
  have h7 := hM.tw_triangle h1 h2 h4
  rw [Φ.tw_self hz₁ hz] at h6
  rw [Φ.tw_self hv hv₁] at h7
  omega

theorem dist_le {X Z V : W} {x z v : F} (hx : x ∈ Φ.rep X) (hz : z ∈ Φ.rep Z) (hv : v ∈ Φ.rep V)
    (h1 : Cr M x z) (h2 : Cr M x v) : Φ.dist X Z V ≤ tw M x z v + 3 := by
  refine csSup_le' ?_
  rintro n ⟨x', hx', z', hz', v', hv', h3, h4, rfl⟩
  have h5 := Φ.tw_le_add_two hM hx hx' hz hz' hv hv' h1 h2 h3 h4
  omega

theorem bddAbove (X Z V : W) : BddAbove (Φ.values X Z V) := by
  by_cases h : (Φ.values X Z V).Nonempty
  · obtain ⟨_, x, hx, z, hz, v, hv, h1, h2, _⟩ := h
    refine ⟨tw M x z v + 3, ?_⟩
    rintro n ⟨x', hx', z', hz', v', hv', h3, h4, rfl⟩
    have h5 := Φ.tw_le_add_two hM hx hx' hz hz' hv hv' h1 h2 h3 h4
    omega
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact bddAbove_empty

theorem le_dist {X Z V : W} {x z v : F} (hx : x ∈ Φ.rep X) (hz : z ∈ Φ.rep Z) (hv : v ∈ Φ.rep V)
    (h1 : Cr M x z) (h2 : Cr M x v) : tw M x z v + 1 ≤ Φ.dist X Z V :=
  le_csSup (Φ.bddAbove hM X Z V) ⟨x, hx, z, hz, v, hv, h1, h2, rfl⟩

omit hM in
theorem exists_of_lt {X Z V : W} {n : ℕ} (h : n < Φ.dist X Z V) : ∃ x ∈ Φ.rep X, ∃ z ∈ Φ.rep Z,
    ∃ v ∈ Φ.rep V, Cr M x z ∧ Cr M x v ∧ n ≤ tw M x z v := by
  obtain ⟨m, ⟨x, hx, z, hz, v, hv, h1, h2, e⟩, h3⟩ := exists_lt_of_lt_csSup' h
  exact ⟨x, hx, z, hz, v, hv, h1, h2, by omega⟩

/-- Every representative of `X` is crossed by one of `V`, if `V ≠ X`. -/
theorem exists_crossing {X V : W} (h : V ≠ X) {x : F} (hx : x ∈ Φ.rep X) :
    ∃ v ∈ Φ.rep V, Cr M x v := by
  obtain ⟨v, hv, x', hx', h1⟩ := Φ.cross h
  obtain ⟨v', hv', _, _, h2, _⟩ := Φ.exists_same hM hx hx' hv hv h1.symm h1.symm
  exact ⟨v', hv', h2⟩

theorem dist_comm (X Z V : W) : Φ.dist X Z V = Φ.dist X V Z := by
  have key : ∀ Z V : W, Φ.values X Z V ⊆ Φ.values X V Z := by
    rintro Z V n ⟨x, hx, z, hz, v, hv, h1, h2, rfl⟩
    exact ⟨x, hx, v, hv, z, hz, h2, h1, by rw [hM.tw_comm h1 h2]⟩
  exact congrArg sSup (Set.Subset.antisymm (key Z V) (key V Z))

theorem dist_triangle {X Z V Y : W} (hV : V ≠ X) :
    Φ.dist X Z Y ≤ Φ.dist X Z V + Φ.dist X V Y := by
  refine csSup_le' ?_
  rintro n ⟨x, hx, z, hz, y, hy, h1, h2, rfl⟩
  obtain ⟨v, hv, h3⟩ := Φ.exists_crossing hM hV hx
  have h4 := hM.tw_triangle h1 h3 h2
  have h5 := Φ.le_dist hM hx hz hv h1 h3
  have h6 := Φ.le_dist hM hx hv hy h3 h2
  omega

omit hM in
theorem translate_eq (a b : F) (i : ℤ) :
    a * (a ^ i * b * (a ^ i)⁻¹) * a⁻¹ = a ^ (i + 1) * b * (a ^ (i + 1))⁻¹ ∧
      a⁻¹ * (a ^ i * b * (a ^ i)⁻¹) * a = a ^ (i - 1) * b * (a ^ (i - 1))⁻¹ := by
  constructor <;> group

/-- The inequality of Behrstock. -/
theorem dist_behrstock {X Y Z : W} (h : 5 < Φ.dist X Y Z) : Φ.dist Y X Z ≤ 5 := by
  obtain ⟨a, ha, b, hb, e, he, h1, h2, h3⟩ := Φ.exists_of_lt h
  obtain ⟨i, k1, k2, k3⟩ := hM.exists_three h1 h2 (by omega)
  have hb' := Φ.conj_mem (a ^ i) hb
  have hab : Cr M (a ^ i * b * (a ^ i)⁻¹) a := by
    have h4 : a = a ^ i * a * (a ^ i)⁻¹ := by group
    have h5 := (hM.cr_conj (a ^ i)).2 h1.symm
    rwa [← h4] at h5
  obtain ⟨t1, t2⟩ := translate_eq a b i
  rw [← t1] at k3
  rw [← t2] at k1
  generalize a ^ i * b * (a ^ i)⁻¹ = b' at hb' hab k1 k2 k3
  have ha' : a⁻¹ * b' * a = a⁻¹ * b' * a⁻¹⁻¹ := by rw [inv_inv]
  have m1 : a * b' * a⁻¹ ∈ Φ.rep Y := Φ.conj_mem a hb'
  have m2 : a⁻¹ * b' * a ∈ Φ.rep Y := by
    rw [ha']
    exact Φ.conj_mem a⁻¹ hb'
  obtain ⟨C⟩ := coords_of_cross k2
  -- the matrices of the translates, up to sign
  have s1 := hM.conj a b'
  have n1 := Φ.simple (Φ.conj_mem b' m1) m1
  have n2 := Φ.simple (Φ.conj_mem b' m2) m2
  have s3 : Same ((toReal (M a))⁻¹ * toReal (M b') * toReal (M a)) (toReal (M (a⁻¹ * b' * a))) := by
    have h4 := (((hM.inv a).mul (Same.refl (toReal (M b')))).mul (Same.refl (toReal (M a))))
    exact (h4.trans ((hM.mul a⁻¹ b').mul (Same.refl _))).trans (hM.mul _ _)
  rw [MulAut.conj_apply] at s1
  have r1 := hM.conj b' (a * b' * a⁻¹)
  have r2 := hM.conj b' (a⁻¹ * b' * a)
  rw [MulAut.conj_apply] at r1 r2
  have r1' := (((Same.refl (toReal (M b'))).mul s1).mul (Same.refl (toReal (M b'))⁻¹)).trans r1
  have r2' := (((Same.refl (toReal (M b'))).mul s3).mul (Same.refl (toReal (M b'))⁻¹)).trans r2
  have h4 := C.twistNo_le_one (W := toReal (M a)) k2 hab ((s1.cross (Same.refl _)).1 k3)
    ((s3.cross (Same.refl _)).1 k1) (fun h => n1 ((r1'.cross s1).2 h))
    (fun h => n2 ((r2'.cross s3).2 h))
  rw [← hM.tw_eq, hM.tw_comm k2 hab] at h4
  exact (Φ.dist_le hM hb' ha he hab k2).trans (by omega)

/-- Only finitely many curves see `X` and `Z` far from each other. -/
theorem finite_far (X Z : W) : {V | V ≠ X ∧ V ≠ Z ∧ 5 < Φ.dist V X Z}.Finite := by
  obtain ⟨x₀, hx₀⟩ := Φ.nonempty X
  obtain ⟨z₀, hz₀⟩ := Φ.nonempty Z
  obtain ⟨S₀, f0, hS₀⟩ := hM.finite_crossing z₀ (tr (toReal (M x₀)) ^ 2)
  obtain ⟨S₂, f2, hS₂⟩ := hM.finite_crossing z₀ (tr (toReal (M z₀)) ^ 2)
  have h1 : ∀ b : F, ∃ S : Set F, S.Finite ∧ ∀ x, Cr M b x →
      tr (toReal (M x)) ^ 2 ≤ tr (toReal (M b)) ^ 2 → ∃ i : ℤ, b ^ i * x * (b ^ i)⁻¹ ∈ S :=
    fun b => hM.finite_crossing b _
  choose S₁ f1 hS₁ using h1
  have hfin : ((⋃ b ∈ S₀, S₁ b) ∪ S₂).Finite := (f0.biUnion fun b _ => f1 b).union f2
  have hsub : ∀ u : F, {V | u ∈ Φ.rep V}.Subsingleton := fun u V hV V' hV' => Φ.eq_of_mem hV hV'
  refine (hfin.biUnion fun u _ => (hsub u).finite).subset ?_
  rintro V ⟨_, _, h⟩
  obtain ⟨a, ha, b, hb, e, he, h1, h2, h3⟩ := Φ.exists_of_lt h
  -- first make the representative of `Z` equal to `z₀`
  obtain ⟨a₁, ha₁, b₁, hb₁, c1, c2, c3⟩ : ∃ a₁ ∈ Φ.rep V, ∃ b₁ ∈ Φ.rep X, Cr M a₁ b₁ ∧
      Cr M a₁ z₀ ∧ 5 ≤ tw M a₁ b₁ z₀ := by
    obtain ⟨g, hg⟩ := Φ.conj_eq hz₀ he
    have k : ∀ y : F, y = g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ := fun y => by group
    refine ⟨_, Φ.conj_mem g⁻¹ ha, _, Φ.conj_mem g⁻¹ hb, ?_⟩
    rw [k a, k b] at h1
    have h1' := (hM.cr_conj g).1 h1
    rcases hg with hg | hg
    · rw [k a, hg] at h2
      rw [k a, k b, hg, hM.tw_conj] at h3
      exact ⟨h1', (hM.cr_conj g).1 h2, h3⟩
    · rw [k a, hg] at h2
      rw [k a, k b, hg, hM.tw_conj, hM.tw_inv_right] at h3
      exact ⟨h1', hM.cr_inv_right.1 ((hM.cr_conj g).1 h2), h3⟩
  -- then move the representative of `X` until it crosses `z₀`
  obtain ⟨i, _, k2, _⟩ := hM.exists_three c1 c2 (by omega)
  have hb₂ := Φ.conj_mem (a₁ ^ i) hb₁
  have c4 : Cr M a₁ (a₁ ^ i * b₁ * (a₁ ^ i)⁻¹) := by
    have h4 : a₁ = a₁ ^ i * a₁ * (a₁ ^ i)⁻¹ := by group
    have h5 := (hM.cr_conj (a₁ ^ i)).2 c1
    rwa [← h4] at h5
  rw [← IsRep.tw_shift a₁ b₁ z₀ i] at c3
  generalize a₁ ^ i * b₁ * (a₁ ^ i)⁻¹ = b₂ at hb₂ c4 k2 c3
  -- then move it into the finite set by a power of `z₀`
  have ht : tr (toReal (M b₂)) ^ 2 = tr (toReal (M x₀)) ^ 2 := by
    obtain ⟨g, hg | hg⟩ := Φ.conj_eq hx₀ hb₂
    · rw [hg, hM.tr_conj]
    · rw [hg, hM.tr_conj, hM.tr_inv]
  obtain ⟨j, hj⟩ := hS₀ b₂ k2.symm ht.le
  have ha₃ := Φ.conj_mem (z₀ ^ j) ha₁
  have e0 : z₀ ^ j * z₀ * (z₀ ^ j)⁻¹ = z₀ := by group
  have d1 := (hM.cr_conj (z₀ ^ j)).2 c4
  have d2 := (hM.cr_conj (z₀ ^ j)).2 c2
  rw [← hM.tw_conj (z₀ ^ j), e0] at c3
  rw [e0] at d2
  generalize z₀ ^ j * b₂ * (z₀ ^ j)⁻¹ = b₃ at hj d1 c3
  generalize z₀ ^ j * a₁ * (z₀ ^ j)⁻¹ = a₃ at ha₃ d1 d2 c3
  -- now the trace of the representative of `V` is bounded
  obtain ⟨C⟩ := coords_of_cross d1
  rw [hM.tw_eq] at c3
  rcases C.trace_le_of_five_le d1 d2 (one_le_comDet d1) (one_le_comDet d2) c3 with h5 | h5
  · obtain ⟨n, hn⟩ := hS₁ b₃ a₃ d1.symm h5
    exact Set.mem_biUnion (Or.inl (Set.mem_biUnion hj hn)) (Φ.conj_mem (b₃ ^ n) ha₃)
  · obtain ⟨n, hn⟩ := hS₂ a₃ d2.symm h5
    exact Set.mem_biUnion (Or.inr hn) (Φ.conj_mem (z₀ ^ n) ha₃)

theorem dist_smul (g : G) (X Z V : W) : Φ.dist (g • X) (g • Z) (g • V) = Φ.dist X Z V := by
  have key : ∀ (g : G) (X Z V : W), Φ.dist X Z V ≤ Φ.dist (g • X) (g • Z) (g • V) := by
    intro g X Z V
    obtain ⟨ψ, h1, h2⟩ := Φ.act g
    refine csSup_le' ?_
    rintro n ⟨x, hx, z, hz, v, hv, h3, h4, rfl⟩
    have e : tw M (ψ x) (ψ z) (ψ v) = tw M x z v := by
      unfold tw
      congr 1
      ext i
      have e1 : ψ x ^ i * ψ z * (ψ x ^ i)⁻¹ = ψ (x ^ i * z * (x ^ i)⁻¹) := by
        rw [map_mul, map_mul, map_inv, map_zpow]
      change Cr M (ψ x ^ i * ψ z * (ψ x ^ i)⁻¹) (ψ v) ↔ _
      rw [e1]
      exact h2 Z V _ (Φ.conj_mem (x ^ i) hz) v hv
    rw [← e]
    exact Φ.le_dist hM (h1 X x hx) (h1 Z z hz) (h1 V v hv) ((h2 X Z x hx z hz).2 h3)
      ((h2 X V x hx v hv).2 h4)
  refine le_antisymm ?_ (key g X Z V)
  have h := key g⁻¹ (g • X) (g • Z) (g • V)
  rwa [inv_smul_smul, inv_smul_smul, inv_smul_smul] at h

/-- **The projection system of the family.** -/
def weakSystem : Twist.WeakSystem G W where
  d := Φ.dist
  c := 5
  symm := Φ.dist_comm hM
  tri _ _ _ _ _ hV _ := Φ.dist_triangle hM hV
  self_le X Z _ := by
    refine csSup_le' ?_
    rintro n ⟨x, _, z, hz, z', hz', _, _, rfl⟩
    rw [Φ.tw_self hz hz']
    omega
  behr _ _ _ _ _ _ h := Φ.dist_behrstock hM h
  fin := Φ.finite_far hM
  equiv := Φ.dist_smul hM

end Family

end LochNessFiniteQuotients.Interlace

end
