/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.InnerGroup

/-!
# The inner groups are Hopfian

* `exists_finite_quotient`: the surface group is residually finite. The letters are matrices with
  integer entries, up to sign. So they act by conjugation on the matrices modulo `N`.
* `injective_of_surjective`: every endomorphism of a finitely generated residually finite group that
  is onto is injective.
* `map_innerGroup_le`: if an automorphism `φ` carries the inner group to a larger group, then it
  carries it to itself.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

/-! ### Matrices with two rows -/

theorem mat_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩)

theorem mul_entry {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of a letter, after the shift by `1 / 2`. -/
def letterMat : Letter → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | .turn j _ => ⟨!![2 * j + 1, -2 * j ^ 2 - 2 * j - 1; 2, -2 * j - 1], by
      rw [Matrix.det_fin_two_of]
      ring⟩
  | .par => ⟨!![-1, 1; -4, 3], by
      rw [Matrix.det_fin_two_of]
      norm_num⟩
  | .parInv => ⟨!![3, -1; 4, -1], by
      rw [Matrix.det_fin_two_of]
      norm_num⟩

/-- `γ` is the map of the integer matrix `A`, shifted by `1 / 2`. -/
def Rep (γ : Plane ≃ₜ Plane) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  IsMob γ (A.1 0 0 - A.1 1 0 / 2) (A.1 0 1 + (A.1 0 0 - A.1 1 1) / 2 - A.1 1 0 / 4) (A.1 1 0)
    (A.1 1 1 + A.1 1 0 / 2)

theorem rep_letter (i : Letter) : Rep (letterMap i) (letterMat i) := by
  cases i with
  | turn j h =>
    have e00 : (letterMat (.turn j h)).1 0 0 = 2 * j + 1 := rfl
    have e01 : (letterMat (.turn j h)).1 0 1 = -2 * j ^ 2 - 2 * j - 1 := rfl
    have e10 : (letterMat (.turn j h)).1 1 0 = 2 := rfl
    have e11 : (letterMat (.turn j h)).1 1 1 = -2 * j - 1 := rfl
    unfold Rep
    rw [e00, e01, e10, e11]
    refine (isMob_mob _ : IsMob (halfTurn j) _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring
  | par =>
    have e00 : (letterMat .par).1 0 0 = -1 := rfl
    have e01 : (letterMat .par).1 0 1 = 1 := rfl
    have e10 : (letterMat .par).1 1 0 = -4 := rfl
    have e11 : (letterMat .par).1 1 1 = 3 := rfl
    unfold Rep
    rw [e00, e01, e10, e11]
    refine (isMob_mob _ : IsMob parabolic _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | parInv =>
    have e00 : (letterMat .parInv).1 0 0 = 3 := rfl
    have e01 : (letterMat .parInv).1 0 1 = -1 := rfl
    have e10 : (letterMat .parInv).1 1 0 = 4 := rfl
    have e11 : (letterMat .parInv).1 1 1 = -1 := rfl
    unfold Rep
    rw [e00, e01, e10, e11]
    refine (isMob_inv _ : IsMob parabolic⁻¹ _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num

theorem rep_one : Rep 1 1 := by
  have e00 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 0 = 1 := Matrix.one_apply_eq 0
  have e01 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 1 = 0 := Matrix.one_apply_ne zero_ne_one
  have e10 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 1 0 = 0 := Matrix.one_apply_ne one_ne_zero
  have e11 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 1 1 = 1 := Matrix.one_apply_eq 1
  unfold Rep
  rw [e00, e01, e10, e11]
  refine isMob_one.congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num

theorem Rep.mul {γ γ' : Plane ≃ₜ Plane} {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : Rep γ A)
    (h' : Rep γ' B) : Rep (γ * γ') (A * B) := by
  have e : ∀ i j, (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := mul_entry A.1 B.1
  unfold Rep at h h' ⊢
  rw [e, e, e, e]
  refine (h.comp h').congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring

theorem rep_wordProd (l : List Letter) : Rep (wordProd letters l) (l.map letterMat).prod := by
  induction l with
  | nil => exact rep_one
  | cons i l ih =>
    rw [wordProd_cons, List.map_cons, List.prod_cons]
    exact (rep_letter i).mul ih

/-- The matrix of the inverse letter is the inverse matrix, up to sign. -/
theorem letterMat_inv (i : Letter) : (letterMat i.inv * letterMat i).1 = 1 ∨
    (letterMat i.inv * letterMat i).1 = -1 := by
  have e : ∀ a b, (letterMat i.inv * letterMat i).1 a b = (letterMat i.inv).1 a 0 *
      (letterMat i).1 0 b + (letterMat i.inv).1 a 1 * (letterMat i).1 1 b :=
    mul_entry (letterMat i.inv).1 (letterMat i).1
  have o00 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := Matrix.one_apply_eq 0
  have o01 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := Matrix.one_apply_ne zero_ne_one
  have o10 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := Matrix.one_apply_ne one_ne_zero
  have o11 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := Matrix.one_apply_eq 1
  cases i with
  | turn j h =>
    right
    refine mat_ext ?_ ?_ ?_ ?_
    · rw [e, Matrix.neg_apply, o00]
      change (2 * j + 1) * (2 * j + 1) + (-2 * j ^ 2 - 2 * j - 1) * 2 = (-1 : ℤ)
      ring
    · rw [e, Matrix.neg_apply, o01]
      change (2 * j + 1) * (-2 * j ^ 2 - 2 * j - 1) + (-2 * j ^ 2 - 2 * j - 1) * (-2 * j - 1) =
        (-0 : ℤ)
      ring
    · rw [e, Matrix.neg_apply, o10]
      change 2 * (2 * j + 1) + (-2 * j - 1) * 2 = (-0 : ℤ)
      ring
    · rw [e, Matrix.neg_apply, o11]
      change 2 * (-2 * j ^ 2 - 2 * j - 1) + (-2 * j - 1) * (-2 * j - 1) = (-1 : ℤ)
      ring
  | par =>
    left
    refine mat_ext ?_ ?_ ?_ ?_
    · rw [e, o00]
      rfl
    · rw [e, o01]
      rfl
    · rw [e, o10]
      rfl
    · rw [e, o11]
      rfl
  | parInv =>
    left
    refine mat_ext ?_ ?_ ?_ ?_
    · rw [e, o00]
      rfl
    · rw [e, o01]
      rfl
    · rw [e, o10]
      rfl
    · rw [e, o11]
      rfl

/-! ### Residual finiteness -/

/-- Conjugation by a matrix that is `1` or `-1` is trivial. -/
theorem conj_eq_one {R : Type*} [CommRing R] {A : Matrix.SpecialLinearGroup (Fin 2) R}
    (h : A.1 = 1 ∨ A.1 = -1) : MulAut.conj A = 1 := by
  refine MulEquiv.ext fun X => ?_
  have h1 : A * X = X * A := by
    apply Subtype.ext
    change A.1 * X.1 = X.1 * A.1
    rcases h with h | h
    · rw [h, one_mul, mul_one]
    · rw [h, neg_one_mul, mul_neg_one]
  rw [MulAut.conj_apply, h1, mul_inv_cancel_right]
  rfl

/-- If conjugation by a matrix is trivial, then the matrix is a multiple of the identity. -/
theorem scalar_of_conj_eq_one {R : Type*} [CommRing R] {A : Matrix.SpecialLinearGroup (Fin 2) R}
    (h : MulAut.conj A = 1) : A.1 1 0 = 0 ∧ A.1 0 1 = 0 ∧ A.1 0 0 = A.1 1 1 := by
  have h1 : ∀ X : Matrix.SpecialLinearGroup (Fin 2) R, A.1 * X.1 = X.1 * A.1 := by
    intro X
    have h2 : A * X * A⁻¹ = X := by
      rw [← MulAut.conj_apply, h]
      rfl
    have h3 : A * X = X * A := mul_inv_eq_iff_eq_mul.1 h2
    have h4 : (A * X).1 = (X * A).1 := by rw [h3]
    exact h4
  have hT : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  have hU : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  have t00 := congrFun (congrFun (h1 ⟨_, hT⟩) 0) 0
  have t01 := congrFun (congrFun (h1 ⟨_, hT⟩) 0) 1
  have u00 := congrFun (congrFun (h1 ⟨_, hU⟩) 0) 0
  rw [mul_entry, mul_entry] at t00 t01 u00
  change A.1 0 0 * 1 + A.1 0 1 * 0 = 1 * A.1 0 0 + 1 * A.1 1 0 at t00
  change A.1 0 0 * 1 + A.1 0 1 * 1 = 1 * A.1 0 1 + 1 * A.1 1 1 at t01
  change A.1 0 0 * 1 + A.1 0 1 * 1 = 1 * A.1 0 0 + 0 * A.1 1 0 at u00
  exact ⟨by linear_combination -t00, by linear_combination u00, by linear_combination t01⟩

/-- An integer that is divisible by a larger number is zero. -/
theorem eq_zero_of_cast {N : ℕ} {x : ℤ} (h : (x : ZMod N) = 0) (hx : x.natAbs < N) : x = 0 := by
  have h1 : (N : ℤ) ∣ x := (CharP.intCast_eq_zero_iff (ZMod N) N x).1 h
  exact Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 h1) hx)

/-- **The surface group is residually finite.** -/
theorem exists_finite_quotient {γ : surfaceGroup} (h : γ ≠ 1) : ∃ (Q : Type) (_ : Group Q)
    (_ : Finite Q) (η : surfaceGroup →* Q), η γ ≠ 1 := by
  obtain ⟨l, hl, rfl⟩ := exists_evenElt γ
  have hA := rep_wordProd l
  generalize hAe : (l.map letterMat).prod = A at hA
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (A.1 1 0).natAbs + (A.1 0 1).natAbs +
      (A.1 0 0 - A.1 1 1).natAbs + 1 := ⟨_, rfl⟩
  have : NeZero N := ⟨by omega⟩
  let Φ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MulAut
    (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :=
    MulAut.conj.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)))
  have hΦ : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℤ, B.1 = 1 ∨ B.1 = -1 → Φ B = 1 := by
    intro B hB
    refine conj_eq_one ?_
    have e : ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))) B).1 =
        (Int.castRingHom (ZMod N)).mapMatrix B.1 := rfl
    rw [e]
    rcases hB with hB | hB
    · exact Or.inl (by rw [hB, map_one])
    · exact Or.inr (by rw [hB, map_neg, map_one])
  obtain ⟨η, hη⟩ := exists_surfaceHom (fun i => Φ (letterMat i)) fun i =>
    eq_inv_of_mul_eq_one_left ((map_mul Φ _ _).symm.trans (hΦ _ (letterMat_inv i)))
  have hfin : Finite (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :=
    Finite.of_injective (fun B => (B.1 0 0, B.1 0 1, B.1 1 0, B.1 1 1)) fun B C e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have e3 := congrArg Prod.snd e2
      exact Subtype.ext (mat_ext e1 (congrArg Prod.fst e2) (congrArg Prod.fst e3)
        (congrArg Prod.snd e3))
  have hfin' : Finite (MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod N))) :=
    Finite.of_injective (fun (e : MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)))
      (x : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) => e x) DFunLike.coe_injective
  refine ⟨MulAut (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)), inferInstance, hfin', η,
    fun h1 => h ?_⟩
  have h2 : Φ A = 1 := by
    have e : l.map (fun i => Φ (letterMat i)) = (l.map letterMat).map Φ := List.map_map.symm
    rw [← h1, hη, e, ← map_list_prod, hAe]
  obtain ⟨c0, b0, ad⟩ := scalar_of_conj_eq_one h2
  have c1 : A.1 1 0 = 0 := eq_zero_of_cast (N := N) c0 (by omega)
  have b1 : A.1 0 1 = 0 := eq_zero_of_cast (N := N) b0 (by omega)
  have d1 : A.1 0 0 - A.1 1 1 = 0 := eq_zero_of_cast (N := N) (by
    rw [Int.cast_sub]
    exact sub_eq_zero.2 ad) (by omega)
  have d2 : A.1 0 0 = A.1 1 1 := sub_eq_zero.1 d1
  unfold Rep at hA
  rw [c1, b1, d2] at hA
  have hA' : IsMob (wordProd letters l) (A.1 1 1) 0 0 (A.1 1 1) := by
    refine hA.congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring
  exact Subtype.ext (hA'.eq_one (by linear_combination hA'.det))

/-! ### The Hopf property -/

/-- **Hopf property** of finitely generated residually finite groups. -/
theorem injective_of_surjective {E : Type*} [Group E] [Group.FG E]
    (h : ∀ g : E, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (η : E →* Q), η g ≠ 1)
    {f : E →* E} (hf : Function.Surjective f) : Function.Injective f := by
  refine (injective_iff_map_eq_one f).2 fun g hg => ?_
  by_contra h1
  obtain ⟨Q, _, _, η, hη⟩ := h g h1
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 (inferInstance : Group.FG E)
  have : Finite S := hSf.to_subtype
  have hfin : Finite (E →* Q) := by
    refine Finite.of_injective (fun (ζ : E →* Q) (s : S) => ζ s) fun ζ ζ' e => ?_
    exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun e ⟨s, hs⟩
  have hinj : Function.Injective fun ζ : E →* Q => ζ.comp f := fun ζ ζ' e =>
    (MonoidHom.cancel_right hf).1 e
  obtain ⟨ζ, hζ⟩ := Finite.injective_iff_surjective.1 hinj η
  apply hη
  rw [← hζ]
  change ζ (f g) = 1
  rw [hg, map_one]

/-- If an automorphism carries the inner group to a larger group, then it carries it to itself. -/
theorem map_innerGroup_le {n : ℕ} (hn : 1 ≤ n) (φ : surfaceGroup ≃* surfaceGroup)
    (h : ∀ x ∈ innerGroup n, φ.symm x ∈ innerGroup n) : ∀ x ∈ innerGroup n, φ x ∈ innerGroup n := by
  obtain ⟨ρ, h1, h2⟩ := exists_retraction hn
  have hfg : Group.FG (innerGroup n) := by
    obtain ⟨T, hT, e⟩ := fg_innerGroup n
    exact (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨T, e.symm, hT⟩)
  let f : innerGroup n →* innerGroup n :=
    ((ρ.comp φ.toMonoidHom).comp (innerGroup n).subtype).codRestrict (innerGroup n) fun x => h1 _
  have hf : ∀ x : innerGroup n, (f x : surfaceGroup) = ρ (φ x) := fun _ => rfl
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨φ.symm y, h _ y.2⟩, Subtype.ext ?_⟩
    rw [hf]
    change ρ (φ (φ.symm y)) = y
    rw [φ.apply_symm_apply, h2 _ y.2]
  have hi : Function.Injective f := by
    refine injective_of_surjective (fun g hg => ?_) hs
    obtain ⟨Q, i1, i2, η, hη⟩ := exists_finite_quotient (γ := g.1) fun e => hg (Subtype.ext e)
    exact ⟨Q, i1, i2, η.comp (innerGroup n).subtype, hη⟩
  intro x hx
  -- the element `y` of the inner group has the same image as `x`
  have hy := h _ (f ⟨x, hx⟩).2
  have e1 : f ⟨φ.symm (f ⟨x, hx⟩), hy⟩ = f ⟨x, hx⟩ := by
    apply Subtype.ext
    rw [hf]
    change ρ (φ (φ.symm (f ⟨x, hx⟩ : surfaceGroup))) = _
    rw [φ.apply_symm_apply, h2 _ (f ⟨x, hx⟩).2]
  have e2 : φ.symm (f ⟨x, hx⟩) = x := congrArg Subtype.val (hi e1)
  rw [← e2, φ.apply_symm_apply]
  exact (f ⟨x, hx⟩).2

end LochNessFiniteQuotients.PingPong
