/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Element

/-!
# From a finite field of characteristic two to the field with two elements

Let `K` be a finite field of characteristic 2, and let `a b = 1` and `b a ≠ 1` in `K[G]`. Then
`x y = 1` and `y x ≠ 1` for some `x` and `y` in `F₂[G × Kˣ]`.

The map `φ : F₂[Kˣ] → K` is onto, and every `r` in `F₂[Kˣ]` satisfies `r ^ q = r` for `q = |K|`.
So for finitely many `r` in the kernel of `φ` some idempotent `e` has `φ e = 1` and `e r = 0`.
Lift `a` and `b` to `a'` and `b'` over `F₂[Kˣ]`, choose `e` for the coefficients of `a' b' - 1`,
and take `x = e a' + (1 - e)` and `y = e b' + (1 - e)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

noncomputable section

/-- An idempotent that kills finitely many elements of the kernel. -/
lemma exists_idempotent {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K) {q : ℕ}
    (hq : 2 ≤ q) (hA : ∀ r : A, r ^ q = r) (F : Finset A) (hF : ∀ r ∈ F, φ r = 0) :
    ∃ e : A, e * e = e ∧ φ e = 1 ∧ ∀ r ∈ F, e * r = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_mul 1, map_one φ, fun r h => absurd h (Finset.notMem_empty r)⟩
  | insert r F _ ih =>
    obtain ⟨e, h1, h2, h3⟩ := ih fun s h => hF s (Finset.mem_insert_of_mem h)
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    have h4 : r ^ (m + 1) * r = r := by rw [← pow_succ]; exact hA r
    have h5 : r ^ (m + 1) * r ^ (m + 1) = r ^ (m + 1) := by
      calc r ^ (m + 1) * r ^ (m + 1) = r ^ (m + 1) * r * r ^ m := by ring
        _ = r ^ (m + 1) := by rw [h4]; ring
    refine ⟨e * (1 - r ^ (m + 1)), ?_, ?_, fun s hs => ?_⟩
    · linear_combination (1 - r ^ (m + 1)) ^ 2 * h1 + e * h5
    · rw [map_mul, map_sub, map_one, map_pow, h2, hF r (Finset.mem_insert_self _ _),
        zero_pow (Nat.succ_ne_zero m), sub_zero, one_mul]
    · rcases Finset.mem_insert.1 hs with rfl | h
      · linear_combination -e * h4
      · linear_combination (1 - r ^ (m + 1)) * h3 s h

/-- Lifting a pair along a surjection as above. -/
lemma exists_lift {A K G : Type*} [CommRing A] [CommRing K] [Group G] (φ : A →+* K)
    (hφ : Function.Surjective φ) {q : ℕ} (hq : 2 ≤ q) (hA : ∀ r : A, r ^ q = r)
    (a b : MonoidAlgebra K G) (hab : a * b = 1) (hba : b * a ≠ 1) :
    ∃ x y : MonoidAlgebra A G, x * y = 1 ∧ y * x ≠ 1 := by
  classical
  obtain ⟨a', ha⟩ := mapRingHom_surjective (G := G) hφ a
  obtain ⟨b', hb⟩ := mapRingHom_surjective (G := G) hφ b
  obtain ⟨d, hd⟩ : ∃ d, d = a' * b' - 1 := ⟨_, rfl⟩
  have hd0 : MonoidAlgebra.mapRingHom G φ d = 0 := by
    rw [hd, map_sub, map_mul, ha, hb, hab, map_one, sub_self]
  obtain ⟨e, he, he1, hed⟩ := exists_idempotent φ hq hA (d.coeff.support.image d.coeff) (by
    intro r hr
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hr
    rw [← MonoidAlgebra.coeff_mapRingHom, hd0]
    rfl)
  have hed' : e • d = 0 := ext_coeff fun g => by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hg : g ∈ d.coeff.support
    · exact hed _ (Finset.mem_image_of_mem _ hg)
    · rw [Finsupp.notMem_support_iff.1 hg, mul_zero]
      rfl
  have hsm : ∀ (r : A) (z : MonoidAlgebra A G),
      MonoidAlgebra.mapRingHom G φ (r • z) = φ r • MonoidAlgebra.mapRingHom G φ z := fun r z =>
    ext_coeff fun g => by
      rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, Finsupp.smul_apply, MonoidAlgebra.coeff_mapRingHom, smul_eq_mul,
        smul_eq_mul, map_mul]
  have hval : ∀ z : MonoidAlgebra A G,
      MonoidAlgebra.mapRingHom G φ (e • z + (1 - e) • 1) = MonoidAlgebra.mapRingHom G φ z :=
    fun z => by
      rw [map_add, hsm, hsm, he1, map_sub, map_one, he1, sub_self, zero_smul, add_zero, one_smul]
  have he2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have he3 : (1 - e) * e = 0 := by rw [mul_comm, he2]
  have he4 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, he2, sub_zero]
  refine ⟨e • a' + (1 - e) • 1, e • b' + (1 - e) • 1, ?_, fun h => hba ?_⟩
  · have h1 : e • (a' * b') = e • (1 : MonoidAlgebra A G) := by
      rw [hd, smul_sub, sub_eq_zero] at hed'
      exact hed'
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, he, he2, he3, he4, zero_smul, zero_smul, add_zero, zero_add, h1,
      mul_one, ← add_smul, add_sub_cancel, one_smul]
  · have h1 := congrArg (MonoidAlgebra.mapRingHom G φ) h
    rwa [map_mul, hval, hval, ha, hb, map_one] at h1

/-- **Descent to the field with two elements.** -/
theorem exists_pair_zmod_two {K G : Type} [Field K] [Fintype K] [CharP K 2] [Group G]
    (a b : MonoidAlgebra K G) (hab : a * b = 1) (hba : b * a ≠ 1) :
    ∃ (H : Type) (_ : Group H) (x y : MonoidAlgebra (ZMod 2) H), x * y = 1 ∧ y * x ≠ 1 := by
  classical
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  let φ : MonoidAlgebra (ZMod 2) Kˣ →+* K :=
    (MonoidAlgebra.lift (ZMod 2) K Kˣ (Units.coeHom K)).toRingHom
  have hφ : Function.Surjective φ := fun c => by
    by_cases hc : c = 0
    · exact ⟨0, by rw [map_zero, hc]⟩
    · exact ⟨MonoidAlgebra.of (ZMod 2) Kˣ (Units.mk0 c hc),
        MonoidAlgebra.lift_of (Units.coeHom K) (Units.mk0 c hc)⟩
  obtain ⟨m, -, hm⟩ := FiniteField.card K 2
  haveI : CharP (MonoidAlgebra (ZMod 2) Kˣ) 2 :=
    charP_of_injective_ringHom
      (RingHom.injective (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Kˣ))) 2
  have hfrob : iterateFrobenius (MonoidAlgebra (ZMod 2) Kˣ) 2 m = RingHom.id _ := by
    refine MonoidAlgebra.ringHom_ext (fun r => ?_) fun c => ?_
    · rw [iterateFrobenius_def, MonoidAlgebra.single_pow, one_pow, ZMod.pow_card_pow]
      rfl
    · have hc : c ^ 2 ^ (m : ℕ) = c := by
        rw [← hm]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val, FiniteField.pow_card])
      rw [iterateFrobenius_def, MonoidAlgebra.single_pow, one_pow, hc]
      rfl
  have hA : ∀ r : MonoidAlgebra (ZMod 2) Kˣ, r ^ 2 ^ (m : ℕ) = r := fun r => by
    rw [← iterateFrobenius_def, hfrob]
    rfl
  have hq : 2 ≤ 2 ^ (m : ℕ) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m : ℕ) := Nat.pow_le_pow_right (by norm_num) m.pos
  obtain ⟨x, y, hxy, hyx⟩ := exists_lift φ hφ hq hA a b hab hba
  let ψ : MonoidAlgebra (MonoidAlgebra (ZMod 2) Kˣ) G ≃+* MonoidAlgebra (ZMod 2) (G × Kˣ) :=
    MonoidAlgebra.curryRingEquiv.symm
  refine ⟨G × Kˣ, inferInstance, ψ x, ψ y, by rw [← map_mul, hxy, map_one], fun h => hyx ?_⟩
  rw [← map_mul, ← map_one ψ] at h
  exact ψ.injective h

end

end CayleyGraphEigenvalueOneHalf
