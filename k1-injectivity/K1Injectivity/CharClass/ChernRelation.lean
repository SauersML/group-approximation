/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The defining relation of the mod-2 Chern classes, as pure algebra -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open Polynomial

section Relation

-- `B` needs only `Ring`: `PowerBasis` and `aeval` do, and requiring `CommRing` here would
-- force a `CommSemiring` on the total space of a projective bundle, which is exactly the
-- graded-ring instance that is not available until `cup_comm` lands.  Commutativity of `B`
-- is needed only in `section Split`, where a `Finset.prod` is taken in `B`.
variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]

/-- The **Chern polynomial** of a Leray–Hirsch presentation `pb : PowerBasis A B`:
the monic polynomial `X^r + γ₁ X^{r-1} + ⋯ + γ_r` of degree `r = pb.dim` that
annihilates the tautological class `pb.gen`. -/
noncomputable def chernPoly (pb : PowerBasis A B) : A[X] := pb.minpolyGen

theorem chernPoly_monic (pb : PowerBasis A B) : (chernPoly pb).Monic :=
  pb.minpolyGen_monic

/-- **The defining relation.** `ξ^r + γ₁ ξ^{r-1} + ⋯ + γ_r = 0`. -/
theorem aeval_gen_chernPoly (pb : PowerBasis A B) :
    aeval pb.gen (chernPoly pb) = 0 :=
  pb.aeval_minpolyGen

theorem degree_chernPoly [Nontrivial A] (pb : PowerBasis A B) :
    (chernPoly pb).degree = (pb.dim : WithBot ℕ) :=
  pb.degree_minpolyGen

theorem natDegree_chernPoly [Nontrivial A] (pb : PowerBasis A B) :
    (chernPoly pb).natDegree = pb.dim :=
  pb.natDegree_minpolyGen

/-- **Uniqueness of the Chern polynomial.**  A monic polynomial of degree exactly
`pb.dim` that annihilates the generator is the Chern polynomial.  Every structural
identity for `γ` below is an instance of this lemma. -/
theorem chernPoly_eq_of_monic [Nontrivial A] (pb : PowerBasis A B) {p : A[X]}
    (hp : p.Monic) (hdeg : p.natDegree = pb.dim) (hroot : aeval pb.gen p = 0) :
    p = chernPoly pb := by
  by_contra hne
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdegp : p.degree = (pb.dim : WithBot ℕ) := by
    rw [degree_eq_natDegree hp0, hdeg]
  have hsub : p - chernPoly pb ≠ 0 := sub_ne_zero.mpr hne
  have hlt : (p - chernPoly pb).degree < p.degree :=
    degree_sub_lt (by rw [hdegp, degree_chernPoly]) hp0
      (by rw [hp.leadingCoeff, (chernPoly_monic pb).leadingCoeff])
  have hroot' : aeval pb.gen (p - chernPoly pb) = 0 := by
    rw [map_sub, hroot, aeval_gen_chernPoly, sub_zero]
  have hge : (pb.dim : WithBot ℕ) ≤ (p - chernPoly pb).degree :=
    pb.dim_le_degree_of_root hsub hroot'
  rw [hdegp] at hlt
  exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)

/-- The `k`-th **mod-2 Chern class** of a Leray–Hirsch presentation: the
coefficient of `X^{r-k}` in the Chern polynomial, and `0` above the rank. -/
noncomputable def chernClass (pb : PowerBasis A B) (k : ℕ) : A :=
  if k ≤ pb.dim then (chernPoly pb).coeff (pb.dim - k) else 0

theorem chernClass_of_le (pb : PowerBasis A B) {k : ℕ} (hk : k ≤ pb.dim) :
    chernClass pb k = (chernPoly pb).coeff (pb.dim - k) :=
  ite_eq_left hk

/-- **Rank bound.** `γ_k = 0` for `k` above the rank. -/
theorem chernClass_eq_zero_of_lt (pb : PowerBasis A B) {k : ℕ} (hk : pb.dim < k) :
    chernClass pb k = 0 :=
  ite_eq_right (by omega)

/-- **Normalization.** `γ₀ = 1`. -/
@[simp]
theorem chernClass_zero [Nontrivial A] (pb : PowerBasis A B) : chernClass pb 0 = 1 := by
  rw [chernClass_of_le pb (Nat.zero_le _), Nat.sub_zero]
  simpa [Polynomial.leadingCoeff, natDegree_chernPoly] using (chernPoly_monic pb).leadingCoeff

end Relation

section Naturality

variable {A A' B B' : Type*} [CommRing A] [Ring B] [Algebra A B]
variable [CommRing A'] [Ring B'] [Algebra A' B']

/-- **Naturality.**  If a ring map `f : A → A'` carries the Chern relation of `pb`
to a relation satisfied by the generator of `pb'`, and the two ranks agree, then
the Chern polynomial of `pb'` is the image of that of `pb`.

Topologically: for `g : X' → X` the projective bundle of `g^* E` is the pullback
of `P(E)`, the tautological class pulls back to the tautological class, so the
pulled-back relation still holds and uniqueness identifies the two polynomials. -/
theorem chernPoly_map [Nontrivial A] [Nontrivial A'] (pb : PowerBasis A B)
    (pb' : PowerBasis A' B') (f : A →+* A') (hdim : pb'.dim = pb.dim)
    (hroot : aeval pb'.gen ((chernPoly pb).map f) = 0) :
    chernPoly pb' = (chernPoly pb).map f := by
  refine (chernPoly_eq_of_monic pb' ((chernPoly_monic pb).map f) ?_ hroot).symm
  rw [(chernPoly_monic pb).natDegree_map, hdim, natDegree_chernPoly]

/-- **Naturality in coefficients.** -/
theorem chernClass_map [Nontrivial A] [Nontrivial A'] (pb : PowerBasis A B)
    (pb' : PowerBasis A' B') (f : A →+* A') (hdim : pb'.dim = pb.dim)
    (hroot : aeval pb'.gen ((chernPoly pb).map f) = 0) (k : ℕ) :
    chernClass pb' k = f (chernClass pb k) := by
  unfold chernClass
  rw [chernPoly_map pb pb' f hdim hroot, hdim]
  by_cases hk : k ≤ pb.dim
  · rw [ite_eq_left hk, ite_eq_left hk, coeff_map]
  · rw [ite_eq_right hk, ite_eq_right hk, map_zero]

end Naturality

section Split

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **The split case.**  If the generator satisfies `∏_{i ∈ s} (ξ + y_i) = 0` with
`s` of cardinality the rank, then the Chern polynomial is `∏_{i ∈ s} (X + y_i)`:
the `y_i` are the Chern roots. -/
theorem chernPoly_eq_prod_of_root [Nontrivial A] {ι : Type*} (pb : PowerBasis A B)
    (s : Finset ι) (y : ι → A) (hcard : s.card = pb.dim)
    (hroot : ∏ i ∈ s, (pb.gen + algebraMap A B (y i)) = 0) :
    chernPoly pb = ∏ i ∈ s, (X + C (y i)) := by
  refine (chernPoly_eq_of_monic pb ?_ ?_ ?_).symm
  · exact monic_prod_of_monic _ _ fun i _ => monic_X_add_C (y i)
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C (y i)]
    simp only [natDegree_X_add_C]
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
  · rw [map_prod]
    simpa only [map_add, aeval_X, aeval_C] using hroot

end Split

end CharClass
end K1Injectivity
