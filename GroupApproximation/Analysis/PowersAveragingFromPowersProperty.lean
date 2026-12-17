import GroupApproximation.Analysis.PowersAveragingFromPartition
import GroupApproximation.Analysis.PowersAveragingUniqueTrace
import GroupApproximation.Analysis.MaximalGroupCStarTrace

/-!
# Powers' averaging estimate from the Powers property

This module closes component (C) of `Analysis/PowersAveraging` **modulo pure
combinatorics**: the analytic hypothesis `PowersAveragingEstimate G` follows
from the *Powers property* of the group, a statement about partitions and
translates with no analysis in it.

## The Powers property

`PowersProperty G`: for every finite `F ⊆ G` avoiding `1` and every `n > 0`
there are a partition `G = C ⊔ D` and elements `g₁, …, gₙ` with

* `f C ∩ C = ∅` for every `f ∈ F`, and
* the translates `gᵢ D` pairwise disjoint.

This is Powers' condition verbatim.  It is what a free group of rank at least
two satisfies, by counting reduced words, and it is the only thing still missing
from a proof of Powers' theorem in this repository.

## The chain

1. `Analysis/GroupHilbertSubsetProjection` builds the coordinate projections
   `P_S` of `ℓ²(G)` and proves `λ(g) P_S λ(g)⋆ = P_{gS}`.
2. `Analysis/OrthogonalProjectionSumEstimate` gives `‖∑ᵢ Aᵢ Qᵢ‖ ≤ √n max ‖Aᵢ‖`
   for pairwise orthogonal `Qᵢ`.
3. `Analysis/PowersAveragingFromPartition` combines them:
   `P_C a P_C = 0` and disjoint translates give `‖avg(a)‖ ≤ 2‖a‖/√n`.
4. Here: `f C ∩ C = ∅` on the support of a finite combination of translations
   gives `P_C a P_C = 0`, the density of those combinations
   (`exists_translationSum_approx`) carries the estimate to every element, and
   averaging is a contraction, which is what lets the approximation through.

The identity coefficient is what the trace hypothesis is for.  An approximant
`b = ∑ᵢ cᵢ λ(γᵢ)` need not be supported off `1`; zeroing the coefficients at
`γᵢ = 1` leaves `b₀` with `b = b₀ + κ·1`, the canonical trace of `b₀` vanishes,
so `κ = τ(b)`, and `|τ(b)| = |τ(b - a)| ≤ ‖b - a‖` is small because `τ(a) = 0`.
Deleting the identity term therefore costs nothing.

## Manuscript status

Infrastructure for `cor:regular-nonmf-algebra`; certifies no printed sentence on
its own.
-/

namespace GroupApproximation
namespace ReducedGroupCStarTrace

open GroupApproximation.GroupVonNeumann
open scoped Pointwise

universe u

noncomputable section

variable (G : Type u) [Group G]

/-! ## The Powers property -/

/-- **Powers' property.**  For every finite `F ⊆ G \ {1}` and every `n > 0`
there are a partition `G = C ⊔ D` with `f C ∩ C = ∅` for all `f ∈ F`, and
`n` elements whose translates of `D` are pairwise disjoint. -/
def PowersProperty : Prop :=
  ∀ F : Finset G, (1 : G) ∉ F → ∀ n : ℕ, 0 < n →
    ∃ (C D : Set G) (g : Fin n → G),
      Disjoint C D ∧ C ∪ D = Set.univ ∧
        (∀ f ∈ F, Disjoint (f • C) C) ∧
          (∀ i j, i ≠ j → Disjoint (g i • D) (g j • D))

/-! ## Elementary facts about the reduced algebra -/

/-- The inclusion of the reduced algebra into `B(ℓ²G)`. -/
def reducedInclusion :
    ReducedGroupCStar G →⋆ₐ[ℂ] (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  (reducedGroupCStarSubalgebra G).subtype

theorem reducedInclusion_apply (x : ReducedGroupCStar G) :
    reducedInclusion G x = (x : GroupHilbert G →L[ℂ] GroupHilbert G) := rfl

theorem norm_reducedLeftRegular_le_one (g : G) :
    ‖reducedLeftRegular G g‖ ≤ 1 := by
  have h : ‖(reducedLeftRegular G g : GroupHilbert G →L[ℂ] GroupHilbert G)‖ ≤ 1 :=
    norm_leftRegularOperator_le_one G g
  rwa [norm_coe_reducedGroupCStar] at h

theorem norm_one_le_one : ‖(1 : ReducedGroupCStar G)‖ ≤ 1 := by
  have h : ‖star (1 : ReducedGroupCStar G) * 1‖
      = ‖(1 : ReducedGroupCStar G)‖ * ‖(1 : ReducedGroupCStar G)‖ :=
    CStarRing.norm_star_mul_self
  rw [star_one, one_mul] at h
  nlinarith [norm_nonneg (1 : ReducedGroupCStar G)]

/-! ## Averaging is a contraction -/

theorem norm_conj_reducedLeftRegular_le (x : ReducedGroupCStar G) (g : G) :
    ‖reducedLeftRegular G g * x * star (reducedLeftRegular G g)‖ ≤ ‖x‖ := by
  have h1 : ‖reducedLeftRegular G g * x * star (reducedLeftRegular G g)‖
      ≤ ‖reducedLeftRegular G g * x‖ * ‖star (reducedLeftRegular G g)‖ :=
    norm_mul_le _ _
  have h2 : ‖reducedLeftRegular G g * x‖ ≤ ‖reducedLeftRegular G g‖ * ‖x‖ :=
    norm_mul_le _ _
  have h3 : ‖star (reducedLeftRegular G g)‖ ≤ 1 := by
    rw [star_reducedLeftRegular]
    exact norm_reducedLeftRegular_le_one G g⁻¹
  nlinarith [norm_nonneg x, norm_nonneg (reducedLeftRegular G g),
    norm_nonneg (reducedLeftRegular G g * x),
    norm_reducedLeftRegular_le_one G g, h1, h2, h3]

/-- **Averaging does not increase the norm.** -/
theorem norm_reducedAverage_le (x : ReducedGroupCStar G) {n : ℕ} (hn : 0 < n)
    (g : Fin n → G) :
    ‖(n : ℂ)⁻¹ • ∑ i : Fin n,
        reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))‖
      ≤ ‖x‖ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : ‖∑ i : Fin n,
      reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))‖
      ≤ (n : ℝ) * ‖x‖ := by
    calc ‖∑ i : Fin n,
        reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))‖
        ≤ ∑ i : Fin n,
            ‖reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖x‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_conj_reducedLeftRegular_le G x (g i)
      _ = (n : ℝ) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
        reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hnpos))
    _ = ‖x‖ := by field_simp

/-! ## The canonical trace of a translation -/

open scoped Classical in
/-- `τ(λ(g)) = 1` if `g = 1` and `0` otherwise. -/
theorem canonicalCoefficientAtOne_reducedLeftRegular (g : G) :
    canonicalCoefficientAtOne G (reducedLeftRegular G g)
      = if g = 1 then 1 else 0 := by
  classical
  by_cases hg : g = 1
  · rw [if_pos hg, hg, reducedLeftRegular_one]
    exact (canonicalFaithfulTracialState G).map_one
  · rw [if_neg hg, canonicalCoefficientAtOne_reducedLeftRegular_of_ne_one G hg]

/-! ## The projection hypothesis from the combinatorics -/

/-- **`f C ∩ C = ∅` on the support gives `P_C a P_C = 0`.**

A vanishing coefficient is allowed in place of the disjointness, which is what
lets the identity term of an approximant be zeroed rather than excluded. -/
theorem subsetProjection_conj_translationSum_eq_zero {C : Set G} {m : ℕ}
    (c : Fin m → ℂ) (γ : Fin m → G)
    (h : ∀ i, c i = 0 ∨ Disjoint (γ i • C) C) :
    subsetProjection G C *
        (∑ i : Fin m, c i • leftRegularOperator G (γ i)) *
        subsetProjection G C = 0 := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases h i with hc | hd
  · rw [hc, zero_smul, mul_zero, zero_mul]
  · rw [mul_smul_comm, smul_mul_assoc,
      subsetProjection_conj_eq_zero_of_disjoint G hd, smul_zero]

/-- The coercion of a finite combination of reduced translations. -/
theorem coe_translationSum {m : ℕ} (c : Fin m → ℂ) (γ : Fin m → G) :
    ((∑ i : Fin m, c i • reducedLeftRegular G (γ i) : ReducedGroupCStar G) :
        GroupHilbert G →L[ℂ] GroupHilbert G)
      = ∑ i : Fin m, c i • leftRegularOperator G (γ i) := by
  have h := map_sum (reducedInclusion G)
    (fun i ↦ c i • reducedLeftRegular G (γ i)) Finset.univ
  rw [reducedInclusion_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, reducedInclusion_apply]
    rfl

/-! ## Approximation by combinations without an identity term -/

/-- The coercion of the difference between `a` and a combination of translations. -/
theorem coe_sub_translationSum (a : ReducedGroupCStar G) {m : ℕ} (c : Fin m → ℂ)
    (γ : Fin m → G) :
    ((a - ∑ i : Fin m, c i • reducedLeftRegular G (γ i) : ReducedGroupCStar G) :
        GroupHilbert G →L[ℂ] GroupHilbert G)
      = (a : GroupHilbert G →L[ℂ] GroupHilbert G)
        - ∑ i : Fin m, c i • leftRegularOperator G (γ i) := by
  have h := map_sub (reducedInclusion G) a
    (∑ i : Fin m, c i • reducedLeftRegular G (γ i))
  rw [reducedInclusion_apply, reducedInclusion_apply, reducedInclusion_apply,
    coe_translationSum] at h
  exact h

open scoped Classical in
/-- The identity term of a combination of translations, split off. -/
theorem translationSum_eq_add_smul_one {m : ℕ} (c : Fin m → ℂ) (γ : Fin m → G) :
    ∑ i : Fin m, c i • reducedLeftRegular G (γ i)
      = ∑ i : Fin m, (if γ i = 1 then 0 else c i) • reducedLeftRegular G (γ i)
        + (∑ i : Fin m, if γ i = 1 then c i else 0) • (1 : ReducedGroupCStar G) := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hγ : γ i = 1
  · rw [if_pos hγ, if_pos hγ, zero_smul, zero_add, hγ, reducedLeftRegular_one]
  · rw [if_neg hγ, if_neg hγ, zero_smul, add_zero]

open scoped Classical in
/-- The canonical trace of a combination of translations is its coefficient at `1`. -/
theorem canonicalCoefficientAtOne_translationSum {m : ℕ} (c : Fin m → ℂ)
    (γ : Fin m → G) :
    canonicalCoefficientAtOne G (∑ i : Fin m, c i • reducedLeftRegular G (γ i))
      = ∑ i : Fin m, if γ i = 1 then c i else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, canonicalCoefficientAtOne_reducedLeftRegular, mul_ite,
    mul_one, mul_zero]

/-- If `τ(a) = 0`, the trace of an approximant of `a` is smaller than the error. -/
theorem norm_canonicalCoefficientAtOne_lt {a b : ReducedGroupCStar G} {δ : ℝ}
    (hτa : canonicalFaithfulTracialState G a = 0) (hab : ‖a - b‖ < δ) :
    ‖canonicalCoefficientAtOne G b‖ < δ := by
  have hτb : canonicalFaithfulTracialState G b = canonicalCoefficientAtOne G b := rfl
  have hbound : ‖canonicalFaithfulTracialState G (b - a)‖ ≤ ‖b - a‖ :=
    Manuscript.MFRecognition.TensorSynchronization.norm_tracialState_le
      (canonicalFaithfulTracialState G).toTracialState (b - a)
  rw [FaithfulTracialState.map_sub, hτa, hτb, sub_zero] at hbound
  exact lt_of_le_of_lt (hbound.trans_eq (norm_sub_rev b a)) hab

/-- Dropping a term `κ • 1` with `‖κ‖ < δ` from an approximant costs less than `δ`. -/
theorem norm_sub_lt_two_mul_of_eq_add_smul_one {A : Type*} [CStarAlgebra A]
    (h1 : ‖(1 : A)‖ ≤ 1) {a b b₀ : A} {κ : ℂ} {δ : ℝ} (hab : ‖a - b‖ < δ)
    (hb : b = b₀ + κ • (1 : A)) (hκ : ‖κ‖ < δ) : ‖a - b₀‖ < 2 * δ := by
  have hsmul : ‖κ • (1 : A)‖ ≤ ‖κ‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg κ) h1
  have hdecomp : a - b₀ = (a - b) + κ • (1 : A) := by
    rw [hb]
    abel
  have h := norm_add_le (a - b) (κ • (1 : A))
  rw [← hdecomp] at h
  linarith

open scoped Classical in
/-- An element of trace zero is approximated by combinations of translations whose
coefficient at the identity vanishes. -/
theorem exists_translationSum_norm_sub_lt {a : ReducedGroupCStar G}
    (hτa : canonicalFaithfulTracialState G a = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (γ : Fin m → G), (∀ i, γ i = 1 → c i = 0) ∧
      ‖a - ∑ i : Fin m, c i • reducedLeftRegular G (γ i)‖ < 2 * δ := by
  obtain ⟨m, c, γ, hab⟩ := exists_translationSum_approx G a.2 hδ
  rw [← coe_sub_translationSum G a c γ, norm_coe_reducedGroupCStar] at hab
  have hκ := norm_canonicalCoefficientAtOne_lt G hτa hab
  rw [canonicalCoefficientAtOne_translationSum] at hκ
  exact ⟨m, fun i ↦ if γ i = 1 then 0 else c i, γ, fun i hi ↦ if_pos hi,
    norm_sub_lt_two_mul_of_eq_add_smul_one (norm_one_le_one G) hab
      (translationSum_eq_add_smul_one G c γ) hκ⟩

/-! ## The estimate -/

/-- Enough averaging elements make `2 r / √n` small. -/
theorem exists_nat_two_mul_div_sqrt_le (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ 2 * r / Real.sqrt n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * r / δ) ^ 2)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hn
  have hs : 2 * r / δ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn.le
  refine ⟨n, by exact_mod_cast hnpos, ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hnpos)]
  exact ((div_le_iff₀ hδ).mp hs).trans_eq (mul_comm _ _)

/-- `P_C b P_C = 0` for a combination `b` without identity term, if `C` is moved off
itself by the other translations in `b`. -/
theorem subsetProjection_conj_coe_translationSum_eq_zero {C : Set G} {m : ℕ}
    {c : Fin m → ℂ} {γ : Fin m → G} (hc : ∀ i, γ i = 1 → c i = 0)
    (hC : ∀ i, γ i ≠ 1 → Disjoint (γ i • C) C) :
    subsetProjection G C *
        ((∑ i : Fin m, c i • reducedLeftRegular G (γ i) : ReducedGroupCStar G) :
          GroupHilbert G →L[ℂ] GroupHilbert G) *
        subsetProjection G C = 0 := by
  rw [coe_translationSum]
  refine subsetProjection_conj_translationSum_eq_zero G c γ fun i ↦ ?_
  by_cases hγ : γ i = 1
  · exact Or.inl (hc i hγ)
  · exact Or.inr (hC i hγ)

/-- Replacing `a` by `b` changes the norm of an average by at most `‖a - b‖`. -/
theorem norm_reducedAverage_le_add (a b : ReducedGroupCStar G) {n : ℕ} (hn : 0 < n)
    (g : Fin n → G) :
    ‖(n : ℂ)⁻¹ • ∑ i : Fin n,
        reducedLeftRegular G (g i) * a * star (reducedLeftRegular G (g i))‖
      ≤ ‖a - b‖ + ‖(n : ℂ)⁻¹ • ∑ i : Fin n,
        reducedLeftRegular G (g i) * b * star (reducedLeftRegular G (g i))‖ := by
  have hsum : ∑ i : Fin n,
        reducedLeftRegular G (g i) * a * star (reducedLeftRegular G (g i))
      = ∑ i : Fin n,
          reducedLeftRegular G (g i) * (a - b) * star (reducedLeftRegular G (g i))
        + ∑ i : Fin n,
          reducedLeftRegular G (g i) * b * star (reducedLeftRegular G (g i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← mul_add, sub_add_cancel]
  rw [hsum, smul_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_reducedAverage_le G (a - b) hn g) le_rfl)

/-- **Powers' averaging estimate follows from the Powers property.**

This is component (C) of `Analysis/PowersAveraging`, reduced to combinatorics.
Everything analytic is discharged. -/
theorem powersAveragingEstimate_of_powersProperty (h : PowersProperty G) :
    PowersAveragingEstimate G := by
  classical
  intro a hτa ε hε
  have hδ : 0 < ε / 4 := by positivity
  -- Approximate `a` by a finite combination of translations without identity term.
  obtain ⟨m, c, γ, hc, hab⟩ := exists_translationSum_norm_sub_lt G hτa hδ
  -- Choose the number of averaging elements.
  obtain ⟨n, hn, hgain⟩ := exists_nat_two_mul_div_sqrt_le
    ‖∑ i : Fin m, c i • reducedLeftRegular G (γ i)‖ hδ
  -- The Powers property, at the support of the combination.
  obtain ⟨C, D, g, hdisj, hunion, hFC, hgD⟩ :=
    h ((Finset.univ.image γ).erase 1) (Finset.notMem_erase 1 _) n hn
  have hPaP := subsetProjection_conj_coe_translationSum_eq_zero G (C := C) hc
    fun i hi ↦ hFC (γ i) (Finset.mem_erase.mpr
      ⟨hi, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  -- The estimate on the combination, and the contraction on the difference.
  have hest := norm_reducedAverage_le_of_partition G _ hdisj hunion hPaP hn g hgD
  refine ⟨n, g, hn, ?_⟩
  exact ((norm_reducedAverage_le_add G a _ hn g).trans
    (add_le_add hab.le (hest.trans hgain))).trans (by linarith)

end

end ReducedGroupCStarTrace
end GroupApproximation

open GroupApproximation.ReducedGroupCStarTrace

#audit_axioms norm_reducedAverage_le
#audit_axioms canonicalCoefficientAtOne_reducedLeftRegular
#audit_axioms subsetProjection_conj_translationSum_eq_zero
#audit_axioms coe_translationSum
#audit_axioms powersAveragingEstimate_of_powersProperty
