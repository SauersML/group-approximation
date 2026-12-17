/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.KazhdanOrthogonal
public import SoficSectionConjecture.Library.Sofic.Sofic

/-!
# Finite permutation representations
-/

@[expose] public noncomputable section

namespace GroupApproximation
namespace KazhdanFiniteModel

open scoped symmDiff
open KazhdanOrthogonal

universe u v

variable {G : Type u} [Group G]
variable {Y : Type v} [Fintype Y]

omit [Group G] in
/-- Squared norm of a sum, in the form used to transfer displacement bounds
between nearby finite-model trajectories. -/
theorem norm_add_sq_le_two
    {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hnorm := norm_add_le x y
  have hright : 0 ≤ ‖x‖ + ‖y‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq := (sq_le_sq₀ (norm_nonneg _) hright).2 hnorm
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- The orthogonal operator on `ℓ²(Y)` induced by a permutation of `Y`. -/
noncomputable def permutationOperator (p : Equiv.Perm Y) :
    EuclideanSpace ℝ Y ≃ₗᵢ[ℝ] EuclideanSpace ℝ Y :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

@[simp] theorem permutationOperator_apply (p : Equiv.Perm Y)
    (x : EuclideanSpace ℝ Y) (y : Y) :
    permutationOperator p x y = x (p.symm y) := rfl

@[simp] theorem permutationOperator_one :
    permutationOperator (1 : Equiv.Perm Y) = 1 := by
  ext x y
  change x ((1 : Equiv.Perm Y).symm y) = x y
  rw [show (1 : Equiv.Perm Y).symm = 1 by rfl]
  rfl

@[simp] theorem permutationOperator_mul (p q : Equiv.Perm Y) :
    permutationOperator (p * q) = permutationOperator p * permutationOperator q := by
  ext x y
  change x ((p * q).symm y) = x (q.symm (p.symm y))
  rw [show (p * q).symm = q.symm * p.symm by rfl]
  rfl

/-- The constant vector with prescribed value. -/
noncomputable def constantVector (c : ℝ) : EuclideanSpace ℝ Y :=
  WithLp.toLp 2 fun _ ↦ c

omit [Fintype Y] in
@[simp] theorem constantVector_apply (c : ℝ) (y : Y) :
    constantVector c y = c := rfl

/-- Permutation operators fix constant vectors. -/
@[simp] theorem permutationOperator_constantVector
    (p : Equiv.Perm Y) (c : ℝ) :
    permutationOperator p (constantVector c) = constantVector c := by
  ext y
  rfl

section

variable [DecidableEq Y]

/-- The characteristic vector of a finite subset, regarded as a vector in
`ℓ²(Y)`. -/
noncomputable def indicator (U : Finset Y) : EuclideanSpace ℝ Y := by
  exact WithLp.toLp 2 fun y ↦ if y ∈ U then 1 else 0

omit [Fintype Y] in
@[simp] theorem indicator_apply (U : Finset Y) (y : Y) :
    indicator U y = if y ∈ U then 1 else 0 := by
  rfl

/-- Permuting a characteristic vector gives the characteristic vector of
the permuted set. -/
theorem permutationOperator_indicator (p : Equiv.Perm Y) (U : Finset Y) :
    permutationOperator p (indicator U) = indicator (U.map p.toEmbedding) := by
  classical
  ext y
  simp [permutationOperator_apply, indicator_apply]

/-- The squared `ℓ²` norm of a characteristic vector is the cardinality of
its support. -/
theorem norm_indicator_sq (U : Finset Y) :
    ‖indicator U‖ ^ 2 = (U.card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [indicator_apply]

/-- The squared distance between two characteristic vectors counts their
symmetric difference. -/
theorem norm_indicator_sub_sq (U V : Finset Y) :
    ‖indicator U - indicator V‖ ^ 2 = ((U ∆ V).card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  classical
  rw [show ((U ∆ V).card : ℝ) =
      ∑ y : Y, if y ∈ U ∆ V then 1 else 0 by simp]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hyU : y ∈ U <;> by_cases hyV : y ∈ V <;>
    simp [indicator_apply, Finset.mem_symmDiff, hyU, hyV]

/-- The displacement of a characteristic vector under a permutation counts
the symmetric difference between the set and its image. -/
theorem norm_permutationOperator_indicator_sub_sq
    (p : Equiv.Perm Y) (U : Finset Y) :
    ‖permutationOperator p (indicator U) - indicator U‖ ^ 2 =
      (((U.map p.toEmbedding) ∆ U).card : ℝ) := by
  rw [permutationOperator_indicator, norm_indicator_sub_sq]

/-- Images of a set under two permutations can differ only through images
of points where the permutations disagree. -/
theorem symmDiff_image_subset_disagreement_images
    (p q : Equiv.Perm Y) (U : Finset Y) :
    (U.map p.toEmbedding) ∆ (U.map q.toEmbedding) ⊆
      (hammingDisagreement p q).map p.toEmbedding ∪
        (hammingDisagreement p q).map q.toEmbedding := by
  intro y hy
  rw [Finset.mem_symmDiff] at hy
  rcases hy with ⟨hp, hnq⟩ | ⟨hq, hnp⟩
  · rw [Finset.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    apply Finset.mem_union_left
    rw [Finset.mem_map]
    refine ⟨x, (mem_hammingDisagreement p q x).2 ?_, rfl⟩
    intro heq
    apply hnq
    exact Finset.mem_map.mpr ⟨x, hx, heq.symm⟩
  · rw [Finset.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    apply Finset.mem_union_right
    rw [Finset.mem_map]
    refine ⟨x, (mem_hammingDisagreement p q x).2 ?_, rfl⟩
    intro heq
    apply hnp
    exact Finset.mem_map.mpr ⟨x, hx, heq⟩

/-- Symmetric difference of images is at most twice the permutation
disagreement set. -/
theorem card_symmDiff_images_le_two_mul_disagreement
    (p q : Equiv.Perm Y) (U : Finset Y) :
    ((U.map p.toEmbedding) ∆ (U.map q.toEmbedding)).card ≤
      2 * (hammingDisagreement p q).card := by
  calc
    ((U.map p.toEmbedding) ∆ (U.map q.toEmbedding)).card ≤
        ((hammingDisagreement p q).map p.toEmbedding ∪
          (hammingDisagreement p q).map q.toEmbedding).card :=
      Finset.card_le_card (symmDiff_image_subset_disagreement_images p q U)
    _ ≤ ((hammingDisagreement p q).map p.toEmbedding).card +
        ((hammingDisagreement p q).map q.toEmbedding).card :=
      Finset.card_union_le _ _
    _ = 2 * (hammingDisagreement p q).card := by
      simp only [Finset.card_map]
      omega

/-- Hamming disagreement controls the squared `ℓ²` error made by replacing
one permutation operator with another on a characteristic vector. -/
theorem norm_permutationOperators_indicator_sub_sq_le
    (p q : Equiv.Perm Y) (U : Finset Y) :
    ‖permutationOperator p (indicator U) -
        permutationOperator q (indicator U)‖ ^ 2 ≤
      2 * (hammingDisagreement p q).card := by
  rw [permutationOperator_indicator, permutationOperator_indicator,
    norm_indicator_sub_sq]
  exact_mod_cast card_symmDiff_images_le_two_mul_disagreement p q U

/-- The characteristic vector after subtracting its global mean. -/
noncomputable def centeredIndicator (U : Finset Y) : EuclideanSpace ℝ Y :=
  indicator U - ((U.card : ℝ) / Fintype.card Y) • constantVector 1

@[simp] theorem centeredIndicator_apply (U : Finset Y) (y : Y) :
    centeredIndicator U y =
      (if y ∈ U then 1 else 0) - (U.card : ℝ) / Fintype.card Y := by
  simp [centeredIndicator]

/-- Centering also cancels when comparing two permutation operators. -/
theorem permutationOperators_centeredIndicator_sub
    (p q : Equiv.Perm Y) (U : Finset Y) :
    permutationOperator p (centeredIndicator U) -
        permutationOperator q (centeredIndicator U) =
      permutationOperator p (indicator U) -
        permutationOperator q (indicator U) := by
  simp [centeredIndicator, map_sub, map_smul]

/-- Exact variance formula for a centered characteristic vector. -/
theorem norm_centeredIndicator_sq (hY : Nonempty Y) (U : Finset Y) :
    ‖centeredIndicator U‖ ^ 2 =
      (U.card : ℝ) * (1 - (U.card : ℝ) / Fintype.card Y) := by
  haveI := hY
  rw [EuclideanSpace.real_norm_sq_eq]
  let a : ℝ := (U.card : ℝ) / Fintype.card Y
  have hpoint (y : Y) :
      (centeredIndicator U y) ^ 2 =
        if y ∈ U then (1 - a) ^ 2 else a ^ 2 := by
    by_cases hy : y ∈ U <;> simp [centeredIndicator_apply, a, hy]
  simp_rw [hpoint]
  have hcardNat : 0 < Fintype.card Y := Fintype.card_pos
  have hcard : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast hcardNat.ne'
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hfilterU : (Finset.univ.filter fun y : Y ↦ y ∈ U) = U := by
    ext y
    simp
  rw [hfilterU]
  change (U.card : ℝ) * (1 - a) ^ 2 +
      ((Finset.univ.filter fun y : Y ↦ y ∉ U).card : ℝ) * a ^ 2 =
        (U.card : ℝ) * (1 - (U.card : ℝ) / Fintype.card Y)
  have hcomplement : (Finset.univ.filter fun y : Y ↦ y ∉ U).card =
      Fintype.card Y - U.card := by
    rw [← Finset.card_compl]
    congr
    ext y
    simp
  rw [hcomplement]
  have hUle : U.card ≤ Fintype.card Y := Finset.card_le_univ U
  rw [Nat.cast_sub hUle]
  dsimp [a]
  field_simp
  ring

/-- Centered characteristic vectors have normalized squared norm at most
one, uniformly over the finite model and the subset. -/
theorem norm_centeredIndicator_sq_div_card_le_one (hY : Nonempty Y)
    (U : Finset Y) :
    ‖centeredIndicator U‖ ^ 2 / Fintype.card Y ≤ 1 := by
  haveI := hY
  rw [norm_centeredIndicator_sq hY]
  have hcardNat : 0 < Fintype.card Y := Fintype.card_pos
  have hcard : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hcardNat
  have hUleNat : U.card ≤ Fintype.card Y := Finset.card_le_univ U
  have hUle : (U.card : ℝ) ≤ Fintype.card Y := by exact_mod_cast hUleNat
  have hdensityNonneg : (0 : ℝ) ≤ (U.card : ℝ) / Fintype.card Y := by
    positivity
  have hdensityLe : (U.card : ℝ) / Fintype.card Y ≤ 1 := by
    exact (div_le_one hcard).2 hUle
  have hrewrite :
      (U.card : ℝ) * (1 - (U.card : ℝ) / Fintype.card Y) /
          Fintype.card Y =
        ((U.card : ℝ) / Fintype.card Y) *
          (1 - (U.card : ℝ) / Fintype.card Y) := by
    field_simp
  rw [hrewrite]
  nlinarith [sq_nonneg ((U.card : ℝ) / Fintype.card Y)]

end

section SoficNormalization

variable {M : FiniteModel}

/-- Normalized Hilbert error is bounded by twice normalized Hamming error. -/
theorem normalized_norm_permutationOperators_indicator_sub_sq_le
    (hM : Nonempty M) (p q : Equiv.Perm M) (U : Finset M) :
    ‖permutationOperator p (indicator U) -
        permutationOperator q (indicator U)‖ ^ 2 / Fintype.card M ≤
      2 * hammingDistance M p q := by
  haveI := hM
  have h := norm_permutationOperators_indicator_sub_sq_le p q U
  have hcardNat : 0 < Fintype.card M := Fintype.card_pos
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast hcardNat
  rw [hammingDistance]
  calc
    ‖permutationOperator p (indicator U) -
        permutationOperator q (indicator U)‖ ^ 2 / Fintype.card M ≤
        (2 * (hammingDisagreement p q).card : ℝ) / Fintype.card M :=
      div_le_div_of_nonneg_right h hcard.le
    _ = 2 * (((hammingDisagreement p q).card : ℝ) /
        Fintype.card M) := by ring

/-- The same normalized Hamming control for centered characteristic
vectors. -/
theorem normalized_norm_permutationOperators_centeredIndicator_sub_sq_le
    (hM : Nonempty M) (p q : Equiv.Perm M) (U : Finset M) :
    ‖permutationOperator p (centeredIndicator U) -
        permutationOperator q (centeredIndicator U)‖ ^ 2 /
        Fintype.card M ≤
      2 * hammingDistance M p q := by
  rw [permutationOperators_centeredIndicator_sub]
  exact normalized_norm_permutationOperators_indicator_sub_sq_le hM p q U

/-- Approximate multiplicativity in a sofic approximation gives uniformly
vanishing normalized Hilbert error on every centered characteristic vector.
The subset may vary arbitrarily with the approximation index. -/
theorem sofic_multiplication_hilbert_error_eventually
    (A : SoficApproximation G) (g h : G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ U : Finset (A.model n),
      ‖permutationOperator (A.map n (g * h)) (centeredIndicator U) -
          permutationOperator (A.map n g * A.map n h)
            (centeredIndicator U)‖ ^ 2 /
          Fintype.card (A.model n) < δ := by
  obtain ⟨Nerr, hNerr⟩ :=
    A.asymptoticallyMultiplicative g h (δ / 2) (half_pos hδ)
  obtain ⟨Ncard, hNcard⟩ := A.card_tendsToInfinity 1
  refine ⟨max Nerr Ncard, fun n hn U ↦ ?_⟩
  have hnerr : Nerr ≤ n := (le_max_left _ _).trans hn
  have hncard : Ncard ≤ n := (le_max_right _ _).trans hn
  have hcard : 0 < Fintype.card (A.model n) := by
    have := hNcard n hncard
    omega
  have hmodel : Nonempty (A.model n) := Fintype.card_pos_iff.mp hcard
  letI := hmodel
  have hbound :=
    normalized_norm_permutationOperators_centeredIndicator_sub_sq_le hmodel
      (A.map n (g * h)) (A.map n g * A.map n h) U
  have herr := hNerr n hnerr
  exact hbound.trans_lt (by linarith)

/-- A sofic approximation also respects the `g⁻¹h` displacement permutation:
the assigned permutation approaches `(map g)⁻¹ * map h`. -/
theorem sofic_inv_mul_close_eventually (A : SoficApproximation G)
    (g h : G) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      hammingDistance (A.model n) (A.map n (g⁻¹ * h))
        ((A.map n g)⁻¹ * A.map n h) < ε := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨Nmul, hNmul⟩ :=
    A.asymptoticallyMultiplicative g⁻¹ h (ε / 3) hthird
  obtain ⟨Ninv, hNinv⟩ :=
    A.asymptoticallyMultiplicative g⁻¹ g (ε / 3) hthird
  obtain ⟨None, hNone⟩ := A.map_one_close (ε / 3) hthird
  refine ⟨max Nmul (max Ninv None), fun n hn ↦ ?_⟩
  have hnmul : Nmul ≤ n := by omega
  have hninv : Ninv ≤ n := by omega
  have hnone : None ≤ n := by omega
  have hmul := hNmul n hnmul
  have hinvMul := hNinv n hninv
  have hone := hNone n hnone
  simp only [inv_mul_cancel] at hinvMul
  have hinv : hammingDistance (A.model n) (A.map n g⁻¹)
      (A.map n g)⁻¹ < 2 * (ε / 3) := by
    have htri := hammingDistance_triangle (A.model n)
      (A.map n g⁻¹ * A.map n g) (A.map n 1) 1
    have hprod : hammingDistance (A.model n) (A.map n g⁻¹ * A.map n g) 1 <
        2 * (ε / 3) := by
      rw [hammingDistance_comm] at hinvMul
      linarith
    calc
      hammingDistance (A.model n) (A.map n g⁻¹) (A.map n g)⁻¹ =
          hammingDistance (A.model n)
            (A.map n g⁻¹ * A.map n g) ((A.map n g)⁻¹ * A.map n g) := by
        rw [hammingDistance_right_invariant]
      _ = hammingDistance (A.model n)
          (A.map n g⁻¹ * A.map n g) 1 := by simp
      _ < 2 * (ε / 3) := hprod
  have hright : hammingDistance (A.model n)
      (A.map n g⁻¹ * A.map n h) ((A.map n g)⁻¹ * A.map n h) <
      2 * (ε / 3) := by
    rw [hammingDistance_right_invariant]
    exact hinv
  have htri := hammingDistance_triangle (A.model n)
    (A.map n (g⁻¹ * h)) (A.map n g⁻¹ * A.map n h)
    ((A.map n g)⁻¹ * A.map n h)
  linarith

/-- The normalized Hilbert multiplicativity error is eventually uniform on
every prescribed finite multiplication table. -/
theorem sofic_multiplication_hilbert_error_on_finset_eventually
    (A : SoficApproximation G) (F : Finset G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g ∈ F, ∀ h ∈ F,
      ∀ U : Finset (A.model n),
        ‖permutationOperator (A.map n (g * h)) (centeredIndicator U) -
            permutationOperator (A.map n g * A.map n h)
              (centeredIndicator U)‖ ^ 2 /
            Fintype.card (A.model n) < δ := by
  obtain ⟨N, hN⟩ := eventually_finset (F.product F)
    (fun p n ↦ ∀ U : Finset (A.model n),
      ‖permutationOperator (A.map n (p.1 * p.2)) (centeredIndicator U) -
          permutationOperator (A.map n p.1 * A.map n p.2)
            (centeredIndicator U)‖ ^ 2 /
          Fintype.card (A.model n) < δ) (by
      intro p hp
      exact sofic_multiplication_hilbert_error_eventually
        A p.1 p.2 δ hδ)
  refine ⟨N, fun n hn g hg h hh U ↦ ?_⟩
  exact hN n hn (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩) U

/-- Normalized matrix coefficient of a centered characteristic vector under
one permutation. -/
noncomputable def normalizedPermutationCorrelation (M : FiniteModel)
    (U : Finset M) (p : Equiv.Perm M) : ℝ :=
  inner ℝ (centeredIndicator U)
      (permutationOperator p (centeredIndicator U)) /
    Fintype.card M

/-- Normalized matrix coefficient of a centered characteristic vector in one
finite permutation model. -/
noncomputable def normalizedCorrelation (M : FiniteModel)
    (τ : G → Equiv.Perm M) (U : Finset M) (g : G) : ℝ :=
  normalizedPermutationCorrelation M U (τ g)

/-- Normalized Gram coefficient between two translated centered
characteristic vectors. -/
noncomputable def normalizedGramCorrelation (M : FiniteModel)
    (τ : G → Equiv.Perm M) (U : Finset M) (g h : G) : ℝ :=
  inner ℝ (permutationOperator (τ g) (centeredIndicator U))
      (permutationOperator (τ h) (centeredIndicator U)) /
    Fintype.card M

omit [Group G] in
/-- A Gram coefficient is exactly the coefficient of the relative
permutation `(τ g)⁻¹ τ h`. -/
theorem normalizedGramCorrelation_eq_relative (M : FiniteModel)
    (τ : G → Equiv.Perm M) (U : Finset M) (g h : G) :
    normalizedGramCorrelation M τ U g h =
      inner ℝ (centeredIndicator U)
          (permutationOperator ((τ g)⁻¹ * τ h) (centeredIndicator U)) /
        Fintype.card M := by
  unfold normalizedGramCorrelation
  let x := centeredIndicator U
  have hop :
      permutationOperator (τ g)
          (permutationOperator ((τ g)⁻¹ * τ h) x) =
        permutationOperator (τ h) x := by
    have hcomp := congrArg
      (fun e : EuclideanSpace ℝ M ≃ₗᵢ[ℝ] EuclideanSpace ℝ M ↦ e x)
      (permutationOperator_mul (τ g) ((τ g)⁻¹ * τ h)).symm
    simpa using hcomp
  have hinner :
    inner ℝ (permutationOperator (τ g) x) (permutationOperator (τ h) x) =
      inner ℝ x (permutationOperator ((τ g)⁻¹ * τ h) x) := by
    rw [← hop]
    exact (permutationOperator (τ g)).inner_map_map _ _
  exact congrArg (fun r : ℝ ↦ r / Fintype.card M) hinner

omit [Group G] in
/-- Real Gram coefficients are symmetric. -/
theorem normalizedGramCorrelation_comm (M : FiniteModel)
    (τ : G → Equiv.Perm M) (U : Finset M) (g h : G) :
    normalizedGramCorrelation M τ U g h =
      normalizedGramCorrelation M τ U h g := by
  unfold normalizedGramCorrelation
  rw [real_inner_comm]

omit [Group G] in
/-- The squared norm of a finite combination of translated centered
indicators, normalized by the model size. -/
noncomputable def normalizedCombinationNormSq
    {I : Type*} (F : Finset I) (c : I → ℝ)
    (M : FiniteModel) (τ : G → Equiv.Perm M) (U : Finset M)
    (a : I → G) : ℝ :=
  ‖∑ i ∈ F, c i • permutationOperator (τ (a i)) (centeredIndicator U)‖ ^ 2 /
    Fintype.card M

omit [Group G] in
/-- The normalized squared norm is exactly the corresponding finite Gram
quadratic form. -/
theorem normalizedCombinationNormSq_eq_gram
    {I : Type*} (F : Finset I) (c : I → ℝ)
    (M : FiniteModel) (τ : G → Equiv.Perm M) (U : Finset M)
    (a : I → G) :
    normalizedCombinationNormSq F c M τ U a =
      ∑ i ∈ F, ∑ j ∈ F,
        c i * c j * normalizedGramCorrelation M τ U (a i) (a j) := by
  classical
  unfold normalizedCombinationNormSq normalizedGramCorrelation
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  ring

omit [Group G] in
/-- Every finite matrix of normalized Gram coefficients is positive
semidefinite. -/
theorem normalizedGramCorrelation_quadratic_nonneg
    {I : Type*} (F : Finset I) (c : I → ℝ)
    (M : FiniteModel) (τ : G → Equiv.Perm M) (U : Finset M)
    (a : I → G) :
    0 ≤ ∑ i ∈ F, ∑ j ∈ F,
      c i * c j * normalizedGramCorrelation M τ U (a i) (a j) := by
  rw [← normalizedCombinationNormSq_eq_gram]
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

omit [Group G] in
/-- Changing a permutation on a set of normalized Hamming size `d` changes
every normalized centered-indicator coefficient by at most `√(2d)`.  The
squared formulation avoids introducing square roots. -/
theorem abs_normalizedPermutationCorrelation_sub_sq_le
    (hM : Nonempty M) (U : Finset M) (p q : Equiv.Perm M) :
    |normalizedPermutationCorrelation M U p -
        normalizedPermutationCorrelation M U q| ^ 2 ≤
      2 * hammingDistance M p q := by
  let x := centeredIndicator U
  let d := permutationOperator p x - permutationOperator q x
  have hcardNat : 0 < Fintype.card M := Fintype.card_pos
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast hcardNat
  have hinner : |inner ℝ x d| ≤ ‖x‖ * ‖d‖ :=
    abs_real_inner_le_norm x d
  have hinnerSq : |inner ℝ x d| ^ 2 ≤ (‖x‖ * ‖d‖) ^ 2 := by
    have hright : 0 ≤ ‖x‖ * ‖d‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hleft : 0 ≤ |inner ℝ x d| := abs_nonneg _
    nlinarith
  haveI := hM
  have hx := norm_centeredIndicator_sq_div_card_le_one hM U
  have hd := normalized_norm_permutationOperators_centeredIndicator_sub_sq_le
    hM p q U
  change ‖d‖ ^ 2 / Fintype.card M ≤
      2 * hammingDistance M p q at hd
  have hquot :
      |inner ℝ x d| ^ 2 / (Fintype.card M : ℝ) ^ 2 ≤
        (‖x‖ ^ 2 / Fintype.card M) *
          (‖d‖ ^ 2 / Fintype.card M) := by
    calc
      |inner ℝ x d| ^ 2 / (Fintype.card M : ℝ) ^ 2 ≤
          (‖x‖ * ‖d‖) ^ 2 / (Fintype.card M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hinnerSq (sq_nonneg _)
      _ = (‖x‖ ^ 2 / Fintype.card M) *
          (‖d‖ ^ 2 / Fintype.card M) := by ring
  have hproduct :
      (‖x‖ ^ 2 / Fintype.card M) *
          (‖d‖ ^ 2 / Fintype.card M) ≤
        2 * hammingDistance M p q := by
    calc
      (‖x‖ ^ 2 / Fintype.card M) *
          (‖d‖ ^ 2 / Fintype.card M) ≤
          1 * (‖d‖ ^ 2 / Fintype.card M) := by
        exact mul_le_mul_of_nonneg_right hx
          (div_nonneg (sq_nonneg _) hcard.le)
      _ ≤ 1 * (2 * hammingDistance M p q) := by
        exact mul_le_mul_of_nonneg_left hd zero_le_one
      _ = 2 * hammingDistance M p q := one_mul _
  change
    |inner ℝ x (permutationOperator p x) / Fintype.card M -
        inner ℝ x (permutationOperator q x) / Fintype.card M| ^ 2 ≤
      2 * hammingDistance M p q
  rw [← sub_div, abs_div, abs_of_pos hcard, div_pow]
  have hrewrite :
      inner ℝ x (permutationOperator p x) -
          inner ℝ x (permutationOperator q x) = inner ℝ x d := by
    simp [d, inner_sub_right]
  rw [hrewrite]
  exact hquot.trans hproduct

/-- In a sofic approximation, the coefficient assigned to `g⁻¹h`
approaches the Gram coefficient of the vectors translated by `g` and `h`.
This is the concrete bridge from approximate actions to a positive-definite
limiting function. -/
theorem sofic_relative_correlation_approaches_gram_eventually
    (A : SoficApproximation G) (U : ∀ n, Finset (A.model n))
    (g h : G) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      |normalizedCorrelation (A.model n) (A.map n) (U n) (g⁻¹ * h) -
          normalizedGramCorrelation (A.model n) (A.map n) (U n) g h| < ε := by
  have hhalf : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨Nclose, hNclose⟩ :=
    sofic_inv_mul_close_eventually A g h (ε ^ 2 / 2) hhalf
  obtain ⟨Ncard, hNcard⟩ := A.card_tendsToInfinity 1
  refine ⟨max Nclose Ncard, fun n hn ↦ ?_⟩
  have hnclose : Nclose ≤ n := (le_max_left _ _).trans hn
  have hncard : Ncard ≤ n := (le_max_right _ _).trans hn
  have hcard : 0 < Fintype.card (A.model n) := by
    have := hNcard n hncard
    omega
  have hmodel : Nonempty (A.model n) := Fintype.card_pos_iff.mp hcard
  letI := hmodel
  have hclose := hNclose n hnclose
  have hsquare := abs_normalizedPermutationCorrelation_sub_sq_le hmodel
    (U n) (A.map n (g⁻¹ * h)) ((A.map n g)⁻¹ * A.map n h)
  have hsquare' :
      |normalizedCorrelation (A.model n) (A.map n) (U n) (g⁻¹ * h) -
          normalizedGramCorrelation (A.model n) (A.map n) (U n) g h| ^ 2 ≤
        2 * hammingDistance (A.model n) (A.map n (g⁻¹ * h))
          ((A.map n g)⁻¹ * A.map n h) := by
    rw [normalizedCorrelation,
      normalizedGramCorrelation_eq_relative,
      normalizedPermutationCorrelation]
    exact hsquare
  have habs :
      0 ≤ |normalizedCorrelation (A.model n) (A.map n) (U n) (g⁻¹ * h) -
          normalizedGramCorrelation (A.model n) (A.map n) (U n) g h| :=
    abs_nonneg _
  nlinarith

omit [Group G] in
/-- Every normalized centered-indicator coefficient lies in `[-1,1]`, even
for an empty finite model. -/
theorem abs_normalizedPermutationCorrelation_le_one (M : FiniteModel)
    (U : Finset M) (p : Equiv.Perm M) :
    |normalizedPermutationCorrelation M U p| ≤ 1 := by
  by_cases hcard : Fintype.card M = 0
  · haveI : IsEmpty M := Fintype.card_eq_zero_iff.mp hcard
    simp [normalizedPermutationCorrelation]
  · have hcardNat : 0 < Fintype.card M := Nat.pos_of_ne_zero hcard
    have hmodel : Nonempty M := Fintype.card_pos_iff.mp hcardNat
    letI := hmodel
    have hcardReal : (0 : ℝ) < Fintype.card M := by exact_mod_cast hcardNat
    have hinner := abs_real_inner_le_norm (centeredIndicator U)
      (permutationOperator p (centeredIndicator U))
    rw [(permutationOperator p).norm_map] at hinner
    have hnorm := norm_centeredIndicator_sq_div_card_le_one hmodel U
    rw [normalizedPermutationCorrelation, abs_div, abs_of_pos hcardReal]
    calc
      |inner ℝ (centeredIndicator U)
          (permutationOperator p (centeredIndicator U))| /
          Fintype.card M ≤
        (‖centeredIndicator U‖ * ‖centeredIndicator U‖) /
          Fintype.card M :=
        div_le_div_of_nonneg_right hinner hcardReal.le
      _ = ‖centeredIndicator U‖ ^ 2 / Fintype.card M := by ring
      _ ≤ 1 := hnorm

omit [Group G] in
/-- Every normalized model coefficient lies in `[-1,1]`. -/
theorem abs_normalizedCorrelation_le_one (M : FiniteModel)
    (τ : G → Equiv.Perm M) (U : Finset M) (g : G) :
    |normalizedCorrelation M τ U g| ≤ 1 := by
  exact abs_normalizedPermutationCorrelation_le_one M U (τ g)

/-- Hyperreal matrix coefficient of a sequence of finite models. -/
noncomputable def correlationHyperreal (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g : G) : Hyperreal :=
  Hyperreal.ofSeq fun n ↦ normalizedCorrelation (A.model n) (A.map n) (U n) g

/-- Hyperreal Gram coefficient of the two translated vectors. -/
noncomputable def gramCorrelationHyperreal (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g h : G) : Hyperreal :=
  Hyperreal.ofSeq fun n ↦
    normalizedGramCorrelation (A.model n) (A.map n) (U n) g h

/-- Taking a hyperreal class of a real sequence, bundled as a ring
homomorphism. -/
noncomputable def ofSeqRingHom : (ℕ → ℝ) →+* Hyperreal :=
  { toFun := Hyperreal.ofSeq
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }

@[simp] theorem ofSeqRingHom_apply (f : ℕ → ℝ) :
    ofSeqRingHom f = Hyperreal.ofSeq f := rfl

/-- The coefficient hyperreal is finite, so taking its standard part is
mathematically legitimate. -/
theorem correlationHyperreal_finite (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g : G) :
    0 ≤ ArchimedeanClass.mk (correlationHyperreal A U g) := by
  apply ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean
    Hyperreal.coeRingHom (r := (-1 : ℝ)) (s := (1 : ℝ))
  · change Hyperreal.ofSeq (fun _ : ℕ ↦ (-1 : ℝ)) ≤
      Hyperreal.ofSeq (fun n ↦
        normalizedCorrelation (A.model n) (A.map n) (U n) g)
    rw [Hyperreal.ofSeq_le_ofSeq]
    exact Filter.Eventually.of_forall fun n ↦
      (abs_le.mp
        (abs_normalizedCorrelation_le_one (A.model n) (A.map n) (U n) g)).1
  · change Hyperreal.ofSeq (fun n ↦
        normalizedCorrelation (A.model n) (A.map n) (U n) g) ≤
      Hyperreal.ofSeq (fun _ : ℕ ↦ (1 : ℝ))
    rw [Hyperreal.ofSeq_le_ofSeq]
    exact Filter.Eventually.of_forall fun n ↦
      (abs_le.mp
        (abs_normalizedCorrelation_le_one (A.model n) (A.map n) (U n) g)).2

/-- Gram-coefficient hyperreals are finite. -/
theorem gramCorrelationHyperreal_finite (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g h : G) :
    0 ≤ ArchimedeanClass.mk (gramCorrelationHyperreal A U g h) := by
  apply ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean
    Hyperreal.coeRingHom (r := (-1 : ℝ)) (s := (1 : ℝ))
  · change Hyperreal.ofSeq (fun _ : ℕ ↦ (-1 : ℝ)) ≤
      Hyperreal.ofSeq (fun n ↦
        normalizedGramCorrelation (A.model n) (A.map n) (U n) g h)
    rw [Hyperreal.ofSeq_le_ofSeq]
    exact Filter.Eventually.of_forall fun n ↦ by
      rw [normalizedGramCorrelation_eq_relative]
      exact (abs_le.mp (abs_normalizedPermutationCorrelation_le_one
        (A.model n) (U n) ((A.map n g)⁻¹ * A.map n h))).1
  · change Hyperreal.ofSeq (fun n ↦
        normalizedGramCorrelation (A.model n) (A.map n) (U n) g h) ≤
      Hyperreal.ofSeq (fun _ : ℕ ↦ (1 : ℝ))
    rw [Hyperreal.ofSeq_le_ofSeq]
    exact Filter.Eventually.of_forall fun n ↦ by
      rw [normalizedGramCorrelation_eq_relative]
      exact (abs_le.mp (abs_normalizedPermutationCorrelation_le_one
        (A.model n) (U n) ((A.map n g)⁻¹ * A.map n h))).2

/-- Hyperreal Gram coefficients are symmetric. -/
theorem gramCorrelationHyperreal_comm (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g h : G) :
    gramCorrelationHyperreal A U g h = gramCorrelationHyperreal A U h g := by
  apply congrArg Hyperreal.ofSeq
  funext n
  exact normalizedGramCorrelation_comm (A.model n) (A.map n) (U n) g h

/-- The difference between the relative sofic coefficient and the
corresponding Gram coefficient converges to zero. -/
theorem correlation_sub_gram_tendsto_zero (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g h : G) :
    Filter.Tendsto
      (fun n ↦ normalizedCorrelation (A.model n) (A.map n) (U n) (g⁻¹ * h) -
        normalizedGramCorrelation (A.model n) (A.map n) (U n) g h)
      Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ :=
    sofic_relative_correlation_approaches_gram_eventually A U g h ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [dist_zero_right, Real.norm_eq_abs] using hN n hn

/-- The relative coefficient and Gram coefficient differ by a hyperreal of
strictly positive Archimedean class, i.e. by an infinitesimal. -/
theorem correlationHyperreal_sub_gram_mk_pos
    (A : SoficApproximation G) (U : ∀ n, Finset (A.model n)) (g h : G) :
    0 < ArchimedeanClass.mk
      (correlationHyperreal A U (g⁻¹ * h) - gramCorrelationHyperreal A U g h) := by
  change 0 < ArchimedeanClass.mk (Hyperreal.ofSeq (fun n ↦
    normalizedCorrelation (A.model n) (A.map n) (U n) (g⁻¹ * h) -
      normalizedGramCorrelation (A.model n) (A.map n) (U n) g h))
  apply Hyperreal.archimedeanClassMk_pos_of_tendsto
  rw [Hyperreal.tendsto_ofSeq]
  exact (correlation_sub_gram_tendsto_zero A U g h).mono_left
    Nat.hyperfilter_le_atTop

/-- Standard-part correlation associated to a sequence of subsets in a
sofic approximation. -/
noncomputable def limitingCorrelation (A : SoficApproximation G)
    (U : ∀ n, Finset (A.model n)) (g : G) : ℝ :=
  ArchimedeanClass.stdPart (correlationHyperreal A U g)

/-- The limiting relative correlation is the standard part of the Gram
coefficient hyperreal. -/
theorem limitingCorrelation_inv_mul_eq_stdPart_gram
    (A : SoficApproximation G) (U : ∀ n, Finset (A.model n)) (g h : G) :
    limitingCorrelation A U (g⁻¹ * h) =
      ArchimedeanClass.stdPart (gramCorrelationHyperreal A U g h) := by
  have hc := correlationHyperreal_finite A U (g⁻¹ * h)
  have hg := gramCorrelationHyperreal_finite A U g h
  have hsmall := correlationHyperreal_sub_gram_mk_pos A U g h
  have hzero : ArchimedeanClass.stdPart
      (correlationHyperreal A U (g⁻¹ * h) - gramCorrelationHyperreal A U g h) = 0 :=
    ArchimedeanClass.stdPart_eq_zero.mpr
      hsmall.ne'
  have hsub := ArchimedeanClass.stdPart_sub hc hg
  rw [hzero] at hsub
  unfold limitingCorrelation
  exact sub_eq_zero.mp hsub.symm

/-- Limiting relative correlations are symmetric. -/
theorem limitingCorrelation_inv_mul_comm
    (A : SoficApproximation G) (U : ∀ n, Finset (A.model n)) (g h : G) :
    limitingCorrelation A U (g⁻¹ * h) =
      limitingCorrelation A U (h⁻¹ * g) := by
  rw [limitingCorrelation_inv_mul_eq_stdPart_gram A U g h,
    limitingCorrelation_inv_mul_eq_stdPart_gram A U h g,
    gramCorrelationHyperreal_comm A U g h]

/-- A real number embedded in the hyperreals is finite. -/
theorem hyperreal_coe_finite (r : ℝ) :
    0 ≤ ArchimedeanClass.mk (r : Hyperreal) := by
  apply ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean
    Hyperreal.coeRingHom (r := r - 1) (s := r + 1)
  · simp
  · simp

/-- Finite hyperreals are closed under addition. -/
theorem hyperreal_add_finite {x y : Hyperreal}
    (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) :
    0 ≤ ArchimedeanClass.mk (x + y) := by
  exact (le_min hx hy).trans (ArchimedeanClass.min_le_mk_add x y)

/-- Finite hyperreals are closed under multiplication. -/
theorem hyperreal_mul_finite {x y : Hyperreal}
    (hx : 0 ≤ ArchimedeanClass.mk x)
    (hy : 0 ≤ ArchimedeanClass.mk y) :
    0 ≤ ArchimedeanClass.mk (x * y) := by
  rw [ArchimedeanClass.mk_mul]
  exact add_nonneg hx hy

/-- A finite sum of finite hyperreals is finite. -/
theorem hyperreal_finset_sum_finite {I : Type*} (F : Finset I)
    (x : I → Hyperreal)
    (hx : ∀ i ∈ F, 0 ≤ ArchimedeanClass.mk (x i)) :
    0 ≤ ArchimedeanClass.mk (∑ i ∈ F, x i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
      rw [Finset.sum_insert ha]
      exact hyperreal_add_finite (hx a (by simp))
        (ih fun i hi ↦ hx i (by simp [hi]))

/-- Standard part commutes with a finite sum of finite hyperreals. -/
theorem stdPart_finset_sum {I : Type*} (F : Finset I)
    (x : I → Hyperreal)
    (hx : ∀ i ∈ F, 0 ≤ ArchimedeanClass.mk (x i)) :
    ArchimedeanClass.stdPart (∑ i ∈ F, x i) =
      ∑ i ∈ F, ArchimedeanClass.stdPart (x i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ArchimedeanClass.stdPart_add (hx a (by simp))
          (hyperreal_finset_sum_finite F x fun i hi ↦ hx i (by simp [hi])),
        ih fun i hi ↦ hx i (by simp [hi])]

/-- Standard positive-definiteness for a real-valued function on a group,
expressed using all finite real quadratic forms. -/
def IsPositiveDefinite (f : G → ℝ) : Prop :=
  (∀ g h : G, f (g⁻¹ * h) = f (h⁻¹ * g)) ∧
    ∀ (F : Finset G) (c : G → ℝ),
      0 ≤ ∑ i ∈ F, ∑ j ∈ F, c i * c j * f (i⁻¹ * j)

/-- The limiting correlation obtained from any sofic approximation and any
sequence of subsets is positive-definite. -/
theorem limitingCorrelation_isPositiveDefinite
    (A : SoficApproximation G) (U : ∀ n, Finset (A.model n)) :
    IsPositiveDefinite (limitingCorrelation A U) := by
  refine ⟨limitingCorrelation_inv_mul_comm A U, ?_⟩
  intro F c
  classical
  let term : G → G → Hyperreal := fun i j ↦
    ((c i * c j : ℝ) : Hyperreal) * gramCorrelationHyperreal A U i j
  let q : Hyperreal := ∑ i ∈ F, ∑ j ∈ F, term i j
  have hterm (i j : G) :
      0 ≤ ArchimedeanClass.mk (term i j) := by
    exact hyperreal_mul_finite (hyperreal_coe_finite (c i * c j))
      (gramCorrelationHyperreal_finite A U i j)
  have hinner (i : G) :
      0 ≤ ArchimedeanClass.mk (∑ j ∈ F, term i j) := by
    exact hyperreal_finset_sum_finite F (term i)
      (fun j hj ↦ hterm i j)
  have hqfinite : 0 ≤ ArchimedeanClass.mk q := by
    exact hyperreal_finset_sum_finite F (fun i ↦ ∑ j ∈ F, term i j)
      (fun i hi ↦ hinner i)
  have hq : q = Hyperreal.ofSeq (fun n ↦ ∑ i ∈ F, ∑ j ∈ F,
      c i * c j *
        normalizedGramCorrelation (A.model n) (A.map n) (U n) i j) := by
    change (∑ i ∈ F, ∑ j ∈ F,
        ofSeqRingHom (fun _ ↦ c i * c j) *
          ofSeqRingHom (fun n ↦ normalizedGramCorrelation
            (A.model n) (A.map n) (U n) i j)) =
      ofSeqRingHom (fun n ↦ ∑ i ∈ F, ∑ j ∈ F, c i * c j *
        normalizedGramCorrelation (A.model n) (A.map n) (U n) i j)
    rw [show (fun n ↦ ∑ i ∈ F, ∑ j ∈ F, c i * c j *
        normalizedGramCorrelation (A.model n) (A.map n) (U n) i j) =
      ∑ i ∈ F, ∑ j ∈ F, fun n ↦ c i * c j * normalizedGramCorrelation
        (A.model n) (A.map n) (U n) i j by
          funext n
          simp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← map_mul]
    congr 1
  have hqnonneg : 0 ≤ q := by
    rw [hq]
    change Hyperreal.ofSeq (fun _ : ℕ ↦ (0 : ℝ)) ≤
      Hyperreal.ofSeq (fun n ↦ ∑ i ∈ F, ∑ j ∈ F,
        c i * c j *
          normalizedGramCorrelation (A.model n) (A.map n) (U n) i j)
    rw [Hyperreal.ofSeq_le_ofSeq]
    exact Filter.Eventually.of_forall fun n ↦
      normalizedGramCorrelation_quadratic_nonneg F c
        (A.model n) (A.map n) (U n) id
  have hstdnonneg : 0 ≤ ArchimedeanClass.stdPart q :=
    ArchimedeanClass.le_stdPart_of_le Hyperreal.coeRingHom hqfinite hqnonneg
  have hstd : ArchimedeanClass.stdPart q =
      ∑ i ∈ F, ∑ j ∈ F, c i * c j * limitingCorrelation A U (i⁻¹ * j) := by
    calc
      ArchimedeanClass.stdPart q =
          ∑ i ∈ F, ArchimedeanClass.stdPart (∑ j ∈ F, term i j) := by
        exact stdPart_finset_sum F (fun i ↦ ∑ j ∈ F, term i j)
          (fun i hi ↦ hinner i)
      _ = ∑ i ∈ F, ∑ j ∈ F, ArchimedeanClass.stdPart (term i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact stdPart_finset_sum F (term i) (fun j hj ↦ hterm i j)
      _ = ∑ i ∈ F, ∑ j ∈ F,
          c i * c j * limitingCorrelation A U (i⁻¹ * j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [ArchimedeanClass.stdPart_mul
          (hyperreal_coe_finite (c i * c j))
          (gramCorrelationHyperreal_finite A U i j),
          Hyperreal.stdPart_coe,
          ← limitingCorrelation_inv_mul_eq_stdPart_gram A U i j]
  rw [← hstd]
  exact hstdnonneg

end SoficNormalization

end KazhdanFiniteModel
end GroupApproximation
