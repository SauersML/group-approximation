import GroupApproximation.Manuscript.NonMF.Full.NM16.BKLocalization
import GroupApproximation.Manuscript.NonMF.Full.NM16.BKUnitalized
import GroupApproximation.Analysis.BlackadarKirchbergMFUCPApproximateInverse
import GroupApproximation.Analysis.BlackadarKirchbergAbstractFiniteDimensionalLift
import GroupApproximation.Analysis.BlackadarKirchbergCoordinateSelection
import GroupApproximation.Analysis.NFAlgebra
import GroupApproximation.Meta.AxiomGuard

/-!
# Related work (Blackadar--Kirchberg): nuclear and MF implies NF

Census row `14ee41b7f3cc`, `non_mf_groups_exist.tex` L310--315 (Related work):

> Their 1997 paper developed these notions and proved that a separable
> $C^*$-algebra is NF if and only if it is nuclear and MF~\cite{BK}.

This module proves the converse half for unital C-star algebras with no
hypothesis beyond nuclearity and MF. The localization step is the theorem
`coronaUCPFiniteCoordinateLocalization` from `Full/NM16/BKLocalization`. Lane NM16
duplicates the foreign `NonMF/RelatedBK/ConverseReduction` here, and removes its
`hloc` hypothesis by applying that theorem.

## Proof route

* *Trivial algebra.* If `A` is a subsingleton, the zero maps into `M_1` are an
  NF approximation, because every norm in `A` vanishes.
* *Nontrivial algebra* (`hasLocalNFApproximation_of_nuclear_of_mf`).
  Fix `F` and `ε`, and let `C` bound the norms on `F`. Choose `0 < δ ≤ 1/2`
  with `4 (1 + C)² δ < ε`. Let `S` be `F` together with its pairwise products.
  1. `exists_ucp_cpc_finiteDimensional_approximation` gives a UCP `α : A → D`
     and a CPC `β : D → A` with `‖β α s - s‖ ≤ δ (1 + ‖s‖)` on `S`.
  2. The MF corona embedding gives a unital `π : A → Q(X)` and a UCP
     `Ext : Q(X) → D` with `Ext ∘ π = α`.
  3. The CPC map `π ∘ β` has a CPC lift `L : D → ∏ M_{X n}`. Hence
     `Ext (mk (L d)) = α (β d)`.
  4. For `a, b ∈ F`, the corona image of `L α(ab) - L α a · L α b` is
     `π(β α(ab) - β α a · β α b)`. By `norm_mul_defect_le_of_approx`, its norm
     is `< ε`. So some tail `n ≥ N` has every coordinate norm `< ε`.
  5. Localize at the finite set `{L α a : a ∈ F}` with tolerance `δ` and
     threshold `N`. This gives `ρ` and `θ`.
  6. Put `down = ρ ∘ L ∘ α` and `up = β ∘ θ`. The multiplicative defect of
     `down` is `ρ` applied to a sequence whose tail is `< ε`. The recovery
     error splits into three pieces of sizes `δ`, `δ (1 + C)` and `δ (1 + C)`.
-/

namespace GroupApproximation.Full.NM16

open GroupApproximation.CStarExactness
open scoped Matrix.Norms.L2Operator

universe u

noncomputable section

/-- Bounded matrix sequences form a C-star algebra. -/
local instance boundedMatrixSequenceCStarAlgebraForRelatedBKNM16
    (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    CStarAlgebra (BoundedMatrixSequence (fun n ↦ X n)) where
  toNormedRing := inferInstance
  toStarRing := inferInstance
  toCompleteSpace := inferInstance
  toCStarRing := inferInstance
  toNormedAlgebra := inferInstance
  toStarModule := by
    constructor
    intro c x
    apply lp.ext
    funext n
    change star (c • x n) = star c • star (x n)
    rw [star_smul]

/-- Matrix blocks at the scoped operator norm are C-star algebras. -/
local instance matrixBlockCStarAlgebraForRelatedBKNM16
    (Z : Type) [Fintype Z] [DecidableEq Z] [Nonempty Z] :
    CStarAlgebra (Matrix Z Z ℂ) where
  toNormedRing := inferInstance
  toStarRing := inferInstance
  toCompleteSpace := inferInstance
  toCStarRing := inferInstance
  toNormedAlgebra := inferInstance
  toStarModule := inferInstance

/-- A subsingleton C-star algebra has NF approximations through `M_1`, given by
zero maps. -/
theorem hasLocalNFApproximation_of_subsingleton
    {A : Type u} [CStarAlgebra A] [Subsingleton A]
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    HasLocalNFApproximation A F ε := by
  let Y : FiniteModel := ⟨Fin 1, inferInstance, inferInstance⟩
  have hY : Nonempty Y := ⟨(0 : Fin 1)⟩
  refine ⟨Y, hY, ?_⟩
  letI : Nonempty Y := hY
  have hnorm : ∀ x : A, ‖x‖ = 0 := fun x ↦ by
    rw [Subsingleton.elim x 0, norm_zero]
  refine ⟨0, 0, BlackadarKirchberg.isCompletelyPositive_zero,
    BlackadarKirchberg.isCompletelyPositive_zero, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [LinearMap.zero_apply, norm_zero]
    exact norm_nonneg _
  · intro d
    rw [LinearMap.zero_apply, norm_zero]
    exact norm_nonneg _
  · intro a _ha
    rw [hnorm]
    exact hε.le
  · intro a _ha b _hb
    simp only [LinearMap.zero_apply, mul_zero, sub_zero, norm_zero]
    exact hε.le

/-- A tolerance `δ ≤ 1/2` whose defect bound `4 (1 + C)² δ` stays below `ε`. -/
theorem exists_tolerance_of_bound {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 4 * (1 + C) ^ 2 * δ < ε := by
  have h1C : 0 < 1 + C := by linarith
  have hK : 0 < 8 * (1 + C) ^ 2 := mul_pos (by norm_num) (pow_pos h1C 2)
  have hpos : 0 < min (1 / 2 : ℝ) (ε / (8 * (1 + C) ^ 2)) :=
    lt_min (by norm_num) (div_pos hε hK)
  have hle : min (1 / 2 : ℝ) (ε / (8 * (1 + C) ^ 2)) * (8 * (1 + C) ^ 2) ≤ ε :=
    (le_div_iff₀ hK).1 (min_le_right _ _)
  refine ⟨min (1 / 2 : ℝ) (ε / (8 * (1 + C) ^ 2)), hpos, min_le_left _ _, ?_⟩
  linarith [mul_pos hpos (pow_pos h1C 2)]

/-- Step 1: a unital nuclear approximation of `F`, together with its multiplicative
defect on `F`. -/
theorem exists_nuclear_approximation_with_defect
    {A : Type u} [CStarAlgebra A] [Nontrivial A]
    (hnuc : IsNuclearCStarAlgebra A) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C δ : ℝ) (D : FinDimCStarAlgebra) (_hD : Nontrivial D)
      (α : A →ₗ[ℂ] D) (β : D →ₗ[ℂ] A),
      0 ≤ C ∧ 0 < δ ∧ 4 * (1 + C) ^ 2 * δ < ε ∧
        IsCompletelyPositive α ∧ α 1 = 1 ∧
        IsCompletelyPositive β ∧ (∀ d : D, ‖β d‖ ≤ ‖d‖) ∧
        (∀ a ∈ F, ‖β (α a) - a‖ ≤ δ * (1 + C)) ∧
        ∀ a ∈ F, ∀ b ∈ F, ‖β (α (a * b)) - β (α a) * β (α b)‖ < ε := by
  classical
  obtain ⟨C, hC, hFC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ F, ‖a‖ ≤ C :=
    ⟨∑ b ∈ F, ‖b‖, Finset.sum_nonneg (fun b _ ↦ norm_nonneg b),
      fun a ha ↦ Finset.single_le_sum (f := fun b : A ↦ ‖b‖)
        (fun b _ ↦ norm_nonneg b) ha⟩
  obtain ⟨δ, hδ, hδhalf, hδε⟩ := exists_tolerance_of_bound hC hε
  obtain ⟨S, hFS, hprodS⟩ : ∃ S : Finset A,
      (∀ a ∈ F, a ∈ S) ∧ ∀ a ∈ F, ∀ b ∈ F, a * b ∈ S :=
    ⟨F ∪ (F ×ˢ F).image (fun p : A × A ↦ p.1 * p.2),
      fun a ha ↦ Finset.mem_union_left _ ha,
      fun a ha b hb ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)⟩
  obtain ⟨D, hD, α, β, hαCP, hαOne, hβCP, hβ, hαβ⟩ :=
    exists_ucp_cpc_finiteDimensional_approximation hnuc S hδ (by linarith)
  have happrox : ∀ a ∈ F, ‖β (α a) - a‖ ≤ δ * (1 + C) := fun a ha ↦
    (hαβ a (hFS a ha)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hFC a ha]) hδ.le)
  refine ⟨C, δ, D, hD, α, β, hC, hδ, hδε, hαCP, hαOne, hβCP, hβ, happrox, ?_⟩
  intro a ha b hb
  have hab : ‖a * b‖ ≤ C * C :=
    (norm_mul_le a b).trans (mul_le_mul (hFC a ha) (hFC b hb) (norm_nonneg b) hC)
  have hw : ‖β (α (a * b)) - a * b‖ ≤ δ * (1 + C * C) :=
    (hαβ (a * b) (hprodS a ha b hb)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hab]) hδ.le)
  exact (norm_mul_defect_le_of_approx a b (β (α a)) (β (α b)) (β (α (a * b)))
    hδ.le (by linarith) hC (hFC a ha) (hFC b hb) (happrox a ha) (happrox b hb) hw).trans_lt
      hδε

/-- Step 3: the CPC map `π ∘ β` into the corona lifts to a CPC map into the bounded
matrix sequences. -/
theorem exists_cpc_lift_of_coronaHom
    (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)]
    {A : Type u} [CStarAlgebra A] {D : Type} [CStarAlgebra D] [Nontrivial D]
    [FiniteDimensional ℂ D]
    (π : A →⋆ₐ[ℂ] NormMatrixCStarCorona (fun n ↦ X n)) (β : D →ₗ[ℂ] A)
    (hβCP : IsCompletelyPositive β) (hβ : ∀ d : D, ‖β d‖ ≤ ‖d‖) :
    ∃ L : D →ₗ[ℂ] BoundedMatrixSequence (fun n ↦ X n),
      IsCompletelyPositive L ∧ (∀ d : D, ‖L d‖ ≤ ‖d‖) ∧
        ∀ d : D, normMatrixCStarCoronaMk (fun n ↦ X n) (L d) = π (β d) := by
  obtain ⟨φ, hφCP, hφ⟩ : ∃ φ : A →ₗ[ℂ] NormMatrixCStarCorona (fun n ↦ X n),
      IsCompletelyPositive φ ∧ ∀ a : A, φ a = π a := by
    refine ⟨{ toFun := π
              map_add' := fun x y ↦ map_add π x y
              map_smul' := fun c x ↦ map_smul π c x }, ?_, fun _ ↦ rfl⟩
    intro n M hM
    exact (isCompletelyPositive_of_starAlgHom π.toNonUnitalStarAlgHom) n M hM
  have hφβ : ∀ d : D, ‖(φ.comp β) d‖ ≤ ‖d‖ := by
    intro d
    change ‖φ (β d)‖ ≤ ‖d‖
    rw [hφ]
    exact (NonUnitalStarAlgHom.norm_apply_le π (β d)).trans (hβ d)
  obtain ⟨L, hLCP, hL, hLmk⟩ :=
    BlackadarKirchberg.exists_completelyPositiveContractive_finiteDimensional_lift
      (X := fun n ↦ X n) (φ.comp β) (hφCP.comp hβCP) hφβ
  exact ⟨L, hLCP, hL, fun d ↦ (hLmk d).trans (hφ (β d))⟩

/-- Step 4: the corona image of the defect of three lifts is the image of the defect. -/
theorem norm_corona_defect_lt
    (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] {A : Type u} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] NormMatrixCStarCorona (fun n ↦ X n))
    {x y z : BoundedMatrixSequence (fun n ↦ X n)} {u v w : A} {ε : ℝ}
    (hx : normMatrixCStarCoronaMk (fun n ↦ X n) x = π u)
    (hy : normMatrixCStarCoronaMk (fun n ↦ X n) y = π v)
    (hz : normMatrixCStarCoronaMk (fun n ↦ X n) z = π w) (h : ‖w - u * v‖ < ε) :
    ‖normMatrixCStarCoronaMk (fun n ↦ X n) (z - x * y)‖ < ε := by
  have hmk : normMatrixCStarCoronaMk (fun n ↦ X n) (z - x * y) = π (w - u * v) := by
    rw [map_sub (normMatrixCStarCoronaMk (fun n ↦ X n)),
      map_mul (normMatrixCStarCoronaMk (fun n ↦ X n)), hx, hy, hz, map_sub π, map_mul π]
  rw [hmk]
  exact (NonUnitalStarAlgHom.norm_apply_le π _).trans_lt h

/-- Step 4: a good tail for finitely many corona defects. -/
theorem exists_tail_defect_lt
    (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] {A : Type u} [Mul A] (F : Finset A) {ε : ℝ}
    (φ : A → BoundedMatrixSequence (fun n ↦ X n))
    (h : ∀ a ∈ F, ∀ b ∈ F,
      ‖normMatrixCStarCoronaMk (fun n ↦ X n) (φ (a * b) - φ a * φ b)‖ < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a ∈ F, ∀ b ∈ F, ‖(φ (a * b) - φ a * φ b) n‖ < ε := by
  have hev : ∀ᶠ n in Filter.atTop, ∀ a ∈ F, ∀ b ∈ F,
      ‖(φ (a * b) - φ a * φ b) n‖ < ε :=
    (Filter.eventually_all_finset F).mpr fun a ha ↦
      (Filter.eventually_all_finset F).mpr fun b hb ↦
        BlackadarKirchberg.eventually_coord_norm_lt_of_corona_norm_lt _ (h a ha b hb)
  exact Filter.eventually_atTop.1 hev

/-- Step 5: the localization theorem, with its star homomorphism read as a multiplicative
completely positive linear map. -/
theorem exists_multiplicative_localization
    (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)]
    {D : Type} [CStarAlgebra D] [Nontrivial D] [FiniteDimensional ℂ D]
    (Ext : NormMatrixCStarCorona (fun n ↦ X n) →ₗ[ℂ] D)
    (hExtCP : IsCompletelyPositive Ext) (hExtOne : Ext 1 = 1)
    (T : Finset (BoundedMatrixSequence (fun n ↦ X n))) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ (Y : FiniteModel) (_hY : Nonempty Y)
      (ρ : BoundedMatrixSequence (fun n ↦ X n) →ₗ[ℂ] Matrix Y Y ℂ)
      (θ : Matrix Y Y ℂ →ₗ[ℂ] D),
      IsCompletelyPositive ρ ∧ (∀ x y, ρ (x * y) = ρ x * ρ y) ∧
        (∀ (x : BoundedMatrixSequence (fun n ↦ X n)) (c : ℝ),
          (∀ n, N ≤ n → ‖x n‖ ≤ c) → ‖ρ x‖ ≤ c) ∧
        IsCompletelyPositive θ ∧ (∀ y : Matrix Y Y ℂ, ‖θ y‖ ≤ ‖y‖) ∧
        ∀ x ∈ T, ‖θ (ρ x) - Ext (normMatrixCStarCoronaMk (fun n ↦ X n) x)‖ ≤ δ := by
  obtain ⟨Y, hY, ρ, θ, hρtail, hθCP, hθ, hθρ⟩ :=
    coronaUCPFiniteCoordinateLocalization X D Ext hExtCP hExtOne T δ hδ N
  refine ⟨Y, hY,
    { toFun := ρ
      map_add' := fun x y ↦ map_add ρ x y
      map_smul' := fun c x ↦ map_smul ρ c x },
    θ, ?_, fun x y ↦ map_mul ρ x y, fun x c hx ↦ hρtail x c hx, hθCP, hθ,
    fun x hx ↦ hθρ x hx⟩
  intro n M hM
  exact (isCompletelyPositive_of_starAlgHom ρ) n M hM

/-- Step 6: the recovery error splits into pieces of sizes `δ`, `δ (1 + C)` and
`δ (1 + C)`. -/
theorem norm_recovery_le {A : Type u} {D : Type} [CStarAlgebra A] [CStarAlgebra D]
    (α : A →ₗ[ℂ] D) (β : D →ₗ[ℂ] A)
    (hα : ∀ a : A, ‖α a‖ ≤ ‖a‖) (hβ : ∀ d : D, ‖β d‖ ≤ ‖d‖)
    {a : A} {d : D} {δ C ε : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hδε : 4 * (1 + C) ^ 2 * δ < ε) (h1 : ‖d - α (β (α a))‖ ≤ δ)
    (h2 : ‖β (α a) - a‖ ≤ δ * (1 + C)) : ‖β d - a‖ ≤ ε := by
  have hsplit : β d - a =
      β (d - α (β (α a))) + β (α (β (α a) - a)) + (β (α a) - a) := by
    rw [map_sub β, map_sub α, map_sub β]
    abel
  have hb1 : ‖β (d - α (β (α a)))‖ ≤ δ := (hβ _).trans h1
  have hb2 : ‖β (α (β (α a) - a))‖ ≤ δ * (1 + C) := (hβ _).trans ((hα _).trans h2)
  have h3 := norm_add_le (β (d - α (β (α a))) + β (α (β (α a) - a))) (β (α a) - a)
  have h4 := norm_add_le (β (d - α (β (α a)))) (β (α (β (α a) - a)))
  rw [hsplit]
  linarith [mul_nonneg hδ hC, mul_nonneg (mul_nonneg hδ hC) hC]

/-- A pair of maps with the six printed properties is a local NF approximation. -/
theorem hasLocalNFApproximation_of_maps
    {A : Type u} [CStarAlgebra A] (F : Finset A) {ε : ℝ}
    (Y : FiniteModel) [hY : Nonempty Y]
    (down : A →ₗ[ℂ] Matrix Y Y ℂ) (up : Matrix Y Y ℂ →ₗ[ℂ] A)
    (hdownCP : IsCompletelyPositive down) (hupCP : IsCompletelyPositive up)
    (hdown : ∀ a : A, ‖down a‖ ≤ ‖a‖) (hup : ∀ d : Matrix Y Y ℂ, ‖up d‖ ≤ ‖d‖)
    (hrec : ∀ a ∈ F, ‖up (down a) - a‖ ≤ ε)
    (hmul : ∀ a ∈ F, ∀ b ∈ F, ‖down (a * b) - down a * down b‖ ≤ ε) :
    HasLocalNFApproximation A F ε := by
  refine ⟨Y, hY, ?_⟩
  exact ⟨down, up, hdownCP, hupCP, hdown, hup, hrec, hmul⟩

/-- Steps 3 to 6: a nuclear approximation `β ∘ α` of `F` whose downward map extends over
the corona embedding `π` gives a local NF approximation. -/
theorem hasLocalNFApproximation_of_corona_extension
    {A : Type u} [CStarAlgebra A] {D : Type} [CStarAlgebra D] [Nontrivial D]
    [FiniteDimensional ℂ D] (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)]
    (π : A →⋆ₐ[ℂ] NormMatrixCStarCorona (fun n ↦ X n))
    (Ext : NormMatrixCStarCorona (fun n ↦ X n) →ₗ[ℂ] D)
    (hExtCP : IsCompletelyPositive Ext) (hExtOne : Ext 1 = 1)
    (α : A →ₗ[ℂ] D) (β : D →ₗ[ℂ] A)
    (hαCP : IsCompletelyPositive α) (hα : ∀ a : A, ‖α a‖ ≤ ‖a‖)
    (hβCP : IsCompletelyPositive β) (hβ : ∀ d : D, ‖β d‖ ≤ ‖d‖)
    (hExtπ : ∀ a : A, Ext (π a) = α a) {F : Finset A} {δ C ε : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hδε : 4 * (1 + C) ^ 2 * δ < ε)
    (happrox : ∀ a ∈ F, ‖β (α a) - a‖ ≤ δ * (1 + C))
    (hdefect : ∀ a ∈ F, ∀ b ∈ F, ‖β (α (a * b)) - β (α a) * β (α b)‖ < ε) :
    HasLocalNFApproximation A F ε := by
  classical
  obtain ⟨L, hLCP, hL, hLmk⟩ := exists_cpc_lift_of_coronaHom X π β hβCP hβ
  obtain ⟨N, hN⟩ := exists_tail_defect_lt X F (fun a ↦ L (α a)) fun a ha b hb ↦
    norm_corona_defect_lt X π (hLmk (α a)) (hLmk (α b)) (hLmk (α (a * b)))
      (hdefect a ha b hb)
  obtain ⟨Y, hY, ρ, θ, hρCP, hρmul, hρtail, hθCP, hθ, hθρ⟩ :=
    exists_multiplicative_localization X Ext hExtCP hExtOne
      (F.image fun a ↦ L (α a)) hδ N
  refine hasLocalNFApproximation_of_maps F Y (ρ.comp (L.comp α)) (β.comp θ)
    (hρCP.comp (hLCP.comp hαCP)) (hβCP.comp hθCP) ?_ ?_ ?_ ?_
  · intro a
    change ‖ρ (L (α a))‖ ≤ ‖a‖
    exact (hρtail (L (α a)) ‖L (α a)‖ fun n _ ↦
      boundedMatrixSequence_coord_norm_le (fun n ↦ X n) (L (α a)) n).trans
        ((hL (α a)).trans (hα a))
  · intro d
    exact (hβ (θ d)).trans (hθ d)
  · intro a ha
    change ‖β (θ (ρ (L (α a)))) - a‖ ≤ ε
    have h := hθρ (L (α a)) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    rw [hLmk, hExtπ] at h
    exact norm_recovery_le α β hα hβ hδ.le hC hδε h (happrox a ha)
  · intro a ha b hb
    change ‖ρ (L (α (a * b))) - ρ (L (α a)) * ρ (L (α b))‖ ≤ ε
    have h := hρtail (L (α (a * b)) - L (α a) * L (α b)) ε
      fun n hn ↦ (hN n hn a ha b hb).le
    rw [map_sub ρ, hρmul] at h
    exact h

/-- **Nuclear plus MF gives local NF approximations.** This is the nontrivial
unital case (tex L310--315). -/
theorem hasLocalNFApproximation_of_nuclear_of_mf
    {A : Type u} [CStarAlgebra A] [Nontrivial A]
    (hnuc : IsNuclearCStarAlgebra A) (hMF : IsMFAlgebra A)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    HasLocalNFApproximation A F ε := by
  obtain ⟨C, δ, D, hD, α, β, hC, hδ, hδε, hαCP, hαOne, hβCP, hβ, happrox, hdefect⟩ :=
    exists_nuclear_approximation_with_defect hnuc F hε
  -- Step 2: MF corona embedding with a UCP extension of `α`.
  obtain ⟨X, hX, π, Ext, _hπ, hExtCP, hExtOne, hExtπ⟩ :=
    BlackadarKirchberg.exists_unitalMFEmbedding_with_ucp_extension hMF α hαCP hαOne
  exact hasLocalNFApproximation_of_corona_extension X π Ext hExtCP hExtOne α β hαCP
    (fun a ↦ BlackadarKirchberg.norm_apply_le_of_ucp_finiteDimensionalTarget
      α hαCP hαOne a)
    hβCP hβ hExtπ hδ hC hδε happrox hdefect

/-- **Nuclear and MF implies NF** (tex L310--315). This covers unital C-star
algebras. The separability part of NF is the separability part of MF. -/
theorem isNFAlgebra_of_isNuclearCStarAlgebra_of_isMFAlgebra
    {A : Type u} [CStarAlgebra A]
    (hnuc : IsNuclearCStarAlgebra A) (hMF : IsMFAlgebra A) :
    IsNFAlgebra A := by
  refine ⟨hMF.1, fun F ε hε ↦ ?_⟩
  rcases subsingleton_or_nontrivial A with _hA | _hA
  · exact hasLocalNFApproximation_of_subsingleton F hε
  · exact hasLocalNFApproximation_of_nuclear_of_mf hnuc hMF F hε

end

end GroupApproximation.Full.NM16

open GroupApproximation.Full.NM16

#audit_axioms hasLocalNFApproximation_of_subsingleton
#audit_axioms hasLocalNFApproximation_of_corona_extension
#audit_axioms hasLocalNFApproximation_of_nuclear_of_mf
#audit_axioms isNFAlgebra_of_isNuclearCStarAlgebra_of_isMFAlgebra
