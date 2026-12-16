import GroupApproximation.Manuscript.NonMFNotes.Full.ExactnessCStar.SchurMultiplier
import GroupApproximation.Manuscript.NonMFNotes.Full.ExactnessCStar.CompressionContractive
import GroupApproximation.Analysis.CStarIdealApproximateUnit

/-!
# The tensor estimates of the property-A exactness argument

Source: `non_mf_group_notes.tex`, section `sec:Esofic`, paragraph
"Exactness", last sentence: for a discrete group, group exactness gives
exactness of the reduced group C⋆-algebra \cite{KWExact}.  With
`J : C*_r(G) → B(ℓ²(G))` the inclusion and `Φ` the Schur multiplier of a
property-A witness, the Kirchberg--Wassermann / Ozawa argument splits
`id ⊗ J = (id ⊗ (J - Φ)) + (id ⊗ Φ)` on `B ⊗ C*_r(G)` and estimates the two
pieces separately:

* `minTensorNorm_lTensor_regInclusion` --- `id ⊗ J` is isometric;
* `minTensorNorm_lTensor_schurMultiplier_le` --- `id ⊗ Φ` is contractive;
* `minTensorNorm_lTensor_schurDefect_le` --- `‖id ⊗ (J - Φ)‖ ≤ 2`;
* `norm_minTensorIn_lTensor_schurDefect_translationForm_le` --- on a
  translation form supported in `R`, `id ⊗ (J - Φ)` costs at most
  `(∑ ‖f g‖) ε / 2`;
* `lTensor_schurMultiplier_translationForm` --- `id ⊗ Φ` only sees the
  finite difference set of the witness;
* `norm_lTensor_regInclusion_mul_le`, `norm_lTensor_schurMultiplier_mul_le`,
  `norm_lTensor_schurDefect_le_of_near` --- the three estimates consumed by the
  assembly;
* `minTensorIn_mul_tmul_one_mem` and `exists_approxUnit_absorb` --- the ideal
  side: right multiplication by `e ⊗ 1` with `e ∈ I` lands in `I ⊙ C`, and an
  approximate unit absorbs finitely many ideal elements at once.
-/

namespace GroupApproximation.Full.NN09c

open GroupApproximation.CStarTensor GroupApproximation.ExactnessPermanence
open GroupApproximation.ReducedGroupCStarTrace
open scoped TensorProduct

universe u v

noncomputable section

section Operators

variable (G : Type u) [Group G]

/-- `B(ℓ²(G))` is nontrivial: it contains the nontrivial algebra `C*_r(G)`. -/
theorem nontrivial_groupOperators : Nontrivial (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  Function.Injective.nontrivial
    (f := fun c : ReducedGroupCStar G ↦ (c : GroupHilbert G →L[ℂ] GroupHilbert G))
    Subtype.val_injective

/-- The inclusion `J : C*_r(G) → B(ℓ²(G))`, as a linear map. -/
def regInclusion : ReducedGroupCStar G →ₗ[ℂ] (GroupHilbert G →L[ℂ] GroupHilbert G) where
  toFun c := (c : GroupHilbert G →L[ℂ] GroupHilbert G)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regInclusion_reducedLeftRegular (g : G) :
    regInclusion G (reducedLeftRegular G g) = leftRegularOperator G g :=
  rfl

end Operators

section Amplify

variable {A : Type*} [Ring A] [Algebra ℂ A] {C : Type*} [Ring C] [Algebra ℂ C]
  {D : Type*} [Ring D] [Algebra ℂ D]

/-- Amplifying a linear map in the second leg commutes with right
multiplication by `b ⊗ 1`. -/
theorem lTensor_mul_tmul_one (Ψ : C →ₗ[ℂ] D) (x : A ⊗[ℂ] C) (b : A) :
    LinearMap.lTensor A Ψ (x * (b ⊗ₜ[ℂ] (1 : C)))
      = LinearMap.lTensor A Ψ x * (b ⊗ₜ[ℂ] (1 : D)) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | tmul a c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]

/-- Amplifying a sum of linear maps in the second leg. -/
theorem lTensor_eq_add {A C D : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid C]
    [Module ℂ C] [AddCommMonoid D] [Module ℂ D] (J E Φ : C →ₗ[ℂ] D)
    (h : ∀ c, J c = E c + Φ c) (y : A ⊗[ℂ] C) :
    LinearMap.lTensor A J y = LinearMap.lTensor A E y + LinearMap.lTensor A Φ y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | tmul a c =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h,
        TensorProduct.tmul_add]
  | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]

end Amplify

section IdealSide

/-- Right multiplication by `e ⊗ 1` with `e ∈ I` lands in `I ⊙ C`. -/
theorem minTensorIn_mul_tmul_one_mem {B : Type u} [CStarAlgebra B] [Nontrivial B]
    {C : Type v} [CStarAlgebra C] [Nontrivial C] (I : Ideal B) [I.IsTwoSided]
    [IsStarStable I] [IsClosed (I : Set B)] [Nontrivial (B ⧸ I)] (x : B ⊗[ℂ] C) {e : B}
    (he : e ∈ I) :
    minTensorIn B C (x * (e ⊗ₜ[ℂ] (1 : C))) ∈ idealTensorSpan (C := C) I := by
  induction x using TensorProduct.induction_on with
  | zero =>
      rw [zero_mul, map_zero]
      exact Submodule.zero_mem _
  | tmul b c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have hmem : minTensorIn B C ((b * e) ⊗ₜ[ℂ] c) ∈
          {w : MinTensorProduct B C | ∃ b' c', b' ∈ I ∧ w = minTensorIn B C (b' ⊗ₜ[ℂ] c')} :=
        ⟨b * e, c, I.mul_mem_left b he, rfl⟩
      exact Submodule.subset_span hmem
  | add x₁ x₂ h₁ h₂ =>
      rw [add_mul, map_add]
      exact Submodule.add_mem _ h₁ h₂

/-- **An approximate unit absorbs finitely many ideal elements at once**, from
below the unit. -/
theorem exists_approxUnit_absorb {B : Type u} [CStarAlgebra B] [Nontrivial B] (I : Ideal B)
    [I.IsTwoSided] [IsStarStable I] [IsClosed (I : Set B)] {ι : Type*} (S : Finset ι)
    (b : ι → B) (hb : ∀ i ∈ S, b i ∈ I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : B, e ∈ I ∧ ‖(1 : B) - e‖ ≤ 1 ∧ ∀ i ∈ S, ‖b i - b i * e‖ < δ := by
  have U : IdealApproximateUnit I := idealApproximateUnit I
  haveI : U.filter.NeBot := U.neBot
  have hS : ∀ᶠ e in U.filter, ∀ i ∈ S, ‖b i - b i * e‖ < δ :=
    (Filter.eventually_all_finset S).2 fun i hi ↦
      (U.tendsto_mul_right (b i) (hb i hi)).eventually (gt_mem_nhds hδ)
  obtain ⟨e, he, h1, h2⟩ := (U.eventually_mem.and (U.eventually_norm_one_sub.and hS)).exists
  exact ⟨e, he, h1, h2⟩

end IdealSide

/-! The norm steps for an abstract target algebra `D`.  Stated once here, they are only
applied to `B(ℓ²(G))` below. -/

section AbstractEstimates

/-- If `J = E + Φ`, `id ⊗ J` is isometric and `id ⊗ Φ` is contractive at `y`, then
`id ⊗ E` costs at most a factor `2`. -/
theorem minTensorNorm_lTensor_defect_le {B C D : Type*} [CStarAlgebra B] [Nontrivial B]
    [CStarAlgebra C] [Nontrivial C] [CStarAlgebra D] [Nontrivial D] (J E Φ : C →ₗ[ℂ] D)
    (h : ∀ c, J c = E c + Φ c) (y : B ⊗[ℂ] C)
    (hJ : minTensorNorm (LinearMap.lTensor B J y) = minTensorNorm y)
    (hΦ : minTensorNorm (LinearMap.lTensor B Φ y) ≤ minTensorNorm y) :
    minTensorNorm (LinearMap.lTensor B E y) ≤ 2 * minTensorNorm y := by
  have e : minTensorIn B D (LinearMap.lTensor B E y)
      = minTensorIn B D (LinearMap.lTensor B J y)
        - minTensorIn B D (LinearMap.lTensor B Φ y) :=
    eq_sub_of_add_eq
      ((map_add (minTensorIn B D) (LinearMap.lTensor B E y)
        (LinearMap.lTensor B Φ y)).symm.trans
        (congrArg (fun w ↦ minTensorIn B D w) (lTensor_eq_add J E Φ h y).symm))
  calc minTensorNorm (LinearMap.lTensor B E y)
      = ‖minTensorIn B D (LinearMap.lTensor B E y)‖ := (norm_minTensorIn _).symm
    _ = ‖minTensorIn B D (LinearMap.lTensor B J y)
          - minTensorIn B D (LinearMap.lTensor B Φ y)‖ := congrArg norm e
    _ ≤ ‖minTensorIn B D (LinearMap.lTensor B J y)‖
          + ‖minTensorIn B D (LinearMap.lTensor B Φ y)‖ := norm_sub_le _ _
    _ ≤ minTensorNorm y + minTensorNorm y :=
        add_le_add ((norm_minTensorIn _).trans hJ).le ((norm_minTensorIn _).trans_le hΦ)
    _ = 2 * minTensorNorm y := (two_mul _).symm

/-- The splitting estimate for `J = E + Φ` with `id ⊗ J` isometric. -/
theorem norm_minTensorIn_mul_tmul_one_le {B C D : Type*} [CStarAlgebra B] [Nontrivial B]
    [CStarAlgebra C] [Nontrivial C] [CStarAlgebra D] [Nontrivial D] (J E Φ : C →ₗ[ℂ] D)
    (h : ∀ c, J c = E c + Φ c)
    (hJ : ∀ y : B ⊗[ℂ] C, minTensorNorm (LinearMap.lTensor B J y) = minTensorNorm y)
    (x : B ⊗[ℂ] C) {b : B} (hb : ‖b‖ ≤ 1) :
    ‖minTensorIn B C (x * (b ⊗ₜ[ℂ] (1 : C)))‖
      ≤ ‖minTensorIn B D (LinearMap.lTensor B E x)‖
        + ‖minTensorIn B D (LinearMap.lTensor B Φ (x * (b ⊗ₜ[ℂ] (1 : C))))‖ := by
  have e1 : ‖minTensorIn B C (x * (b ⊗ₜ[ℂ] (1 : C)))‖
      = ‖minTensorIn B D (LinearMap.lTensor B J (x * (b ⊗ₜ[ℂ] (1 : C))))‖ :=
    (norm_minTensorIn _).trans ((hJ _).symm.trans (norm_minTensorIn _).symm)
  have e2 : minTensorIn B D (LinearMap.lTensor B J (x * (b ⊗ₜ[ℂ] (1 : C))))
      = minTensorIn B D (LinearMap.lTensor B E (x * (b ⊗ₜ[ℂ] (1 : C))))
        + minTensorIn B D (LinearMap.lTensor B Φ (x * (b ⊗ₜ[ℂ] (1 : C)))) :=
    (congrArg (fun w ↦ minTensorIn B D w) (lTensor_eq_add J E Φ h _)).trans
      (map_add (minTensorIn B D) _ _)
  have e3 : minTensorIn B D (LinearMap.lTensor B E (x * (b ⊗ₜ[ℂ] (1 : C))))
      = minTensorIn B D (LinearMap.lTensor B E x) * minTensorIn B D (b ⊗ₜ[ℂ] (1 : D)) :=
    (congrArg (fun w ↦ minTensorIn B D w) (lTensor_mul_tmul_one E x b)).trans
      (map_mul (minTensorIn B D) _ _)
  have hb1 : ‖minTensorIn B D (b ⊗ₜ[ℂ] (1 : D))‖ ≤ 1 := by
    rw [norm_minTensorIn_tmul, norm_one, mul_one]
    exact hb
  rw [e1, e2]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [e3]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb1)

/-- A finite sum of elementary tensors whose second legs are bounded by `r`. -/
theorem norm_minTensorIn_sum_tmul_le {B D : Type*} [CStarAlgebra B] [Nontrivial B]
    [CStarAlgebra D] [Nontrivial D] {ι : Type*} (S : Finset ι) (b : ι → B) (d : ι → D)
    {r : ℝ} (hd : ∀ i ∈ S, ‖d i‖ ≤ r) :
    ‖minTensorIn B D (∑ i ∈ S, b i ⊗ₜ[ℂ] d i)‖ ≤ (∑ i ∈ S, ‖b i‖) * r := by
  rw [map_sum (minTensorIn B D), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_minTensorIn_tmul]
  exact mul_le_mul_of_nonneg_left (hd i hi) (norm_nonneg _)

/-- If `id ⊗ Φ` maps `x` to a finite sum with contractive second legs, right multiplication
by `c ⊗ 1` is controlled by the products of `c` with the first legs. -/
theorem norm_minTensorIn_lTensor_mul_tmul_one_le {B C D : Type*} [CStarAlgebra B]
    [Nontrivial B] [CStarAlgebra C] [CStarAlgebra D] [Nontrivial D] (Φ : C →ₗ[ℂ] D)
    (x : B ⊗[ℂ] C) {ι : Type*} (S : Finset ι) (b : ι → B) (d : ι → D) (c : B) {η : ℝ}
    (hx : LinearMap.lTensor B Φ x = ∑ i ∈ S, b i ⊗ₜ[ℂ] d i) (hd : ∀ i ∈ S, ‖d i‖ ≤ 1)
    (hη : ∀ i ∈ S, ‖b i * c‖ ≤ η) :
    ‖minTensorIn B D (LinearMap.lTensor B Φ (x * (c ⊗ₜ[ℂ] (1 : C))))‖ ≤ S.card * η := by
  have e : LinearMap.lTensor B Φ (x * (c ⊗ₜ[ℂ] (1 : C)))
      = ∑ i ∈ S, (b i * c) ⊗ₜ[ℂ] d i := by
    refine (lTensor_mul_tmul_one Φ x c).trans ?_
    rw [hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have h : ∀ i ∈ S, ‖minTensorIn B D ((b i * c) ⊗ₜ[ℂ] d i)‖ ≤ η := by
    intro i hi
    rw [norm_minTensorIn_tmul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hd i hi)).trans (hη i hi)
  rw [e, map_sum (minTensorIn B D)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- If `id ⊗ E` costs at most a factor `2`, its value at `x₂` is controlled by its value at
`x₁` and the distances of both to a common point `z`. -/
theorem norm_lTensor_defect_le_of_near {B C D : Type*} [CStarAlgebra B] [Nontrivial B]
    [CStarAlgebra C] [Nontrivial C] [CStarAlgebra D] [Nontrivial D] (E : C →ₗ[ℂ] D)
    (h : ∀ y : B ⊗[ℂ] C, minTensorNorm (LinearMap.lTensor B E y) ≤ 2 * minTensorNorm y)
    (x₁ x₂ : B ⊗[ℂ] C) (z : MinTensorProduct B C) {r : ℝ}
    (h1 : ‖minTensorIn B D (LinearMap.lTensor B E x₁)‖ ≤ r) :
    ‖minTensorIn B D (LinearMap.lTensor B E x₂)‖
      ≤ r + 2 * (‖z - minTensorIn B C x₁‖ + ‖z - minTensorIn B C x₂‖) := by
  have hx : LinearMap.lTensor B E x₂
      = LinearMap.lTensor B E x₁ + LinearMap.lTensor B E (x₂ - x₁) := by
    rw [map_sub]
    abel
  have e1 : minTensorIn B D (LinearMap.lTensor B E x₂)
      = minTensorIn B D (LinearMap.lTensor B E x₁)
        + minTensorIn B D (LinearMap.lTensor B E (x₂ - x₁)) :=
    (congrArg (fun w ↦ minTensorIn B D w) hx).trans (map_add (minTensorIn B D) _ _)
  have e2 : minTensorIn B C (x₂ - x₁)
      = (z - minTensorIn B C x₁) - (z - minTensorIn B C x₂) :=
    (map_sub (minTensorIn B C) x₂ x₁).trans (by abel)
  have h2 : minTensorNorm (x₂ - x₁)
      ≤ ‖z - minTensorIn B C x₁‖ + ‖z - minTensorIn B C x₂‖ :=
    (norm_minTensorIn _).symm.trans_le ((congrArg norm e2).trans_le (norm_sub_le _ _))
  have h3 : ‖minTensorIn B D (LinearMap.lTensor B E (x₂ - x₁))‖
      ≤ 2 * (‖z - minTensorIn B C x₁‖ + ‖z - minTensorIn B C x₂‖) :=
    (norm_minTensorIn _).trans_le
      ((h _).trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add h1 h3)

end AbstractEstimates

section Estimates

variable {G : Type u} [Group G] {R : Finset G} {ε : ℝ}
variable {B : Type v} [CStarAlgebra B]

local instance decEqExactnessEstimates : DecidableEq G := Classical.decEq G

attribute [local instance] nontrivial_groupOperators

/-- The defect `J - Φ` of the Schur multiplier. -/
def schurDefect (W : PropertyAWitness G R ε) :
    ReducedGroupCStar G →ₗ[ℂ] (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  regInclusion G - schurMultiplier W

/-- `J = (J - Φ) + Φ`, element by element. -/
theorem regInclusion_apply_eq (W : PropertyAWitness G R ε) (c : ReducedGroupCStar G) :
    regInclusion G c = schurDefect W c + schurMultiplier W c :=
  (sub_add_cancel (regInclusion G c) (schurMultiplier W c)).symm

/-- The defect is small on short translations. -/
theorem norm_schurDefect_reducedLeftRegular_le (W : PropertyAWitness G R ε) {g : G}
    (hg : g ∈ R) : ‖schurDefect W (reducedLeftRegular G g)‖ ≤ ε / 2 := by
  have e : schurDefect W (reducedLeftRegular G g)
      = leftRegularOperator G g - schurMultiplier W (reducedLeftRegular G g) := rfl
  rw [e]
  exact norm_leftRegular_sub_schurMultiplier_le W hg

/-- `id ⊗ J` is isometric on `B ⊗ C*_r(G)`. -/
theorem minTensorNorm_lTensor_regInclusion [Nontrivial B] (y : B ⊗[ℂ] ReducedGroupCStar G) :
    minTensorNorm (LinearMap.lTensor B (regInclusion G) y) = minTensorNorm y := by
  haveI : Nontrivial (GroupHilbert G →L[ℂ] GroupHilbert G) := nontrivial_groupOperators G
  exact minTensorNorm_lTensor_of_injective (reducedGroupCStarSubalgebra G).subtype
    (fun _ _ h ↦ Subtype.ext h) (regInclusion G) (fun _ ↦ rfl) y

/-- `id ⊗ Φ` is contractive on `B ⊗ C*_r(G)`. -/
theorem minTensorNorm_lTensor_schurMultiplier_le [Nontrivial B] (W : PropertyAWitness G R ε)
    (y : B ⊗[ℂ] ReducedGroupCStar G) :
    minTensorNorm (LinearMap.lTensor B (schurMultiplier W) y) ≤ minTensorNorm y := by
  haveI : Nontrivial (GroupHilbert G →L[ℂ] GroupHilbert G) := nontrivial_groupOperators G
  exact minTensorNorm_lTensor_compress_le (ampRegRep G) (schurDilation W)
    (norm_schurDilation_le W) (schurMultiplier W) (schurMultiplier_apply W) y

/-- `id ⊗ J = id ⊗ (J - Φ) + id ⊗ Φ`. -/
theorem lTensor_regInclusion_eq (W : PropertyAWitness G R ε)
    (y : B ⊗[ℂ] ReducedGroupCStar G) :
    LinearMap.lTensor B (regInclusion G) y
      = LinearMap.lTensor B (schurDefect W) y + LinearMap.lTensor B (schurMultiplier W) y := by
  exact lTensor_eq_add (regInclusion G) (schurDefect W) (schurMultiplier W)
    (regInclusion_apply_eq W) y

/-- `‖id ⊗ (J - Φ)‖ ≤ 2`. -/
theorem minTensorNorm_lTensor_schurDefect_le [Nontrivial B] (W : PropertyAWitness G R ε)
    (y : B ⊗[ℂ] ReducedGroupCStar G) :
    minTensorNorm (LinearMap.lTensor B (schurDefect W) y) ≤ 2 * minTensorNorm y := by
  exact minTensorNorm_lTensor_defect_le (regInclusion G) (schurDefect W) (schurMultiplier W)
    (regInclusion_apply_eq W) y (minTensorNorm_lTensor_regInclusion y)
    (minTensorNorm_lTensor_schurMultiplier_le W y)

/-- `id ⊗ Ψ` on a translation form: `∑_g f(g) ⊗ Ψ(λ_g)`. -/
theorem lTensor_translationForm {D : Type*} [AddCommGroup D] [Module ℂ D]
    (Ψ : ReducedGroupCStar G →ₗ[ℂ] D) (f : G →₀ B) :
    LinearMap.lTensor B Ψ (translationForm G B f)
      = ∑ g ∈ f.support, f g ⊗ₜ[ℂ] Ψ (reducedLeftRegular G g) := by
  rw [translationForm, Finsupp.lsum_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul]

/-- **The defect is small on short translation forms**. -/
theorem norm_minTensorIn_lTensor_schurDefect_translationForm_le [Nontrivial B]
    (W : PropertyAWitness G R ε)
    (f : G →₀ B) (hf : f.support ⊆ R) :
    ‖minTensorIn B (GroupHilbert G →L[ℂ] GroupHilbert G)
        (LinearMap.lTensor B (schurDefect W) (translationForm G B f))‖
      ≤ (∑ g ∈ f.support, ‖f g‖) * (ε / 2) := by
  rw [lTensor_translationForm]
  exact norm_minTensorIn_sum_tmul_le f.support (fun g ↦ f g)
    (fun g ↦ schurDefect W (reducedLeftRegular G g))
    fun _ hg ↦ norm_schurDefect_reducedLeftRegular_le W (hf hg)

/-- **The multiplier only sees the difference set**. -/
theorem lTensor_schurMultiplier_translationForm (W : PropertyAWitness G R ε) (f : G →₀ B) :
    LinearMap.lTensor B (schurMultiplier W) (translationForm G B f)
      = ∑ g ∈ diffSet W, f g ⊗ₜ[ℂ] schurMultiplier W (reducedLeftRegular G g) := by
  rw [lTensor_translationForm]
  have h1 : ∑ g ∈ f.support, f g ⊗ₜ[ℂ] schurMultiplier W (reducedLeftRegular G g)
      = ∑ g ∈ f.support ∪ diffSet W,
          f g ⊗ₜ[ℂ] schurMultiplier W (reducedLeftRegular G g) :=
    Finset.sum_subset Finset.subset_union_left fun g _ hg ↦ by
      rw [Finsupp.notMem_support_iff.mp hg, TensorProduct.zero_tmul]
  have h2 : ∑ g ∈ diffSet W, f g ⊗ₜ[ℂ] schurMultiplier W (reducedLeftRegular G g)
      = ∑ g ∈ f.support ∪ diffSet W,
          f g ⊗ₜ[ℂ] schurMultiplier W (reducedLeftRegular G g) :=
    Finset.sum_subset Finset.subset_union_right fun g _ hg ↦ by
      rw [schurMultiplier_reducedLeftRegular_eq_zero W hg, TensorProduct.tmul_zero]
  rw [h1, h2]

/-- **The splitting estimate**: `‖y (1 - e) ⊗ 1‖ ≤ ‖(id ⊗ (J - Φ)) y‖ +
‖(id ⊗ Φ)(y ((1 - e) ⊗ 1))‖` whenever `‖1 - e‖ ≤ 1`. -/
theorem norm_lTensor_regInclusion_mul_le [Nontrivial B] (W : PropertyAWitness G R ε)
    (x : B ⊗[ℂ] ReducedGroupCStar G) {e : B} (he1 : ‖(1 : B) - e‖ ≤ 1) :
    ‖minTensorIn B (ReducedGroupCStar G) (x * ((1 - e) ⊗ₜ[ℂ] (1 : ReducedGroupCStar G)))‖
      ≤ ‖minTensorIn B (GroupHilbert G →L[ℂ] GroupHilbert G)
            (LinearMap.lTensor B (schurDefect W) x)‖
        + ‖minTensorIn B (GroupHilbert G →L[ℂ] GroupHilbert G)
            (LinearMap.lTensor B (schurMultiplier W)
              (x * ((1 - e) ⊗ₜ[ℂ] (1 : ReducedGroupCStar G))))‖ := by
  exact norm_minTensorIn_mul_tmul_one_le (regInclusion G) (schurDefect W) (schurMultiplier W)
    (regInclusion_apply_eq W) (fun y ↦ minTensorNorm_lTensor_regInclusion y) x he1

/-- **The multiplier part is controlled by the difference set**. -/
theorem norm_lTensor_schurMultiplier_mul_le [Nontrivial B]
    (W : PropertyAWitness G R ε) (f : G →₀ B) (e : B)
    {η : ℝ} (hη : ∀ g ∈ diffSet W, ‖f g * (1 - e)‖ ≤ η) :
    ‖minTensorIn B (GroupHilbert G →L[ℂ] GroupHilbert G)
        (LinearMap.lTensor B (schurMultiplier W)
          (translationForm G B f * ((1 - e) ⊗ₜ[ℂ] (1 : ReducedGroupCStar G))))‖
      ≤ (diffSet W).card * η := by
  exact norm_minTensorIn_lTensor_mul_tmul_one_le (schurMultiplier W) (translationForm G B f)
    (diffSet W) (fun g ↦ f g) (fun g ↦ schurMultiplier W (reducedLeftRegular G g)) (1 - e)
    (lTensor_schurMultiplier_translationForm W f)
    (fun g _ ↦ norm_schurMultiplier_reducedLeftRegular_le W g) hη

/-- **The defect part is controlled by two approximants**: a short
translation form `f₁` and a nearby translation form `f₂`. -/
theorem norm_lTensor_schurDefect_le_of_near [Nontrivial B] (W : PropertyAWitness G R ε)
    (f₁ f₂ : G →₀ B) (hf₁ : f₁.support ⊆ R) (z : MinTensorProduct B (ReducedGroupCStar G)) :
    ‖minTensorIn B (GroupHilbert G →L[ℂ] GroupHilbert G)
        (LinearMap.lTensor B (schurDefect W) (translationForm G B f₂))‖
      ≤ (∑ g ∈ f₁.support, ‖f₁ g‖) * (ε / 2)
        + 2 * (‖z - minTensorIn B (ReducedGroupCStar G) (translationForm G B f₁)‖
          + ‖z - minTensorIn B (ReducedGroupCStar G) (translationForm G B f₂)‖) := by
  exact norm_lTensor_defect_le_of_near (schurDefect W)
    (fun y ↦ minTensorNorm_lTensor_schurDefect_le W y) (translationForm G B f₁)
    (translationForm G B f₂) z
    (norm_minTensorIn_lTensor_schurDefect_translationForm_le W f₁ hf₁)

end Estimates

end

end GroupApproximation.Full.NN09c
