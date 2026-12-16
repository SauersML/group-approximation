import GroupApproximation.Analysis.LIXConnectingMapFullness

set_option autoImplicit false

/-!
# A section nonzero in every fibre is full

The second half of the manuscript's §5 fullness step.  See
`Analysis/LIXConnectingMapFullness.lean` for the first half and for the matrix-unit
averaging `STW59.sum_single_conj` this file consumes.
-/

namespace GroupApproximation
namespace STW59

open scoped Matrix Kronecker ComplexOrder CStarAlgebra

noncomputable section

/-! ### The matrix algebra

These lemmas hold over any commutative star ring.  They are stated that way because the same
computation over `C(X_j, ℂ)` is slow. -/

/-- Compressing twice by an idempotent is compressing once. -/
theorem corner_compress_idem {R ι : Type*} [CommRing R] [Fintype ι] {E : Matrix ι ι R}
    (hE : E * E = E) (A : Matrix ι ι R) : E * (E * A * E) * E = E * A * E := by
  calc E * (E * A * E) * E = (E * E) * A * (E * E) := by simp only [Matrix.mul_assoc]
    _ = E * A * E := by rw [hE]

/-- A scaled compression times a matrix that `E` fixes from the right lies in the corner. -/
theorem corner_scaled {R ι : Type*} [CommRing R] [Fintype ι] {E B : Matrix ι ι R}
    (hE : E * E = E) (hB : B * E = B) (t : R) (A : Matrix ι ι R) :
    E * ((t • (E * A * E)) * B) * E = (t • (E * A * E)) * B := by
  have h : E * ((E * A * E) * B) * E = (E * A * E) * B := by
    calc E * ((E * A * E) * B) * E = (E * E) * A * E * (B * E) := by
          simp only [Matrix.mul_assoc]
      _ = (E * A * E) * B := by rw [hE, hB]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h]

/-- The Gram matrix of a matrix in the corner lies in the corner. -/
theorem corner_gram {R ι : Type*} [CommRing R] [StarRing R] [Fintype ι] {E M : Matrix ι ι R}
    (hEs : Eᴴ = E) (hM : M * E = M) : E * (Mᴴ * M) * E = Mᴴ * M := by
  have h : E * Mᴴ = Mᴴ := by
    have h' := congrArg Matrix.conjTranspose hM
    rwa [Matrix.conjTranspose_mul, hEs] at h'
  calc E * (Mᴴ * M) * E = (E * Mᴴ) * (M * E) := by simp only [Matrix.mul_assoc]
    _ = Mᴴ * M := by rw [h, hM]

/-- If the matrix-unit averaging of `Mᴴ M` is its trace times `E`, and `t` inverts the trace,
then scaled matrix units write `E` as a sum of products through `M`. -/
theorem corner_sum {R ι : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]
    {E M : Matrix ι ι R} {t : R} (ht : t * Matrix.trace (Mᴴ * M) = 1)
    (havg : (∑ s : ι, ∑ u : ι, (E * Matrix.single s u 1 * E) * (Mᴴ * M)
        * (E * Matrix.single u s 1 * E)) = Matrix.trace (Mᴴ * M) • E) :
    (∑ p : ι × ι, ((t • (E * Matrix.single p.1 p.2 1 * E)) * Mᴴ) * M
        * (E * Matrix.single p.2 p.1 1 * E)) = E := by
  have hkey : ∀ p : ι × ι, ((t • (E * Matrix.single p.1 p.2 1 * E)) * Mᴴ) * M
        * (E * Matrix.single p.2 p.1 1 * E)
      = t • ((E * Matrix.single p.1 p.2 1 * E) * (Mᴴ * M)
        * (E * Matrix.single p.2 p.1 1 * E)) := by
    intro p
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc (E * Matrix.single p.1 p.2 1 * E) Mᴴ M]
  rw [Finset.sum_congr rfl fun p _ => hkey p, ← Finset.smul_sum, Fintype.sum_prod_type,
    havg, smul_smul, ht, one_smul]

/-- The two families of coefficients: both lie in the corner, and they write `E` through `M`. -/
theorem exists_corner_coefficients {R ι : Type*} [CommRing R] [StarRing R] [Fintype ι]
    [DecidableEq ι] {E M : Matrix ι ι R} (hE : E * E = E) (hEs : Eᴴ = E) (hM : E * M = M) {t : R}
    (ht : t * Matrix.trace (Mᴴ * M) = 1)
    (havg : (∑ s : ι, ∑ u : ι, (E * Matrix.single s u 1 * E) * (Mᴴ * M)
        * (E * Matrix.single u s 1 * E)) = Matrix.trace (Mᴴ * M) • E) :
    ∃ X Y : ι × ι → Matrix ι ι R, (∀ p, E * X p * E = X p) ∧ (∀ p, E * Y p * E = Y p) ∧
      (∑ p, X p * M * Y p) = E := by
  have h : Mᴴ * E = Mᴴ := by
    have h' := congrArg Matrix.conjTranspose hM
    rwa [Matrix.conjTranspose_mul, hEs] at h'
  exact ⟨fun p => (t • (E * Matrix.single p.1 p.2 1 * E)) * Mᴴ,
    fun p => E * Matrix.single p.2 p.1 1 * E, fun p => corner_scaled hE h t _,
    fun p => corner_compress_idem hE _, corner_sum ht havg⟩

/-- If a matrix of functions vanishes at no point, the trace of its Gram matrix is invertible. -/
theorem exists_mul_trace_eq_one {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (M : Matrix ι ι C(X, ℂ)) (h : ∀ w, matEval w M ≠ 0) :
    ∃ t : C(X, ℂ), t * Matrix.trace (Mᴴ * M) = 1 := by
  have htr : ∀ w, (Matrix.trace (Mᴴ * M)) w ≠ 0 := by
    intro w hw
    have h2 : (matEval w (Mᴴ * M)).trace = 0 := by
      rw [trace_matEval]
      exact hw
    rw [matEval_mul, matEval_conjTranspose] at h2
    exact h w (eq_zero_of_trace_conjTranspose_mul_self h2)
  exact ⟨⟨fun w => (Matrix.trace (Mᴴ * M) w)⁻¹,
      (Matrix.trace (Mᴴ * M)).continuous.inv₀ htr⟩,
    ContinuousMap.ext fun w => inv_mul_cancel₀ (htr w)⟩

namespace Gen

variable (n : ℕ)

/-! ### The transport to the stage algebra -/

/-- A matrix of functions in the corner of `E_j` gives an element of the stage algebra. -/
theorem ofFunctionMatrix_mem_stage (j : ℕ) {A : Matrix (EIdx n j) (EIdx n j) C(baseX n j, ℂ)}
    (hA : Eproj n j * A * Eproj n j = A) :
    ofFunctionMatrix A ∈ cornerAlgebra (stageProj n j) (isStarProjection_stageProj n j) := by
  refine mem_stageAlgebra_iff.mpr ?_
  show ofFunctionMatrix (Eproj n j) * ofFunctionMatrix A * ofFunctionMatrix (Eproj n j)
    = ofFunctionMatrix A
  rw [← ofFunctionMatrix_mul, ← ofFunctionMatrix_mul, hA]

/-- A product through `c`, computed with matrices of functions. -/
theorem coe_stage_mul_mul (j : ℕ) (c : StageAlgebra n j)
    {A B : Matrix (EIdx n j) (EIdx n j) C(baseX n j, ℂ)}
    (hA : ofFunctionMatrix A ∈ cornerAlgebra (stageProj n j) (isStarProjection_stageProj n j))
    (hB : ofFunctionMatrix B ∈ cornerAlgebra (stageProj n j) (isStarProjection_stageProj n j)) :
    ((((⟨ofFunctionMatrix A, hA⟩ : StageAlgebra n j) * c
        * (⟨ofFunctionMatrix B, hB⟩ : StageAlgebra n j) : StageAlgebra n j)) :
        SectionAlgebra (baseX n j) (EIdx n j))
      = ofFunctionMatrix
          (A * toFunctionMatrix (c : SectionAlgebra (baseX n j) (EIdx n j)) * B) := by
  show ofFunctionMatrix A * (c : SectionAlgebra (baseX n j) (EIdx n j)) * ofFunctionMatrix B
    = ofFunctionMatrix (A * toFunctionMatrix (c : SectionAlgebra (baseX n j) (EIdx n j)) * B)
  rw [ofFunctionMatrix_mul (A * toFunctionMatrix (c : SectionAlgebra (baseX n j) (EIdx n j))) B,
    ofFunctionMatrix_mul A, ofFunctionMatrix_toFunctionMatrix]

/-- If matrices in the corner write `E_j` as a sum of products through `c`, then `c` is full. -/
theorem isFull_of_corner_coefficients (j : ℕ) {c : StageAlgebra n j} {κ : Type*} [Fintype κ]
    {X Y : κ → Matrix (EIdx n j) (EIdx n j) C(baseX n j, ℂ)}
    (hX : ∀ k, Eproj n j * X k * Eproj n j = X k) (hY : ∀ k, Eproj n j * Y k * Eproj n j = Y k)
    (hsum : (∑ k, X k * toFunctionMatrix (c : SectionAlgebra (baseX n j) (EIdx n j)) * Y k)
      = Eproj n j) : GroupApproximation.LIX.IsFull c := by
  refine LIX.isFull_of_sum_eq_one
    (x := fun k => (⟨ofFunctionMatrix (X ((Fintype.equivFin κ).symm k)),
      ofFunctionMatrix_mem_stage n j (hX _)⟩ : StageAlgebra n j))
    (y := fun k => (⟨ofFunctionMatrix (Y ((Fintype.equivFin κ).symm k)),
      ofFunctionMatrix_mem_stage n j (hY _)⟩ : StageAlgebra n j)) ?_
  refine corner_ext ?_
  rw [coe_stageAlgebra_one, coe_corner_sum,
    Finset.sum_congr rfl fun k _ => coe_stage_mul_mul n j c
      (ofFunctionMatrix_mem_stage n j (hX ((Fintype.equivFin κ).symm k)))
      (ofFunctionMatrix_mem_stage n j (hY ((Fintype.equivFin κ).symm k))),
    ← ofFunctionMatrix_sum,
    Fintype.sum_equiv (Fintype.equivFin κ).symm _
      (fun k => X k * toFunctionMatrix (c : SectionAlgebra (baseX n j) (EIdx n j)) * Y k)
      (fun _ => rfl), hsum]
  rfl

/-- **A section of `End E_j` that vanishes in no fibre is full in `A_j`.**

`X := aᴴ a` lies in the corner and `Tr X : C(X_j, ℂ)` is nowhere zero, hence invertible;
scaling the left coefficients of the matrix-unit averaging by that inverse expresses the
unit exactly, so no ε is needed. -/
theorem isFull_of_forall_stageEval_ne_zero (j : ℕ) {c : StageAlgebra n j}
    (hc : ∀ w, stageEval n j w c ≠ 0) :
    GroupApproximation.LIX.IsFull c := by
  have hE : Eproj n j * Eproj n j = Eproj n j :=
    (isStarProjection_Eproj n j).isIdempotentElem.eq
  have hEs := conjTranspose_eq_of_isStarProjection (isStarProjection_Eproj n j)
  have hM := toFunctionMatrix_mem_corner c
  obtain ⟨t, ht⟩ := exists_mul_trace_eq_one
    (toFunctionMatrix (c : SectionAlgebra (baseX n j) (EIdx n j))) hc
  obtain ⟨X, Y, hX, hY, hsum⟩ := exists_corner_coefficients hE hEs (idem_left_unit hE hM) ht
    (sum_single_conj n j _ (corner_gram hEs (idem_right_unit hE hM)))
  exact isFull_of_corner_coefficients n j hX hY hsum

/-- **The stage-level fullness input the simplicity argument consumes.**  If `b ∈ A_i` does
not vanish at the stage point `x_i`, then `φ_i(b)` is full in `A_{i+1}`. -/
theorem isFull_connect_of_stageEval_ne_zero (i : ℕ) {b : StageAlgebra n i}
    (hb : stageEval n i (stagePoint n i) b ≠ 0) :
    GroupApproximation.LIX.IsFull (connect n i b) :=
  isFull_of_forall_stageEval_ne_zero n (i + 1) (stageEval_connect_ne_zero n i hb)


end Gen

/-! ### The `n = 2` instance -/

/-- **A section of `End E_j` that vanishes in no fibre is full in `A_j`.** -/
theorem isFull_of_forall_stageEval_ne_zero (j : ℕ) {c : StageAlgebra j}
    (hc : ∀ w, stageEval j w c ≠ 0) : GroupApproximation.LIX.IsFull c :=
  Gen.isFull_of_forall_stageEval_ne_zero 2 j hc

/-- **The stage-level fullness input the simplicity argument consumes.**  If `b ∈ A_i` does
not vanish at the stage point `x_i`, then `φ_i(b)` is full in `A_{i+1}`. -/
theorem isFull_connect_of_stageEval_ne_zero (i : ℕ) {b : StageAlgebra i}
    (hb : stageEval i (stagePoint i) b ≠ 0) :
    GroupApproximation.LIX.IsFull (connect i b) :=
  Gen.isFull_connect_of_stageEval_ne_zero 2 i hb

end

end STW59
end GroupApproximation
