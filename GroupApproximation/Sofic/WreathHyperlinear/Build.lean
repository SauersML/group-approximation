import GroupApproximation.Sofic.WreathHyperlinear.System
import GroupApproximation.Sofic.WreathHyperlinear.Thin

/-!
# The lamp system of two unitary models

From unitaries `u h` over `Y`, unitaries `v a` over `Z` with `v 1 = 1`, and a
projection `P₀` over `Y` tensored with an auxiliary space, build a lamp system:
`U h` is `u h` on the first factor, `V a` is `v a` on the last one.
-/

namespace GroupApproximation.WreathHyp

open Matrix
open scoped Kronecker

/-- The basis of the model space: `Y`, its flattening partner, the colourings, and `Z`. -/
abbrev Space (Y Z : Type) (r : ℕ) : Type :=
  ((Y × Y) × (Y × Y → Fin (r + 1))) × Z

section Lift

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (r : ℕ)

/-- A matrix over `Y`, acting on the first factor of the model space. -/
noncomputable def lft (m : Matrix Y Y ℂ) : Matrix (Space Y Z r) (Space Y Z r) ℂ :=
  ((m ⊗ₖ (1 : Matrix Y Y ℂ))
    ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ))
    ⊗ₖ (1 : Matrix Z Z ℂ)

theorem lft_mem {m : Matrix Y Y ℂ} (hm : m ∈ Matrix.unitaryGroup Y ℂ) :
    lft (Z := Z) r m ∈ Matrix.unitaryGroup (Space Y Z r) ℂ :=
  kronecker_mem (kronecker_mem (kronecker_mem hm (Submonoid.one_mem _))
    (Submonoid.one_mem _)) (Submonoid.one_mem _)

theorem lft_mul (m m' : Matrix Y Y ℂ) :
    lft (Z := Z) r m * lft r m' = lft r (m * m') := by
  rw [lft, lft, lft, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one]

omit [Fintype Z] in
theorem lft_sub (m m' : Matrix Y Y ℂ) :
    lft (Z := Z) r (m - m') = lft r m - lft r m' := by
  rw [lft, lft, lft, sub_kron, sub_kron, sub_kron]

omit [Fintype Z] in
theorem lft_smul (c : ℂ) (m : Matrix Y Y ℂ) :
    lft (Z := Z) r (c • m) = c • lft r m := by
  rw [lft, lft, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker]

omit [Fintype Z] in
theorem lft_conjTranspose (m : Matrix Y Y ℂ) :
    (lft (Z := Z) r m)ᴴ = lft r mᴴ := by
  rw [lft, lft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one]

theorem nrm_lft [Nonempty Y] [Nonempty Z] (m : Matrix Y Y ℂ) :
    nrm (lft (Z := Z) r m) = nrm m := by
  rw [lft, nrm_kronecker, nrm_kronecker, nrm_kronecker, nrm_one, nrm_one, nrm_one,
    mul_one, mul_one, mul_one]

end Lift

section Build

variable {A H : Type*} [Group A] [Group H] {Y Z : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] (r : ℕ)

/-- The lamp system of two unitary models and a thin projection. -/
noncomputable def mkSystem (u : H → Matrix Y Y ℂ) (v : A → Matrix Z Z ℂ)
    (P₀ : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
      ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ)
    (hu : ∀ h, u h ∈ Matrix.unitaryGroup Y ℂ)
    (hv : ∀ a, v a ∈ Matrix.unitaryGroup Z ℂ) (hv1 : v 1 = 1) (hP : IsProj P₀) :
    LampSystem A H (Space Y Z r) where
  U h := lft r (u h)
  V a := (1 : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
    ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ) ⊗ₖ v a
  P := P₀ ⊗ₖ (1 : Matrix Z Z ℂ)
  U_mem h := lft_mem r (hu h)
  V_mem a := kronecker_mem (Submonoid.one_mem _) (hv a)
  V_one := by rw [hv1, Matrix.one_kronecker_one]
  P_proj :=
    { herm := by
        rw [Matrix.conjTranspose_kronecker, hP.herm, Matrix.conjTranspose_one]
      idem := by rw [← Matrix.mul_kronecker_mul, hP.idem, Matrix.mul_one] }
  U_V h a := kronecker_one_comm _ (v a)
  P_V a := kronecker_one_comm P₀ (v a)

variable {u : H → Matrix Y Y ℂ} {v : A → Matrix Z Z ℂ}
  {P₀ : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
    ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ}
  (hu : ∀ h, u h ∈ Matrix.unitaryGroup Y ℂ)
  (hv : ∀ a, v a ∈ Matrix.unitaryGroup Z ℂ) (hv1 : v 1 = 1) (hP : IsProj P₀)
  [Nonempty Y] [Nonempty Z]

/-- The base unitaries are as multiplicative as those of the model. -/
theorem mkSystem_U_defect (h x : H) :
    nrm ((mkSystem r u v P₀ hu hv hv1 hP).U h * (mkSystem r u v P₀ hu hv hv1 hP).U x
      - (mkSystem r u v P₀ hu hv hv1 hP).U (h * x))
      = nrm (u (h * x) - u h * u x) := by
  show nrm (lft (Z := Z) r (u h) * lft r (u x) - lft r (u (h * x))) = _
  rw [lft_mul, ← lft_sub, nrm_lft, nrm_sub_comm]

omit [Nonempty Z] in
/-- The lamp unitaries are as multiplicative as those of the model. -/
theorem mkSystem_V_defect (a b : A) :
    nrm ((mkSystem r u v P₀ hu hv hv1 hP).V a * (mkSystem r u v P₀ hu hv hv1 hP).V b
      - (mkSystem r u v P₀ hu hv hv1 hP).V (a * b))
      = nrm (v (a * b) - v a * v b) := by
  show nrm ((1 : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
      ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ) ⊗ₖ v a
    * (1 : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
      ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ) ⊗ₖ v b
    - (1 : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
      ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ) ⊗ₖ v (a * b)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← kron_sub, nrm_kronecker, nrm_one,
    one_mul, nrm_sub_comm]

/-- The base unitaries are as far apart, up to a scalar, as those of the model. -/
theorem mkSystem_U_sep (h h' : H) (c : ℂ) :
    nrm ((mkSystem r u v P₀ hu hv hv1 hP).U h
      - c • (mkSystem r u v P₀ hu hv hv1 hP).U h') = nrm (u h - c • u h') := by
  show nrm (lft (Z := Z) r (u h) - c • lft r (u h')) = _
  rw [← lft_smul, ← lft_sub, nrm_lft]

omit [Nonempty Y] in
theorem mkSystem_nrm_P : nrm (mkSystem r u v P₀ hu hv hv1 hP).P = nrm P₀ := by
  show nrm (P₀ ⊗ₖ (1 : Matrix Z Z ℂ)) = _
  rw [nrm_kronecker, nrm_one, mul_one]

omit [Nonempty Y] [Nonempty Z] in
/-- On the thin projection, lamps are apart in proportion to its norm. -/
theorem mkSystem_P_sep (a b : A) (c : ℂ) :
    nrm ((mkSystem r u v P₀ hu hv hv1 hP).P
      * ((mkSystem r u v P₀ hu hv hv1 hP).V a
        - c • (mkSystem r u v P₀ hu hv hv1 hP).V b)) = nrm P₀ * nrm (v a - c • v b) := by
  show nrm (P₀ ⊗ₖ (1 : Matrix Z Z ℂ)
    * ((1 : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
        ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ) ⊗ₖ v a
      - c • ((1 : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
        ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ) ⊗ₖ v b))) = _
  rw [← Matrix.kronecker_smul, ← kron_sub, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, nrm_kronecker]

/-- Two translates of the thin projection overlap as much as the compression says. -/
theorem mkSystem_overlap (x y : H) :
    nrm ((mkSystem r u v P₀ hu hv hv1 hP).p x * (mkSystem r u v P₀ hu hv hv1 hP).p y)
      = nrm (P₀ * ((((u x)ᴴ * u y) ⊗ₖ (1 : Matrix Y Y ℂ))
          ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ)) * P₀) := by
  rw [LampSystem.nrm_p_mul_p]
  show nrm (P₀ ⊗ₖ (1 : Matrix Z Z ℂ) * ((lft (Z := Z) r (u x))ᴴ * lft r (u y))
    * P₀ ⊗ₖ (1 : Matrix Z Z ℂ)) = _
  rw [lft_conjTranspose, lft_mul, lft, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one]
  rw [nrm_kronecker, nrm_one, mul_one]

end Build

end GroupApproximation.WreathHyp
