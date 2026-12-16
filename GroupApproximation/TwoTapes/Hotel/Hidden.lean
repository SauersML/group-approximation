import GroupApproximation.TwoTapes.Hide

/-!
# The list with the hidden switches

For a list `Y` and switches `x e`, all equally likely, `hidden x Y` is the list `H(Y) = YYYQYYY` of the text, where `Q` is
the mixture of the switches.

* `full_hidden`, `lsym_hidden`: `H(Y)` is full and symmetric if `Y` is and the switches are Hermitian;
* `lconj_hidden`: a unitary matrix moves `H(Y)` by moving the switches and `Y`;
* `hidden_close`: the errors of the six factors `Y` and of the switch add up;
* `cov_hidden_congr`: rotating `Y` rotates `H(Y)`.
-/

namespace GroupApproximation.TwoTapes.Hotel

open Matrix

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ A : Type*} [Fintype ι] [Fintype κ] [Fintype A]

/-- `YYY`, all products of three members. -/
def cube (Y : ι → Mat d) : (ι × ι) × ι → Mat d := lmul (lmul Y Y) Y

/-- The list `YYYxYYY`, for one matrix `x`. -/
def around1 (x : Mat d) (Y : ι → Mat d) : ((ι × ι) × ι) × ((ι × ι) × ι) → Mat d :=
  lmul (fun p => cube Y p * x) (cube Y)

/-- `H(Y) = YYYQYYY`, the mixture of the lists `YYYxYYY` over all switches `x`. -/
def hidden (x : A → UMat d) (Y : ι → Mat d) : A × (((ι × ι) × ι) × ((ι × ι) × ι)) → Mat d :=
  lavg fun e => around1 (x e : Mat d) Y

/-! ### One unitary factor -/

theorem lnorm_mulu (Z : ι → Mat d) (u : UMat d) : lnorm (fun i => Z i * (u : Mat d)) = lnorm Z := by
  simp only [lnorm, lsq, msq_mul_unitary]

theorem gramR_mulu (Z : ι → Mat d) (u : UMat d) :
    gramR (fun i => Z i * (u : Mat d)) = (u : Mat d)ᴴ * gramR Z * (u : Mat d) := by
  have h : ∀ i, (Z i * (u : Mat d))ᴴ * (Z i * (u : Mat d)) = (u : Mat d)ᴴ * ((Z i)ᴴ * Z i) * (u : Mat d) :=
    fun i => by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  simp only [gramR, h]
  rw [Matrix.mul_sum, Matrix.sum_mul]

theorem gramL_mulu (Z : ι → Mat d) (u : UMat d) : gramL (fun i => Z i * (u : Mat d)) = gramL Z := by
  have h : ∀ i, Z i * (u : Mat d) * (Z i * (u : Mat d))ᴴ = Z i * (Z i)ᴴ := fun i => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (u : Mat d), coe_mul_conjTranspose, Matrix.one_mul]
  simp only [gramL, h]

theorem full_mulu {Z : ι → Mat d} (hZ : Full Z) (u : UMat d) : Full fun i => Z i * (u : Mat d) :=
  ⟨by rw [gramR_mulu, hZ.1, Matrix.mul_one, coe_conjTranspose_mul], by rw [gramL_mulu, hZ.2]⟩

theorem bdd_mulu {Z : ι → Mat d} (hZ : Bdd Z) (u : UMat d) : Bdd fun i => Z i * (u : Mat d) := by
  constructor
  · have h := posSemidef_one_sub_conj u⁻¹ hZ.1
    rw [coe_inv_eq, conjTranspose_conjTranspose] at h
    rw [gramR_mulu]
    exact h
  · rw [gramL_mulu]
    exact hZ.2

/-- Errors in a product with one matrix behind add up. -/
theorem right_close (b : Mat d) (u : UMat d) {Z : ι → Mat d} (hZ : Bdd Z) (Z' : ι → Mat d) :
    lnorm ((fun i => Z i * b) - fun i => Z' i * (u : Mat d)) ≤ mnorm (b - (u : Mat d)) + lnorm (Z - Z') := by
  have e : ((fun i => Z i * b) - fun i => Z' i * (u : Mat d))
      = (fun i => Z i * (b - (u : Mat d))) + fun i => (Z - Z') i * (u : Mat d) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  refine (lnorm_add_le _ _).trans (add_le_add ?_ (lnorm_mulu (Z - Z') u).le)
  exact Real.sqrt_le_sqrt (lsq_mul_right_le (b - (u : Mat d)) hZ.1)

theorem lconj_mulu (u y : UMat d) (Z : ι → Mat d) :
    lconj u (fun i => Z i * (y : Mat d)) = fun i => lconj u Z i * ((u * y * u⁻¹ : UMat d) : Mat d) := by
  funext i
  show (u : Mat d) * (Z i * (y : Mat d)) * (u : Mat d)ᴴ
    = (u : Mat d) * Z i * (u : Mat d)ᴴ * ((u : Mat d) * (y : Mat d) * (u : Mat d)ᴴ)
  calc (u : Mat d) * (Z i * (y : Mat d)) * (u : Mat d)ᴴ
      = (u : Mat d) * Z i * 1 * ((y : Mat d) * (u : Mat d)ᴴ) := by
        rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← coe_conjTranspose_mul u]; simp only [Matrix.mul_assoc]

/-! ### Products of three -/

theorem full_cube {Y : ι → Mat d} (hY : Full Y) : Full (cube Y) := (hY.lmul hY).lmul hY

theorem bdd_cube {Y : ι → Mat d} (hY : Bdd Y) : Bdd (cube Y) := (hY.lmul hY).lmul hY

theorem lsym_cube {Y : ι → Mat d} (hY : LSym Y) : LSym (cube Y) := hY.mul_mul hY

theorem lconj_cube (u : UMat d) (Y : ι → Mat d) : lconj u (cube Y) = cube (lconj u Y) := by
  rw [cube, lconj_lmul, lconj_lmul, cube]

theorem cube_close {Y Y' : ι → Mat d} (h : Bdd Y) (h' : Bdd Y') :
    lnorm (cube Y - cube Y') ≤ 3 * lnorm (Y - Y') := by
  have h1 := lnorm_lmul_sub_le (X := lmul Y Y) (X' := lmul Y' Y') (Y := Y) (Y' := Y') (h'.lmul h') h
  have h2 := lnorm_lmul_sub_le (X := Y) (X' := Y') (Y := Y) (Y' := Y') h' h
  unfold cube
  linarith

theorem cov_cube_congr {Y : ι → Mat d} {Y' : κ → Mat d} (h : cov Y = cov Y') :
    cov (cube Y) = cov (cube Y') := cov_lmul_congr (cov_lmul_congr h h) h

/-! ### One switch -/

theorem full_around1 (x : UMat d) {Y : ι → Mat d} (hY : Full Y) : Full (around1 (x : Mat d) Y) :=
  (full_mulu (full_cube hY) x).lmul (full_cube hY)

theorem around1_neg (x : Mat d) (Y : ι → Mat d) : around1 (-x) Y = -around1 x Y := by
  funext q
  show cube Y q.1 * -x * cube Y q.2 = -(cube Y q.1 * x * cube Y q.2)
  rw [Matrix.mul_neg, Matrix.neg_mul]

theorem lconj_around1 (u x : UMat d) (Y : ι → Mat d) :
    lconj u (around1 (x : Mat d) Y) = around1 ((u * x * u⁻¹ : UMat d) : Mat d) (lconj u Y) := by
  rw [around1, lconj_lmul, lconj_mulu, lconj_cube, around1]

/-- The errors of the seven factors add up. -/
theorem around1_close (x : Mat d) (x' : UMat d) {Y Y' : ι → Mat d} (h : Bdd Y) (h' : Bdd Y') :
    lnorm (around1 x Y - around1 (x' : Mat d) Y') ≤ mnorm (x - (x' : Mat d)) + 6 * lnorm (Y - Y') := by
  have h1 := lnorm_lmul_sub_le (X := fun p => cube Y p * x) (X' := fun p => cube Y' p * (x' : Mat d))
    (Y := cube Y) (Y' := cube Y') (bdd_mulu (bdd_cube h') x') (bdd_cube h)
  have h2 := right_close x x' (bdd_cube h) (cube Y')
  have h3 := cube_close h h'
  unfold around1
  linarith

theorem cov_around1_congr (x : Mat d) {Y : ι → Mat d} {Y' : κ → Mat d} (h : cov Y = cov Y') :
    cov (around1 x Y) = cov (around1 x Y') := by
  have h1 : cov (fun p => cube Y p * x) = cov fun p => cube Y' p * x :=
    cov_map_congr (LinearMap.mulRight ℂ x) (cov_cube_congr h)
  exact cov_lmul_congr h1 (cov_cube_congr h)

theorem lsym_around1 {x : Mat d} (hx : xᴴ = x) {Y : ι → Mat d} (hY : LSym Y) : LSym (around1 x Y) := by
  have h1 : ladj (fun p => cube Y p * x) = fun p => x * ladj (cube Y) p := by
    funext p
    simp only [ladj, conjTranspose_mul, hx]
  have h2 : cov (fun p => x * ladj (cube Y) p) = cov fun p => x * cube Y p :=
    cov_map_congr (LinearMap.mulLeft ℂ x) (lsym_cube hY)
  have h3 : lmul (cube Y) (fun p => x * cube Y p) = around1 x Y := by
    funext q
    exact (Matrix.mul_assoc _ _ _).symm
  show cov (ladj (around1 x Y)) = cov (around1 x Y)
  calc cov (ladj (around1 x Y)) = cov (lmul (ladj (cube Y)) (ladj fun p => cube Y p * x)) :=
        cov_ladj_lmul _ _
    _ = cov (lmul (cube Y) fun p => x * cube Y p) := by
        rw [h1]
        exact cov_lmul_congr (lsym_cube hY) h2
    _ = cov (around1 x Y) := by rw [h3]

/-! ### All switches -/

theorem full_hidden [Nonempty A] (x : A → UMat d) {Y : ι → Mat d} (hY : Full Y) : Full (hidden x Y) :=
  Full.lavg fun e => full_around1 (x e) hY

theorem lsym_hidden {x : A → UMat d} (hx : ∀ e, (x e : Mat d)ᴴ = (x e : Mat d)) {Y : ι → Mat d}
    (hY : LSym Y) : LSym (hidden x Y) := LSym.lavg fun e => lsym_around1 (hx e) hY

/-- A unitary matrix moves `H(Y)` by moving the switches and `Y`. -/
theorem lconj_hidden (u : UMat d) (x : A → UMat d) (Y : ι → Mat d) :
    lconj u (hidden x Y) = hidden (fun e => u * x e * u⁻¹) (lconj u Y) := by
  rw [hidden, lconj_lavg, hidden]
  congr 1
  funext e
  exact lconj_around1 u (x e) Y

/-- The errors of the factors add up. -/
theorem hidden_close {x x' : A → UMat d} {Y Y' : ι → Mat d} (h : Bdd Y) (h' : Bdd Y') {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ e, mnorm ((x e : Mat d) - (x' e : Mat d)) ≤ δ) :
    lnorm (hidden x Y - hidden x' Y') ≤ δ + 6 * lnorm (Y - Y') := by
  have h0 : 0 ≤ δ + 6 * lnorm (Y - Y') := by linarith [lnorm_nonneg (Y - Y')]
  exact lnorm_lavg_sub_le h0 fun e => (around1_close _ (x' e) h h').trans (add_le_add (hx e) le_rfl)

/-- Rotating `Y` rotates `H(Y)`. -/
theorem cov_hidden_congr (x : A → UMat d) {Y : ι → Mat d} {Y' : κ → Mat d} (h : cov Y = cov Y') :
    cov (hidden x Y) = cov (hidden x Y') := by
  rw [hidden, hidden, cov_lavg, cov_lavg]
  exact Finset.sum_congr rfl fun e _ => by rw [cov_around1_congr (x e : Mat d) h]

end

end GroupApproximation.TwoTapes.Hotel
