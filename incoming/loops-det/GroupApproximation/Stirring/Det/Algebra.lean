import GroupApproximation.Stirring.Det.Statement
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# The exterior moments of products of random swaps

Lemma 4.2 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (2026). The
property itself is due to Derezinski, Liang and Mahoney.

The proof does not use exterior powers. The property `DetMean` (one determinant with a free matrix
`D`) holds for one random swap, because a determinant is affine along a rank-one change. It passes to
independent products by `det (1 - A * B) = det (1 - B * A)`, and to limits by continuity. The minors
are then read off from `D` of small rank.
-/

set_option autoImplicit false

open Filter
open scoped Topology Matrix

namespace GroupApproximation.Stirring

variable {V : Type*}

/-! ### Matrices of permutations -/

theorem permMat_apply [DecidableEq V] (π : Equiv.Perm V) (i j : V) :
    permMat π i j = if π j = i then 1 else 0 := rfl

theorem permMat_one [DecidableEq V] : permMat (1 : Equiv.Perm V) = 1 := by
  ext i j
  rw [permMat_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun e => h e.symm]

theorem permMat_mul [Fintype V] [DecidableEq V] (a b : Equiv.Perm V) :
    permMat (a * b) = permMat a * permMat b := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (b j)]
  · rw [permMat_apply, permMat_apply, permMat_apply, Equiv.Perm.mul_apply, if_pos (rfl : b j = b j),
      mul_one]
  · intro k _ hk
    rw [permMat_apply b, if_neg (Ne.symm hk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem meanMat_apply [Fintype V] [DecidableEq V] (p : Equiv.Perm V → ℝ) (i j : V) :
    meanMat p i j = ∑ π, p π * permMat π i j := by
  rw [meanMat, Matrix.sum_apply]
  rfl

/-! ### Sums over the three kinds of laws -/

theorem sum_pointLaw [Fintype V] [DecidableEq V] (π : Equiv.Perm V) (F : Equiv.Perm V → ℝ) :
    ∑ ρ, pointLaw π ρ * F ρ = F π := by
  rw [Finset.sum_eq_single π]
  · rw [pointLaw, if_pos rfl, one_mul]
  · intro ρ _ hρ
    rw [pointLaw, if_neg hρ, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_coinSwap [Fintype V] [DecidableEq V] (i j : V) (u : ℝ) (F : Equiv.Perm V → ℝ) :
    ∑ ρ, coinSwap i j u ρ * F ρ = (1 - u) * F 1 + u * F (Equiv.swap i j) := by
  rw [← sum_pointLaw 1 F, ← sum_pointLaw (Equiv.swap i j) F, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [coinSwap]
  ring

theorem sum_conv [Fintype V] [DecidableEq V] (p q F : Equiv.Perm V → ℝ) :
    ∑ π, conv p q π * F π = ∑ a, ∑ b, p a * q b * F (a * b) := by
  simp only [conv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_).symm
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]

theorem meanMat_pointLaw [Fintype V] [DecidableEq V] (π : Equiv.Perm V) :
    meanMat (pointLaw π) = permMat π := by
  ext i j
  rw [meanMat_apply]
  exact sum_pointLaw π fun ρ => permMat ρ i j

theorem meanMat_coinSwap [Fintype V] [DecidableEq V] (i j : V) (u : ℝ) :
    meanMat (coinSwap i j u) = (1 - u) • (1 : Matrix V V ℝ) + u • permMat (Equiv.swap i j) := by
  ext a b
  rw [meanMat_apply, sum_coinSwap i j u fun ρ => permMat ρ a b, permMat_one]
  rfl

theorem meanMat_conv [Fintype V] [DecidableEq V] (p q : Equiv.Perm V → ℝ) :
    meanMat (conv p q) = meanMat p * meanMat q := by
  ext i j
  rw [meanMat_apply, sum_conv p q fun π => permMat π i j, Matrix.mul_apply]
  symm
  calc ∑ k, meanMat p i k * meanMat q k j
      = ∑ k, ∑ a, ∑ b, p a * permMat a i k * (q b * permMat b k j) :=
        Finset.sum_congr rfl fun k _ => by
          rw [meanMat_apply, meanMat_apply, Finset.sum_mul_sum]
    _ = ∑ a, ∑ k, ∑ b, p a * permMat a i k * (q b * permMat b k j) := Finset.sum_comm
    _ = ∑ a, ∑ b, p a * q b * permMat (a * b) i j :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [permMat_mul, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring

/-! ### One random swap -/

/-- A determinant is affine along a rank-one change of the matrix. -/
theorem det_add_smul_vecMulVec [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (x y : V → ℝ)
    (t : ℝ) :
    (A + t • Matrix.vecMulVec x y).det =
      (1 - t) * A.det + t * (A + Matrix.vecMulVec x y).det := by
  have key : ∀ s : ℝ, (A + s • Matrix.vecMulVec x y).det =
      s * (Matrix.updateRow (Matrix.fromBlocks A (-Matrix.replicateCol Unit x) 0
          (1 : Matrix Unit Unit ℝ)) (Sum.inr ()) (Sum.elim y fun _ => 1)).det +
      (1 - s) * (Matrix.updateRow (Matrix.fromBlocks A (-Matrix.replicateCol Unit x) 0
          (1 : Matrix Unit Unit ℝ)) (Sum.inr ()) (Sum.elim (fun _ => 0) fun _ => 1)).det := by
    intro s
    rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add]
    have e1 : A + s • Matrix.vecMulVec x y =
        A - -Matrix.replicateCol Unit x * s • Matrix.replicateRow Unit y := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.mul_apply, Matrix.neg_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
      ring
    rw [e1, ← Matrix.det_fromBlocks_one₂₂]
    refine congrArg Matrix.det ?_
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.updateRow_apply]
  have h1 := key 1
  have h0 := key 0
  rw [one_smul, one_mul, sub_self, zero_mul, add_zero] at h1
  rw [zero_smul, add_zero, zero_mul, zero_add, sub_zero, one_mul] at h0
  rw [key t, h1, h0]
  ring

theorem permMat_swap [DecidableEq V] (i j : V) :
    permMat (Equiv.swap i j) = 1 - Matrix.vecMulVec
      (Pi.single i 1 - Pi.single j 1 : V → ℝ) (Pi.single i 1 - Pi.single j 1 : V → ℝ) := by
  ext a b
  rw [permMat_apply, Equiv.swap_apply_def, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply]
  simp only [Pi.sub_apply, Pi.single_apply]
  grind

theorem detMean_coinSwap [Fintype V] [DecidableEq V] (i j : V) (u : ℝ) :
    DetMean (coinSwap i j u) := by
  intro D
  rw [sum_coinSwap i j u fun π => (1 - D * permMat π).det, meanMat_coinSwap, permMat_one,
    Matrix.mul_one, permMat_swap]
  generalize (Pi.single i 1 - Pi.single j 1 : V → ℝ) = w
  have e1 : 1 - D * (1 - Matrix.vecMulVec w w) = 1 - D + Matrix.vecMulVec (D *ᵥ w) w := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec]
    abel
  have e2 : 1 - D * ((1 - u) • (1 : Matrix V V ℝ) + u • (1 - Matrix.vecMulVec w w)) =
      1 - D + u • Matrix.vecMulVec (D *ᵥ w) w := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_vecMulVec, sub_smul, one_smul, smul_sub]
    abel
  rw [e1, e2, det_add_smul_vecMulVec]

/-! ### Products and limits -/

theorem detMean_pointLaw [Fintype V] [DecidableEq V] (π : Equiv.Perm V) :
    DetMean (pointLaw π) := by
  intro D
  rw [meanMat_pointLaw]
  exact sum_pointLaw π fun ρ => (1 - D * permMat ρ).det

theorem DetMean.conv [Fintype V] [DecidableEq V] {p q : Equiv.Perm V → ℝ} (hp : DetMean p)
    (hq : DetMean q) : DetMean (conv p q) := by
  intro D
  rw [sum_conv p q fun π => (1 - D * permMat π).det, meanMat_conv]
  have h : ∀ a, ∑ b, p a * q b * (1 - D * permMat (a * b)).det =
      p a * (1 - meanMat q * D * permMat a).det := by
    intro a
    calc ∑ b, p a * q b * (1 - D * permMat (a * b)).det
        = p a * ∑ b, q b * (1 - D * permMat a * permMat b).det := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [permMat_mul, ← Matrix.mul_assoc]
          ring
      _ = p a * (1 - meanMat q * D * permMat a).det := by
          rw [hq, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => h a, hp (meanMat q * D), Matrix.mul_assoc,
    Matrix.det_one_sub_mul_comm, Matrix.mul_assoc]

theorem DetMean.lim [Fintype V] [DecidableEq V] {p : ℕ → Equiv.Perm V → ℝ}
    {q : Equiv.Perm V → ℝ} (hp : ∀ n, DetMean (p n)) (h : Tendsto p atTop (𝓝 q)) :
    DetMean q := by
  intro D
  have c1 : Continuous fun r : Equiv.Perm V → ℝ => ∑ π, r π * (1 - D * permMat π).det :=
    continuous_finsetSum _ fun π _ => (continuous_apply π).mul continuous_const
  have c2 : Continuous fun r : Equiv.Perm V → ℝ => (1 - D * meanMat r).det := by
    have c3 : Continuous fun r : Equiv.Perm V → ℝ => meanMat r :=
      continuous_finsetSum _ fun π _ => (continuous_apply π).smul continuous_const
    exact Continuous.matrix_det (continuous_const.sub (continuous_const.matrix_mul c3))
  exact tendsto_nhds_unique ((c1.tendsto q).comp h)
    (((c2.tendsto q).comp h).congr fun n => (hp n D).symm)

/-- Products of independent random swaps and fixed permutations, and limits of such laws, preserve
the determinants `det (1 - D * _)` in the mean. -/
theorem SwapLaw.detMean [Fintype V] [DecidableEq V] {p : Equiv.Perm V → ℝ} (h : SwapLaw p) :
    DetMean p := by
  induction h with
  | point π => exact detMean_pointLaw π
  | coin i j u _ _ => exact detMean_coinSwap i j u
  | mul _ _ hp hq => exact hp.conv hq
  | lim _ h ih => exact DetMean.lim ih h

/-! ### The minors -/

/-- A shifted minor as a determinant of the full size. -/
theorem det_smul_one_add_submatrix [Fintype V] [DecidableEq V] {k : ℕ} (f g : Fin k → V) {s : ℝ}
    (hs : s ≠ 0) (M : Matrix V V ℝ) :
    (s • (1 : Matrix (Fin k) (Fin k) ℝ) + M.submatrix f g).det =
      s ^ k * (1 - -(s⁻¹ • ((1 : Matrix V V ℝ).submatrix id g *
        (1 : Matrix V V ℝ).submatrix f id)) * M).det := by
  have e : M.submatrix f g =
      (1 : Matrix V V ℝ).submatrix f id * M * (1 : Matrix V V ℝ).submatrix id g := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  generalize (1 : Matrix V V ℝ).submatrix f id = F at e ⊢
  generalize (1 : Matrix V V ℝ).submatrix id g = G at e ⊢
  have e2 : s • (1 : Matrix (Fin k) (Fin k) ℝ) + M.submatrix f g = s • (1 + s⁻¹ • F * M * G) := by
    rw [e, smul_add, Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [e2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm]
  refine congrArg (fun A : Matrix V V ℝ => s ^ k * A.det) ?_
  simp only [Matrix.neg_mul, sub_neg_eq_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem DetMean.exteriorMoments [Fintype V] [DecidableEq V] {p : Equiv.Perm V → ℝ}
    (h : DetMean p) : ExteriorMoments p := by
  intro k f g
  have c : ∀ M : Matrix (Fin k) (Fin k) ℝ,
      Continuous fun s : ℝ => (s • (1 : Matrix (Fin k) (Fin k) ℝ) + M).det := fun M =>
    Continuous.matrix_det ((continuous_id.smul continuous_const).add continuous_const)
  have c1 : Continuous fun s : ℝ =>
      ∑ π, p π * (s • (1 : Matrix (Fin k) (Fin k) ℝ) + (permMat π).submatrix f g).det :=
    continuous_finsetSum _ fun π _ => continuous_const.mul (c _)
  have hs : Set.EqOn
      (fun s : ℝ => ∑ π, p π * (s • (1 : Matrix (Fin k) (Fin k) ℝ) + (permMat π).submatrix f g).det)
      (fun s : ℝ => (s • (1 : Matrix (Fin k) (Fin k) ℝ) + (meanMat p).submatrix f g).det)
      ({0}ᶜ : Set ℝ) := by
    intro s hs
    have hs0 : s ≠ 0 := hs
    simp only [det_smul_one_add_submatrix f g hs0]
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => by ring
  have e := congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) c1 (c _) hs) 0
  simpa only [zero_smul, zero_add] using e

/-- Lemma 4.2: for products of independent random swaps and fixed permutations, and for limits of
such laws, the mean of every minor is the minor of the mean. -/
theorem SwapLaw.exteriorMoments [Fintype V] [DecidableEq V] {p : Equiv.Perm V → ℝ}
    (h : SwapLaw p) : ExteriorMoments p :=
  h.detMean.exteriorMoments

end GroupApproximation.Stirring
