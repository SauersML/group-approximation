import Mathlib
import GroupApproximation.Growth.Rings.Defs

/-!
# The mean over the clocks as the exponential of a bounded operator

For bounded functions `f` the mean `R.semi t f` over the rings of finitely many Poisson clocks is
`exp (t * genOp R) f`, where `genOp R f x = ∑ i, rate i * (f (move i x) - f x)` is a bounded operator
on the bounded functions.  From this one gets the semigroup property and the derivative in `t` in the
norm, which is more than the derivative for each start.

* `semi_eq_flow`: the two agree, and `hasSum_semi`: the sum over the rings converges.
* `flow_const`, `flow_nonneg`, `flow_add`, `hasDerivAt_flow`.

The states carry the discrete topology, so that every function on them is continuous.
-/

set_option autoImplicit false

open Finset
open scoped Nat BoundedContinuousFunction

namespace GroupApproximation.Growth.Energy

variable {Ω I : Type*} [TopologicalSpace Ω]

/-! ### Three operators -/

/-- The value at `x` after an operator has been applied to `f`. -/
noncomputable def probe (f : Ω →ᵇ ℝ) (x : Ω) : ((Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ (Ω →ᵇ ℝ) f)

theorem probe_apply (f : Ω →ᵇ ℝ) (x : Ω) (A : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) : probe f x A = A f x :=
  rfl

/-- The value of `A f` at `x` for a sum of operators. -/
theorem sum_operator_apply {κ : Type*} (s : Finset κ) (A : κ → (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ))
    (f : Ω →ᵇ ℝ) (x : Ω) : (∑ i ∈ s, A i) f x = ∑ i ∈ s, A i f x := by
  have h : probe f x (∑ i ∈ s, A i) = ∑ i ∈ s, probe f x (A i) := map_sum (probe f x) A s
  exact h

theorem exp_smul_id (c : ℝ) : NormedSpace.exp (c • (1 : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ))) =
    Real.exp c • (1 : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  rw [← h, Real.exp_eq_exp_ℝ]

variable [DiscreteTopology Ω]

/-- Composition with a map of the states. -/
noncomputable def pull (m : Ω → Ω) : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.compContinuous ⟨m, continuous_of_discreteTopology⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun f ↦ by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ f.norm_coe_le_norm (m x)

theorem pull_apply (m : Ω → Ω) (f : Ω →ᵇ ℝ) (x : Ω) : pull m f x = f (m x) :=
  rfl

variable [Fintype I] (R : Rings Ω I)

/-- One ring of any clock, with the rates as weights. -/
noncomputable def avg : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ) :=
  ∑ i, R.rate i • pull (R.move i)

theorem avg_apply (f : Ω →ᵇ ℝ) (x : Ω) : avg R f x = ∑ i, R.rate i * f (R.move i x) := by
  rw [avg, sum_operator_apply]
  exact sum_congr rfl fun i _ ↦ rfl

/-- The generator. -/
noncomputable def genOp : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ) :=
  avg R - R.total • (1 : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ))

theorem genOp_apply (f : Ω →ᵇ ℝ) (x : Ω) :
    genOp R f x = ∑ i, R.rate i * (f (R.move i x) - f x) := by
  have h : genOp R f x = avg R f x - R.total * f x := rfl
  rw [h, avg_apply, Rings.total, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

theorem genOp_one : genOp R 1 = 0 := by
  ext x
  rw [genOp_apply]
  exact sum_eq_zero fun i _ ↦ by
    have h : (1 : Ω →ᵇ ℝ) (R.move i x) - (1 : Ω →ᵇ ℝ) x = 0 := sub_self (1 : ℝ)
    rw [h, mul_zero]

/-! ### The exponential -/

/-- The semigroup `exp (t * genOp R)`. -/
noncomputable def flow (t : ℝ) : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ) :=
  NormedSpace.exp (t • genOp R)

theorem flow_eq (t : ℝ) :
    flow R t = Real.exp (-(t * R.total)) • NormedSpace.exp (t • avg R) := by
  letI : NormedAlgebra ℚ ((Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ))
  have e : t • genOp R =
      t • avg R + (-(t * R.total)) • (1 : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) := by
    rw [genOp, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have c : Commute (t • avg R) ((-(t * R.total)) • (1 : (Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ))) :=
    (Commute.one_right (t • avg R)).smul_right _
  rw [flow, e, NormedSpace.exp_add_of_commute c, exp_smul_id, mul_smul_comm, mul_one]

theorem flow_zero : flow R 0 = 1 := by
  rw [flow, zero_smul, NormedSpace.exp_zero]

theorem flow_add (s t : ℝ) : flow R (s + t) = flow R s * flow R t := by
  letI : NormedAlgebra ℚ ((Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((Ω →ᵇ ℝ) →L[ℝ] (Ω →ᵇ ℝ))
  rw [flow, add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (genOp R)).smul_left s).smul_right t)

theorem flow_add_apply (s t : ℝ) (f : Ω →ᵇ ℝ) : flow R (s + t) f = flow R s (flow R t f) := by
  rw [flow_add]
  rfl

theorem hasDerivAt_flow (t : ℝ) : HasDerivAt (flow R) (flow R t * genOp R) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) (genOp R) t

theorem hasDerivAt_flow' (t : ℝ) : HasDerivAt (flow R) (genOp R * flow R t) t :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) (genOp R) t

theorem continuous_flow : Continuous (flow R) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_flow R t).continuousAt

/-- Constants stay as they are. -/
theorem flow_const (t : ℝ) : flow R t 1 = 1 := by
  ext x
  have h := (probe (1 : Ω →ᵇ ℝ) x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • genOp R))
  have h0 : ∀ n : ℕ, n ≠ 0 →
      probe (1 : Ω →ᵇ ℝ) x ((n ! : ℝ)⁻¹ • (t • genOp R) ^ n) = 0 := by
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      have e : ((t • genOp R) ^ (m + 1)) (1 : Ω →ᵇ ℝ) = 0 := by
        have e1 : ((t • genOp R) ^ (m + 1)) (1 : Ω →ᵇ ℝ) =
            ((t • genOp R) ^ m) (t • genOp R (1 : Ω →ᵇ ℝ)) := by
          rw [pow_succ]
          rfl
        rw [e1, genOp_one, smul_zero, map_zero]
      have e2 : (0 : Ω →ᵇ ℝ) x = 0 := rfl
      rw [map_smul, probe_apply, e, e2, smul_zero]
  have h1 : HasSum (fun n : ℕ ↦ probe (1 : Ω →ᵇ ℝ) x ((n ! : ℝ)⁻¹ • (t • genOp R) ^ n))
      (probe (1 : Ω →ᵇ ℝ) x (((0 : ℕ) ! : ℝ)⁻¹ • (t • genOp R) ^ 0)) := hasSum_single 0 h0
  have h2 : probe (1 : Ω →ᵇ ℝ) x (((0 : ℕ) ! : ℝ)⁻¹ • (t • genOp R) ^ 0) = (1 : Ω →ᵇ ℝ) x := by
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
    rfl
  rw [h2] at h1
  exact h.unique h1

/-! ### The sum over the numbers of rings, and over the rings themselves -/

theorem hasSum_flow (t : ℝ) (f : Ω →ᵇ ℝ) (x : Ω) :
    HasSum (fun n : ℕ ↦ Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * (avg R ^ n) f x)
      (flow R t f x) := by
  have h := ((probe f x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • avg R))).mul_left
      (Real.exp (-(t * R.total)))
  have e1 : flow R t f x =
      Real.exp (-(t * R.total)) * probe f x (NormedSpace.exp (t • avg R)) := by
    rw [flow_eq]
    rfl
  have e2 : (fun n : ℕ ↦ Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * (avg R ^ n) f x) =
      fun n : ℕ ↦ Real.exp (-(t * R.total)) *
        probe f x ((n ! : ℝ)⁻¹ • (t • avg R) ^ n) := by
    funext n
    rw [smul_pow, smul_smul, map_smul, smul_eq_mul, probe_apply]
    ring
  rw [e1, e2]
  exact h

theorem avg_pow_apply (n : ℕ) : ∀ (f : Ω →ᵇ ℝ) (x : Ω), (avg R ^ n) f x =
    ∑ v : Fin n → I, (∏ j, R.rate (v j)) * f (R.run x (List.ofFn v)) := by
  induction n with
  | zero =>
    intro f x
    have e : ∑ v : Fin 0 → I, (∏ j, R.rate (v j)) * f (R.run x (List.ofFn v)) = f x := by
      simp [Rings.run]
    rw [e, pow_zero]
    rfl
  | succ n ih =>
    intro f x
    have e1 : (avg R ^ (n + 1)) f x = avg R ((avg R ^ n) f) x := by
      rw [pow_succ']
      rfl
    have e2 : ∀ F : (Fin (n + 1) → I) → ℝ,
        ∑ v, F v = ∑ i, ∑ v : Fin n → I, F (Fin.cons i v) := by
      intro F
      have h1 : ∑ p : I × (Fin n → I), F (Fin.cons p.1 p.2) = ∑ v, F v :=
        Equiv.sum_comp (Fin.consEquiv fun _ ↦ I : I × (Fin n → I) ≃ (Fin (n + 1) → I)) F
      rw [← h1]
      exact Fintype.sum_prod_type' fun (i : I) (v : Fin n → I) ↦ F (Fin.cons i v)
    rw [e1, avg_apply, e2]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    have e3 : R.run x (List.ofFn (Fin.cons i v : Fin (n + 1) → I)) =
        R.run (R.move i x) (List.ofFn v) := by
      rw [List.ofFn_cons]
      rfl
    rw [e3, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

omit [TopologicalSpace Ω] [DiscreteTopology Ω] in
theorem weight_ofFn (t : ℝ) {n : ℕ} (v : Fin n → I) : R.weight t (List.ofFn v) =
    Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * ∏ j, R.rate (v j) := by
  simp only [Rings.weight, List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

variable {R}

omit [TopologicalSpace Ω] [DiscreteTopology Ω] in
theorem weight_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (l : List I) : 0 ≤ R.weight t l := by
  have h : 0 ≤ (l.map R.rate).prod := List.prod_nonneg fun a ha ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    exact hR i
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))) h

/-- The sum over the rings converges to the value of the exponential. -/
theorem hasSum_semi (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (f : Ω →ᵇ ℝ) (x : Ω) :
    HasSum (fun l : List I ↦ R.weight t l * f (R.run x l)) (flow R t f x) := by
  have key : ∀ (g : Ω →ᵇ ℝ) (n : ℕ),
      ∑ v : Fin n → I, R.weight t (List.ofFn v) * g (R.run x (List.ofFn v)) =
        Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * (avg R ^ n) g x := by
    intro g n
    rw [avg_pow_apply, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [weight_ofFn]
    ring
  have s0 : ∀ n : ℕ, ∑' v : Fin n → I, R.weight t (List.ofFn v) =
      Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * (avg R ^ n) (1 : Ω →ᵇ ℝ) x := by
    intro n
    rw [tsum_fintype, ← key 1 n]
    refine sum_congr rfl fun v _ ↦ ?_
    have h1 : (1 : Ω →ᵇ ℝ) (R.run x (List.ofFn v)) = 1 := rfl
    rw [h1, mul_one]
  have s1 : Summable fun p : Σ n : ℕ, Fin n → I ↦ R.weight t (List.ofFn p.2) :=
    (summable_sigma_of_nonneg fun p ↦ weight_nonneg hR ht (List.ofFn p.2)).2
      ⟨fun n ↦ (hasSum_fintype _).summable,
        (summable_congr s0).2 (hasSum_flow R t 1 x).summable⟩
  have s2 : Summable fun p : Σ n : ℕ, Fin n → I ↦
      R.weight t (List.ofFn p.2) * f (R.run x (List.ofFn p.2)) := by
    refine Summable.of_norm_bounded (s1.mul_right ‖f‖) fun p ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (weight_nonneg hR ht _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_nonneg hR ht _)
  have h : HasSum (fun p : Σ n : ℕ, Fin n → I ↦
      R.weight t (List.ofFn p.2) * f (R.run x (List.ofFn p.2))) (flow R t f x) := by
    refine HasSum.sigma_of_hasSum (hasSum_flow R t f x) (fun n ↦ ?_) s2
    have h1 : HasSum (fun v : Fin n → I ↦
        R.weight t (List.ofFn v) * f (R.run x (List.ofFn v)))
        (∑ v : Fin n → I, R.weight t (List.ofFn v) * f (R.run x (List.ofFn v))) :=
      hasSum_fintype _
    rw [key f n] at h1
    exact h1
  exact ((List.equivSigmaTuple (α := I)).symm.hasSum_iff
    (f := fun l : List I ↦ R.weight t l * f (R.run x l))).1 h

/-- **The mean over the clocks is the exponential of the generator.** -/
theorem semi_eq_flow (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (f : Ω →ᵇ ℝ) :
    R.semi t f = flow R t f :=
  funext fun x ↦ (hasSum_semi hR ht f x).tsum_eq

theorem flow_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Ω) : 0 ≤ flow R t f x :=
  HasSum.nonneg (fun l ↦ mul_nonneg (weight_nonneg hR ht l) (hf _)) (hasSum_semi hR ht f x)

theorem flow_le_one (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω →ᵇ ℝ} (hf : ∀ x, f x ≤ 1)
    (x : Ω) : flow R t f x ≤ 1 := by
  have h0 : ∀ y, 0 ≤ (1 - f) y := fun y ↦ by
    have h : (1 - f) y = 1 - f y := rfl
    rw [h]
    exact sub_nonneg.2 (hf y)
  have h1 : 0 ≤ flow R t (1 - f) x := flow_nonneg hR ht h0 x
  have h2 : flow R t (1 - f) x = 1 - flow R t f x := by
    rw [map_sub, flow_const]
    rfl
  linarith

end GroupApproximation.Growth.Energy
