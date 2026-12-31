/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Proj

/-!
# Square summable cochains and sparse matrices
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

/-- Square summable functions. -/
abbrev L2 (I : Type*) := lp (fun _ : I => ℂ) 2

variable {I J : Type*}

theorem memL2_iff {f : I → ℂ} : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num

theorem norm_sq_L2 (v : L2 I) : ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  norm_num at h
  exact h

theorem summable_L2 (v : L2 I) : Summable fun i => ‖v i‖ ^ 2 := memL2_iff.1 (lp.memℓp v)

section Single

variable [DecidableEq I]

/-- The basis vector. -/
def e (i : I) : L2 I := lp.single 2 i 1

theorem inner_e (i : I) (v : L2 I) : ⟪e i, v⟫_ℂ = v i := by
  rw [e, lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem e_apply (i j : I) : (e i : L2 I) j = if j = i then 1 else 0 := by
  unfold e
  rw [lp.single_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem norm_e (i : I) : ‖(e i : L2 I)‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]
  simp

theorem hasSum_e (v : L2 I) : HasSum (fun i => v i • e i) v := by
  have h := lp.hasSum_single (p := 2) (by norm_num) v
  refine h.congr_fun fun i => ?_
  rw [e, ← lp.single_smul]
  simp

/-- Operators are determined on the basis. -/
theorem clm_ext_e {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {S T : L2 I →L[ℂ] M}
    (h : ∀ i, S (e i) = T (e i)) : S = T := by
  ext v
  have h1 := (hasSum_e v).mapL S
  have h2 := (hasSum_e v).mapL T
  simp only [map_smul, h] at h1 h2
  exact h1.unique h2

end Single

/-- A field of vectors with measurable coefficients is measurable. -/
theorem stronglyMeasurable_L2 [Countable I] {Ω : Type*} [MeasurableSpace Ω] {u : Ω → L2 I}
    (h : ∀ i, Measurable fun ω => u ω i) : StronglyMeasurable u := by
  classical
  refine stronglyMeasurable_of_tendsto (u := (atTop : Filter (Finset I)))
    (f := fun s ω => ∑ i ∈ s, u ω i • e i)
    (fun s => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (h i).stronglyMeasurable.smul_const _)
    (tendsto_pi_nhds.2 fun ω => hasSum_e (u ω))

theorem measurable_coeff {Ω : Type*} [MeasurableSpace Ω] {u : Ω → L2 I}
    (h : StronglyMeasurable u) (i : I) : Measurable fun ω => u ω i := by
  classical
  have e1 : (fun ω => u ω i) = fun ω => ⟪e i, u ω⟫_ℂ := funext fun ω => (inner_e i _).symm
  rw [e1]
  exact (stronglyMeasurable_const.inner h).measurable

theorem MeasOp.adjoint {Ω : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    {T : Ω → L2 I →L[ℂ] L2 J} (hT : MeasOp T) :
    MeasOp fun ω => ContinuousLinearMap.adjoint (T ω) := by
  classical
  intro v
  refine stronglyMeasurable_L2 fun i => ?_
  have e1 : (fun ω => ContinuousLinearMap.adjoint (T ω) v i) = fun ω => ⟪T ω (e i), v⟫_ℂ := by
    funext ω
    rw [← inner_e i, adjoint_inner_right]
  rw [e1]
  exact ((hT (e i)).inner stronglyMeasurable_const).measurable

/-! ### Reindexing -/

/-- The unitary of a permutation of the indices: `(perm s v) (s i) = v i`. -/
def perm (s : I ≃ J) : L2 I ≃ₗᵢ[ℂ] L2 J where
  toFun v := ⟨fun j => v (s.symm j), memL2_iff.2 ((s.symm.summable_iff).2 (summable_L2 v))⟩
  invFun w := ⟨fun i => w (s i), memL2_iff.2 ((s.summable_iff).2 (summable_L2 w))⟩
  left_inv v := by
    ext i
    change v (s.symm (s i)) = v i
    rw [s.symm_apply_apply]
  right_inv w := by
    ext j
    change w (s (s.symm j)) = w j
    rw [s.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_L2, norm_sq_L2]
    exact s.symm.tsum_eq fun i => ‖v i‖ ^ 2

@[simp] theorem perm_apply (s : I ≃ J) (v : L2 I) (j : J) : perm s v j = v (s.symm j) := rfl

theorem perm_e [DecidableEq I] [DecidableEq J] (s : I ≃ J) (i : I) : perm s (e i) = e (s i) := by
  ext j
  rw [perm_apply, e_apply, e_apply]
  by_cases h : j = s i
  · rw [if_pos h, if_pos (by rw [h, s.symm_apply_apply])]
  · rw [if_neg h, if_neg]
    exact fun h' => h (by rw [← h', s.apply_symm_apply])

/-! ### Sparse matrices -/

/-- Rows with entries `a i`, finitely supported, with bounded numbers of entries in rows and
columns and bounded entries. -/
structure Sparse (a : I → J →₀ ℝ) (N : ℕ) : Prop where
  row : ∀ i, (a i).support.card ≤ N
  col : ∀ j, ∃ s : Finset I, s.card ≤ N ∧ ∀ i, a i j ≠ 0 → i ∈ s
  bound : ∀ i j, |a i j| ≤ N

/-- The value of the row `i` on `v`. -/
def rowv (a : I → J →₀ ℝ) (v : J → ℂ) (i : I) : ℂ := ∑ j ∈ (a i).support, (a i j : ℂ) * v j

theorem rowv_eq_sum {a : I → J →₀ ℝ} {v : J → ℂ} {i : I} {s : Finset J}
    (h : (a i).support ⊆ s) : rowv a v i = ∑ j ∈ s, (a i j : ℂ) * v j :=
  sum_subset h fun j _ hj => by
    rw [Finsupp.notMem_support_iff.1 hj, Complex.ofReal_zero, zero_mul]

theorem sum_norm_sq_rowv_le {a : I → J →₀ ℝ} {N : ℕ} (h : Sparse a N) (v : L2 J)
    (s : Finset I) : ∑ i ∈ s, ‖rowv a v i‖ ^ 2 ≤ (N : ℝ) ^ 4 * ‖v‖ ^ 2 := by
  classical
  have row : ∀ i, ‖rowv a v i‖ ^ 2 ≤
      (N : ℝ) ^ 3 * ∑ j ∈ (a i).support, ‖v j‖ ^ 2 := by
    intro i
    have h1 : ‖rowv a v i‖ ≤ (N : ℝ) * ∑ j ∈ (a i).support, ‖v j‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h.bound i j) (norm_nonneg _)
    have h2 : (∑ j ∈ (a i).support, ‖v j‖) ^ 2 ≤
        (N : ℝ) * ∑ j ∈ (a i).support, ‖v j‖ ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.row i)
        (sum_nonneg fun _ _ => sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    ring
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [← mul_sum]
  have h3 : ∑ i ∈ s, ∑ j ∈ (a i).support, ‖v j‖ ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
    set t := s.biUnion fun i => (a i).support with ht
    have e1 : ∀ i ∈ s, ∑ j ∈ (a i).support, ‖v j‖ ^ 2 =
        ∑ j ∈ t, if j ∈ (a i).support then ‖v j‖ ^ 2 else 0 := by
      intro i hi
      rw [sum_ite_mem, inter_eq_right.2]
      exact subset_biUnion_of_mem (fun i => (a i).support) hi
    rw [sum_congr rfl e1, sum_comm]
    have e2 : ∀ j ∈ t, (∑ i ∈ s, if j ∈ (a i).support then ‖v j‖ ^ 2 else 0) ≤
        (N : ℝ) * ‖v j‖ ^ 2 := by
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨c, hc, hm⟩ := h.col j
      refine Nat.cast_le.2 ((card_le_card fun i hi => hm i ?_).trans hc)
      exact Finsupp.mem_support_iff.1 (mem_filter.1 hi).2
    refine (sum_le_sum e2).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [norm_sq_L2]
    exact (summable_L2 v).sum_le_tsum _ fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

theorem memL2_rowv {a : I → J →₀ ℝ} {N : ℕ} (h : Sparse a N) (v : L2 J) :
    Memℓp (rowv a v) 2 :=
  memL2_iff.2 (summable_of_sum_le (fun _ => sq_nonneg _) (sum_norm_sq_rowv_le h v))

open Classical in
/-- The operator of a sparse matrix (zero if the matrix is not sparse). -/
def sop (a : I → J →₀ ℝ) : L2 J →L[ℂ] L2 I :=
  if h : ∃ N, Sparse a N then
    LinearMap.mkContinuous
      { toFun := fun v => ⟨rowv a v, memL2_rowv h.choose_spec v⟩
        map_add' := fun v w => by
          ext i
          change rowv a (v + w : L2 J) i = rowv a v i + rowv a w i
          unfold rowv
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by rw [lp.coeFn_add, Pi.add_apply, mul_add]
        map_smul' := fun c v => by
          ext i
          change rowv a (c • v : L2 J) i = c * rowv a v i
          unfold rowv
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          ring }
      ((h.choose : ℝ) ^ 2) fun v => by
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1 ?_
        rw [mul_pow, ← pow_mul, norm_sq_L2]
        exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
          (sum_norm_sq_rowv_le h.choose_spec v)
  else 0

theorem sop_apply {a : I → J →₀ ℝ} {N : ℕ} (h : Sparse a N) (v : L2 J) (i : I) :
    sop a v i = rowv a v i := by
  unfold sop
  rw [dif_pos (⟨N, h⟩ : ∃ N, Sparse a N)]
  rfl

theorem norm_sop_le {a : I → J →₀ ℝ} {N : ℕ} (h : Sparse a N) (v : L2 J) :
    ‖sop a v‖ ≤ (N : ℝ) ^ 2 * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1 ?_
  rw [mul_pow, ← pow_mul, norm_sq_L2]
  refine Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun s => ?_
  simp only [sop_apply h]
  exact sum_norm_sq_rowv_le h v s

theorem measOp_sop [Countable I] [Countable J] {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → I → J →₀ ℝ} {N : ℕ} (h : ∀ ω, Sparse (a ω) N)
    (hm : ∀ i j, Measurable fun ω => a ω i j) : MeasOp fun ω => sop (a ω) := by
  classical
  intro v
  refine stronglyMeasurable_L2 fun i => ?_
  have e1 : (fun ω => sop (a ω) v i) = fun ω => ∑' j, (a ω i j : ℂ) * v j := by
    funext ω
    rw [sop_apply (h ω), tsum_eq_sum (s := (a ω i).support)]
    · rfl
    · intro j hj
      rw [Finsupp.notMem_support_iff.1 hj, Complex.ofReal_zero, zero_mul]
  rw [e1]
  have hs : ∀ ω, Summable fun j => (a ω i j : ℂ) * v j := fun ω =>
    summable_of_ne_finset_zero (s := (a ω i).support) fun j hj => by
      rw [Finsupp.notMem_support_iff.1 hj, Complex.ofReal_zero, zero_mul]
  exact (stronglyMeasurable_of_tendsto (u := (atTop : Filter (Finset J)))
    (f := fun s ω => ∑ j ∈ s, (a ω i j : ℂ) * v j)
    (fun s => (Finset.measurable_fun_sum _ fun j _ =>
      (Complex.measurable_ofReal.comp (hm i j)).mul_const _).stronglyMeasurable)
    (tendsto_pi_nhds.2 fun ω => (hs ω).hasSum)).measurable

end RankOneMERigidity.Lib.Pull
