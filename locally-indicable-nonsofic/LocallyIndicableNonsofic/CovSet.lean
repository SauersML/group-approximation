/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.OrthRep

/-!
# The convex compact set of good covariances

Being good is a condition on the covariance alone: positive, invariant under the exchange that
comes from taking adjoints, both marginals the identity, and one linear inequality for the
energy.
-/

@[expose] public section


namespace LocallyIndicableNonsofic

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- covariances of symmetric full lists -/
def fullSet (d : ℕ) : Set (Matrix (Vx d) (Vx d) ℂ) :=
  {C | C.PosSemidef ∧ (∀ p q : Vx d, C q.swap p.swap = C p q) ∧
    (∀ a b, ∑ c, C (c, b) (c, a) = (1 : Mat d) a b) ∧
    ∀ a b, ∑ c, C (a, c) (b, c) = (1 : Mat d) a b}

/-- displacement by the conjugation with `u`, as a matrix -/
def dispMat (u : UMat d) : Matrix (Vx d) (Vx d) ℂ := Lm (u : Mat d) * Rm (u : Mat d)ᴴ - 1

/-- total squared displacement read off the covariance, plain norm -/
def enC (g : σ → UMat d) (C : Matrix (Vx d) (Vx d) ℂ) : ℝ := ∑ s, rcost (dispMat (g s)) C 0 0

/-- covariances of good lists -/
def covSet (g : σ → UMat d) (α : ℝ) : Set (Matrix (Vx d) (Vx d) ℂ) :=
  {C | C ∈ fullSet d ∧ enC g C ≤ d * α ^ 2}

theorem mem_fullSet {X : ι → Mat d} : cov X ∈ fullSet d ↔ LSym X ∧ Full X := by
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · change cov (ladj X) = cov X
      ext p q; rw [cov_ladj]; exact h1 p q
    · ext a b; rw [gramR_eq_cov]; exact h2 a b
    · ext a b; rw [gramL_eq_cov]; exact h3 a b
  · rintro ⟨h1, h2, h3⟩
    have h1' : cov (ladj X) = cov X := h1
    refine ⟨cov_posSemidef X, fun p q => ?_, fun a b => ?_, fun a b => ?_⟩
    · rw [← cov_ladj, h1']
    · rw [← gramR_eq_cov, h2]
    · rw [← gramL_eq_cov, h3]

theorem enC_cov (g : σ → UMat d) (X : ι → Mat d) : enC g (cov X) = d * esq g X := by
  rw [enC, esq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rcost, sub_zero, zero_mul, add_zero, ← fsq_mul_col, ← sum_fsq_eq, ← fsq_col]
  congr 1
  rw [dispMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Rm_mul_col, Lm_mul_col]
  ext p i
  simp only [Matrix.sub_apply, colMat_apply, Pi.sub_apply, lconj, Matrix.mul_assoc]

theorem good_iff {g : σ → UMat d} {α : ℝ} (hα : 0 ≤ α) {X : ι → Mat d} :
    Good g α X ↔ cov X ∈ covSet g α := by
  have key : energy g X ≤ α ↔ enC g (cov X) ≤ d * α ^ 2 := by
    rw [enC_cov, energy, Real.sqrt_le_left hα]
    constructor
    · exact fun h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
    · intro h
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        have : esq g X = 0 := by simp [esq, lsq, msq]
        rw [this]; positivity
      · exact le_of_mul_le_mul_left h (by exact_mod_cast hd)
  rw [covSet, Set.mem_ofPred_eq, mem_fullSet, ← key]
  exact and_assoc.symm

section
open scoped MatrixOrder Matrix.Norms.L2Operator
theorem exists_factor {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℂ}
    (hC : C.PosSemidef) : ∃ B : Matrix n n ℂ, C = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  exact ⟨B, hB⟩
end

theorem exists_cov {C : Matrix (Vx d) (Vx d) ℂ} (hC : C.PosSemidef) :
    ∃ X : Vx d → Mat d, cov X = C := by
  obtain ⟨B, hB⟩ := exists_factor hC
  refine ⟨fun i => Matrix.of fun a b => star (B i (a, b)), ?_⟩
  ext p q
  rw [hB]
  simp [cov, Matrix.mul_apply]

/-- every covariance of a symmetric full list has an orthogonal Hermitian representative -/
theorem fullSet_rep {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → Mat d) (a : μ → ℝ), IsOrth v a ∧ cov v = C := by
  obtain ⟨X, rfl⟩ := exists_cov hC.1
  obtain ⟨h1, h2⟩ := mem_fullSet.1 hC
  exact exists_orth h1 h2

theorem fullSet_convex (d : ℕ) : Convex ℝ (fullSet d) := by
  rintro C ⟨h1, h2, h3, h4⟩ C' ⟨h1', h2', h3', h4'⟩ s t hs ht hst
  have hst' : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  refine ⟨posSemidef_combo h1 h1' hs ht, fun p q => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, h2 p q, h2' p q]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h3 a b, h3' a b]
    rw [← add_mul, hst', one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h4 a b, h4' a b]
    rw [← add_mul, hst', one_mul]

theorem covSet_convex (g : σ → UMat d) (α : ℝ) : Convex ℝ (covSet g α) := by
  rintro C ⟨h1, h2⟩ C' ⟨h1', h2'⟩ s t hs ht hst
  refine ⟨fullSet_convex d h1 h1' hs ht hst, ?_⟩
  have h3 : enC g (s • C + t • C') = s * enC g C + t * enC g C' := by
    rw [enC, enC, enC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_affine _ _ _ _ _ hst
  rw [h3]
  calc s * enC g C + t * enC g C' ≤ s * (d * α ^ 2) + t * (d * α ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h2' ht)
    _ = d * α ^ 2 := by rw [← add_mul, hst, one_mul]

theorem isClosed_posSemidef {n : Type*} [Fintype n] :
    IsClosed {C : Matrix n n ℂ | C.PosSemidef} := by
  have e : {C : Matrix n n ℂ | C.PosSemidef}
      = {C | Cᴴ = C} ∩ ⋂ x : n → ℂ, {C | 0 ≤ star x ⬝ᵥ (C *ᵥ x)} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact posSemidef_iff_dotProduct_mulVec
  rw [e]
  have h1 : IsClosed {C : Matrix n n ℂ | Cᴴ = C} :=
    isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  have h2 : ∀ x : n → ℂ, IsClosed {C : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (C *ᵥ x)} := fun x =>
    isClosed_le continuous_const (by fun_prop)
  exact h1.inter (isClosed_iInter h2)

theorem fullSet_closed (d : ℕ) : IsClosed (fullSet d) := by
  have hent : ∀ p q : Vx d, Continuous fun C : Matrix (Vx d) (Vx d) ℂ => C p q := fun p q =>
    continuous_id.matrix_elem p q
  have e : fullSet d = {C | C.PosSemidef} ∩ ((⋂ p : Vx d, ⋂ q : Vx d, {C | C q.swap p.swap = C p q}) ∩
      ((⋂ a, ⋂ b, {C | ∑ c, C (c, b) (c, a) = (1 : Mat d) a b}) ∩
        ⋂ a, ⋂ b, {C | ∑ c, C (a, c) (b, c) = (1 : Mat d) a b})) := by
    ext C
    simp only [fullSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine isClosed_posSemidef.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq (hent _ _) (hent _ _)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun c _ => hent _ _) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun c _ => hent _ _) continuous_const

theorem fullSet_bounded {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d) (p q : Vx d) :
    ‖C p q‖ ≤ d := by
  obtain ⟨X, rfl⟩ := exists_cov hC.1
  have hfull := (mem_fullSet.1 hC).2
  have hent : ∀ i (r : Vx d), ‖X i r.1 r.2‖ ^ 2 ≤ fsq (X i) := fun i r =>
    (Finset.single_le_sum (f := fun b => ‖X i r.1 b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖X i a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r.1))
  calc ‖cov X p q‖ ≤ ∑ i, ‖X i p.1 p.2 * star (X i q.1 q.2)‖ := norm_sum_le _ _
    _ ≤ ∑ i, fsq (X i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [hent i p, hent i q, sq_nonneg (‖X i p.1 p.2‖ - ‖X i q.1 q.2‖)]
    _ = d := hfull.sum_fsq

theorem covSet_compact (g : σ → UMat d) (α : ℝ) : IsCompact (covSet g α) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Vx d =>
      Metric.closedBall (0 : ℂ) (d : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Matrix (Vx d) (Vx d) ℂ) _ (Set.pi Set.univ fun _ : Vx d =>
      Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) := h1
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have hcont : Continuous fun C : Matrix (Vx d) (Vx d) ℂ => enC g C := by
      unfold enC
      exact continuous_finsetSum _ fun s _ => rcost_continuous _ _ _
    exact (fullSet_closed d).inter (isClosed_le hcont continuous_const)
  · intro C hC p _ q _
    exact mem_closedBall_zero_iff.2 (fullSet_bounded hC.1 p q)

theorem covSet_nonempty (g : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) : (covSet g α).Nonempty :=
  ⟨_, (good_iff hα).1 (Good.one g hα)⟩

end

end LocallyIndicableNonsofic
