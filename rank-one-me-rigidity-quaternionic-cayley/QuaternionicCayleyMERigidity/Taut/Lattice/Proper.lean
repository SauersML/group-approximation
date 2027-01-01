/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import QuaternionicCayleyMERigidity.Taut.Model.Metric
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

/-!
# The group of the hyperbolic form acts properly, and what follows for lattices

All entries of a matrix `g` of the group are bounded by `1 + |g₀₀|`, and `|g₀₀|` is the hyperbolic
cosine of the distance by which `g` moves the centre. So the elements that move the centre by a
bounded distance form a compact set. A discrete subgroup contains only finitely many of them; if it
has no torsion, the stabilizers, which are finite, are trivial.
-/

@[expose] public section

open Topology
open scoped Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

theorem single_zero_succ (i : Fin n) : (Pi.single 0 1 : Fin (n + 1) → K) i.succ = 0 :=
  Pi.single_eq_of_ne (Fin.succ_ne_zero i) 1

theorem single_succ_zero (j : Fin n) : (Pi.single j.succ 1 : Fin (n + 1) → K) 0 = 0 :=
  Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm 1

theorem single_succ_succ (i j : Fin n) :
    (Pi.single j.succ 1 : Fin (n + 1) → K) i.succ = if i = j then 1 else 0 := by
  rw [Pi.single_apply]
  simp only [Fin.succ_inj]

theorem lift_val_zero : lift (0 : V K n) = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [lift_zero, Pi.single_eq_same]
  · rw [lift_succ, single_zero_succ]
    rfl

theorem mulVec_single_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) :
    (A *ᵥ Pi.single j 1) i = A i j := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

variable [StarRing K]

theorem form_single_zero_left (Y : Fin (n + 1) → K) : form (Pi.single 0 1) Y = Y 0 := by
  simp [form]

theorem form_single_zero_right (X : Fin (n + 1) → K) : form X (Pi.single 0 1) = star (X 0) := by
  simp [form]

theorem form_single_succ_right (X : Fin (n + 1) → K) (j : Fin n) :
    form X (Pi.single j.succ 1) = -star (X j.succ) := by
  simp [form, single_succ_succ]

theorem den_zero_eq (g : hypGroup K n) : den g (0 : V K n) = g.1.1 0 0 := by
  rw [den, lift_val_zero, mulVec_single_apply]

theorem form_inv_mulVec (g : hypGroup K n) (X Y : Fin (n + 1) → K) :
    form (g⁻¹.1.1 *ᵥ X) Y = form X (g.1.1 *ᵥ Y) := by
  have h1 : g.1.1 * g⁻¹.1.1 = 1 := Units.mul_inv g.1
  have h := form_mulVec g (g⁻¹.1.1 *ᵥ X) Y
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at h
  exact h.symm

/-- The first row of `g` is, up to signs and the involution, the first column of `g⁻¹`. -/
theorem entry_zero_succ (g : hypGroup K n) (j : Fin n) :
    g.1.1 0 j.succ = -star (g⁻¹.1.1 j.succ 0) := by
  have h := form_inv_mulVec g (Pi.single 0 1) (Pi.single j.succ 1)
  rw [form_single_succ_right, form_single_zero_left, mulVec_single_apply, mulVec_single_apply] at h
  exact h.symm

theorem entry_zero_zero (g : hypGroup K n) : g.1.1 0 0 = star (g⁻¹.1.1 0 0) := by
  have h := form_inv_mulVec g (Pi.single 0 1) (Pi.single 0 1)
  rw [form_single_zero_right, form_single_zero_left, mulVec_single_apply, mulVec_single_apply] at h
  exact h.symm

variable [InnerProductSpace ℝ K] [IsHypScalar K]

theorem continuousStar_hypScalar : ContinuousStar K := by
  constructor
  have h : Isometry (star : K → K) := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star_eq]
  exact h.continuous

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  rw [not_le] at hc
  nlinarith

theorem norm_entry_succ_zero_le (g : hypGroup K n) (i : Fin n) :
    ‖g.1.1 i.succ 0‖ ≤ ‖g.1.1 0 0‖ := by
  have h := sq_mulVec g (Pi.single 0 1)
  simp only [mulVec_single_apply, Pi.single_eq_same, single_zero_succ, norm_zero, norm_one] at h
  have h1 : ‖g.1.1 i.succ 0‖ ^ 2 ≤ ∑ i : Fin n, ‖g.1.1 i.succ 0‖ ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin n => ‖g.1.1 i.succ 0‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ _i : Fin n, (0 : ℝ) ^ 2 = 0 := by simp
  rw [h2] at h
  exact le_of_sq_le (norm_nonneg _) (by linarith)

theorem norm_inv_zero_zero (g : hypGroup K n) : ‖g⁻¹.1.1 0 0‖ = ‖g.1.1 0 0‖ := by
  rw [entry_zero_zero g, norm_star_eq]

theorem norm_entry_zero_succ_le (g : hypGroup K n) (j : Fin n) :
    ‖g.1.1 0 j.succ‖ ≤ ‖g.1.1 0 0‖ := by
  rw [entry_zero_succ, norm_neg, norm_star_eq, ← norm_inv_zero_zero g]
  exact norm_entry_succ_zero_le g⁻¹ j

/-- All entries of a matrix of the group are bounded by the entry in the corner. -/
theorem norm_entry_le (g : hypGroup K n) (i j : Fin (n + 1)) :
    ‖g.1.1 i j‖ ≤ 1 + ‖g.1.1 0 0‖ := by
  have h0 := norm_nonneg (g.1.1 0 0)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · linarith
  · linarith [norm_entry_zero_succ_le g j]
  · linarith [norm_entry_succ_zero_le g i]
  · have h := sq_mulVec g (Pi.single j.succ 1)
    simp only [mulVec_single_apply, single_succ_zero, single_succ_succ] at h
    have h1 : ‖g.1.1 i.succ j.succ‖ ^ 2 ≤ ∑ i : Fin n, ‖g.1.1 i.succ j.succ‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin n => ‖g.1.1 i.succ j.succ‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i : Fin n, ‖(if i = j then 1 else 0 : K)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [h2, norm_zero] at h
    have h3 := norm_entry_zero_succ_le g j
    have h4 := norm_nonneg (g.1.1 0 j.succ)
    refine le_of_sq_le (by linarith) ?_
    nlinarith

theorem norm_entry_inv_le (g : hypGroup K n) (i j : Fin (n + 1)) :
    ‖g⁻¹.1.1 i j‖ ≤ 1 + ‖g.1.1 0 0‖ := by
  rw [← norm_inv_zero_zero g]
  exact norm_entry_le g⁻¹ i j

/-- `|g₀₀|` is the hyperbolic cosine of the distance from the centre to its image. -/
theorem norm_entry_zero_zero (g : hypGroup K n) :
    ‖g.1.1 0 0‖ = Real.cosh (dist 0 (g • (0 : Hyp K n))) := by
  rw [Hyp.cosh_dist_zero, Hyp.val_smul, Hyp.val_zero, ch_frac g (by simp), den_zero_eq, ch_zero,
    mul_one]

theorem isClosed_setOf_mem_hypGroup :
    IsClosed (hypGroup K n : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) := by
  haveI := continuousStar_hypScalar (K := K)
  have h : (hypGroup K n : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) =
      ⋂ X, ⋂ Y, {g | form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y} := by
    ext g
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  refine isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_eq ?_ continuous_const
  have hm : ∀ Z : Fin (n + 1) → K, ∀ i,
      Continuous fun g : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ => (g.1 *ᵥ Z) i := fun Z i =>
    (continuous_apply i).comp (Units.continuous_val.matrix_mulVec continuous_const)
  unfold form
  exact ((continuous_star.comp (hm X 0)).mul (hm Y 0)).sub
    (continuous_finsetSum _ fun i _ => (continuous_star.comp (hm X i.succ)).mul (hm Y i.succ))

omit [InnerProductSpace ℝ K] [IsHypScalar K] in
theorem continuous_entry (i j : Fin (n + 1)) : Continuous fun g : hypGroup K n => g.1.1 i j :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

/-- The elements that move the centre by a bounded distance form a compact set. -/
theorem isCompact_setOf_norm_entry_le (r : ℝ) :
    IsCompact {g : hypGroup K n | ‖g.1.1 0 0‖ ≤ r} := by
  haveI : ProperSpace K := FiniteDimensional.proper_real K
  let B : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 (1 + r)
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 (1 + r)
  have hemb : IsClosedEmbedding fun g : hypGroup K n =>
      Units.embedProduct (Matrix (Fin (n + 1)) (Fin (n + 1)) K) g.1 :=
    Units.isClosedEmbedding_embedProduct.comp
      isClosed_setOf_mem_hypGroup.isClosedEmbedding_subtypeVal
  have hc := hemb.isCompact_preimage (hB.prod (hB.image MulOpposite.continuous_op))
  refine hc.of_isClosed_subset (isClosed_le (continuous_entry 0 0).norm continuous_const) ?_
  intro g hg
  have hg' : ‖g.1.1 0 0‖ ≤ r := hg
  refine ⟨?_, g⁻¹.1.1, ?_, rfl⟩
  · intro i _ j _
    rw [mem_closedBall_zero_iff]
    exact (norm_entry_le g i j).trans (by linarith)
  · intro i _ j _
    rw [mem_closedBall_zero_iff]
    exact (norm_entry_inv_le g i j).trans (by linarith)

/-- The action is proper: the elements that take a point of one compact set into another one lie in
a compact set. -/
theorem exists_isCompact_of_smul_mem {A B : Set (Hyp K n)} (hA : IsCompact A) (hB : IsCompact B) :
    ∃ C : Set (hypGroup K n), IsCompact C ∧ ∀ g, (∃ y ∈ A, g • y ∈ B) → g ∈ C := by
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall (0 : Hyp K n)
  obtain ⟨s, hs⟩ := hB.isBounded.subset_closedBall (0 : Hyp K n)
  refine ⟨_, isCompact_setOf_norm_entry_le (Real.cosh (r + s)), ?_⟩
  rintro g ⟨y, hy, hgy⟩
  have h1 : dist y 0 ≤ r := hr hy
  have h2 : dist (g • y) 0 ≤ s := hs hgy
  have h3 : dist (g • y) (g • (0 : Hyp K n)) = dist y 0 := dist_smul g y 0
  have h4 : dist 0 (g • (0 : Hyp K n)) ≤ r + s := by
    have := dist_triangle (0 : Hyp K n) (g • y) (g • 0)
    rw [dist_comm 0 (g • y)] at this
    linarith
  change ‖g.1.1 0 0‖ ≤ _
  rw [norm_entry_zero_zero]
  refine Real.cosh_le_cosh.2 ?_
  rw [abs_of_nonneg dist_nonneg]
  exact h4.trans (le_abs_self _)

theorem uniformActionOfLattice (K : Type*) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] (n : ℕ) : UniformActionOfLattice K n := by
  intro Γ hΓ
  haveI := hΓ.discrete
  have hfin : ∀ A B : Set (Hyp K n), IsCompact A → IsCompact B →
      {g : Γ | ∃ y ∈ A, g • y ∈ B}.Finite := by
    intro A B hA hB
    obtain ⟨C, hC, hCg⟩ := exists_isCompact_of_smul_mem hA hB
    have hcl : IsClosed (Γ : Set (hypGroup K n)) := Subgroup.isClosed_of_discrete
    have hfC := (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC).finite_of_discrete
    exact hfC.subset fun g hg => hCg g.1 hg
  refine ⟨fun g => ?_, fun g y hgy => ?_, hfin, ?_⟩
  · exact (isometry_smul (Hyp K n) (g : hypGroup K n)).continuous
  · have hp : ((Submonoid.powers g : Submonoid Γ) : Set Γ).Finite := by
      refine (hfin {y} {y} isCompact_singleton isCompact_singleton).subset ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨y, rfl, ?_⟩
      have hk : ∀ k : ℕ, g ^ k • y = y := by
        intro k
        induction k with
        | zero => rw [pow_zero, one_smul]
        | succ k ih => rw [pow_succ, mul_smul, hgy, ih]
      exact hk k
    have ho : IsOfFinOrder (g : hypGroup K n) := by
      obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.1 (finite_powers.1 hp)
      exact isOfFinOrder_iff_pow_eq_one.2
        ⟨m, hm, by rw [← Subgroup.coe_pow, hgm, Subgroup.coe_one]⟩
    exact Subtype.ext (hΓ.torsionFree g.1 g.2 ho)
  · obtain ⟨C, hC, hcov⟩ := hΓ.cocompact
    refine ⟨C, hC, fun y => ?_⟩
    obtain ⟨g, hg, hgy⟩ := hcov y
    exact ⟨⟨g, hg⟩, hgy⟩

end QuaternionicCayleyMERigidity.Lib.Taut
