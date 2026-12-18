/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The exponential kernel of a hyperbolic metric is almost positive semidefinite

On a tree the kernel `t ^ d(x, y)`, `0 < t ≤ 1`, is positive semidefinite. Let `ρ` be a metric with
values in the natural numbers on a set of `k` points that satisfies Gromov's four-point condition
with constant `δ`. Then there is a positive semidefinite kernel `K` with

  `t ^ ρ i j ≤ K i j ≤ (t⁻¹) ^ (2 * δ * k) * t ^ ρ i j`

(`exists_posSemidef_kernel`). So the error is small if `t` is close to `1`.

The proof fixes a point `o` and joins `i` and `j` at level `m` if twice their Gromov product is at
least `m`. The components of these graphs are the balls of a tree, and `K` is a sum over the levels
of the kernels "in the same component". That a hyperbolic metric on finitely many points is close to
the metric of a tree is due to M. Gromov, *Hyperbolic groups* (1987).
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

variable {ι : Type*}

/-- `ρ` is a pseudometric with values in the natural numbers that satisfies the four-point condition
with constant `δ`. -/
structure IsFourPointMetric (ρ : ι → ι → ℕ) (δ : ℕ) : Prop where
  self : ∀ i, ρ i i = 0
  comm : ∀ i j, ρ i j = ρ j i
  triangle : ∀ i j k, ρ i k ≤ ρ i j + ρ j k
  four : ∀ w x y z, ρ w x + ρ y z ≤ max (ρ w y + ρ x z) (ρ w z + ρ x y) + 2 * δ

/-- Twice the Gromov product of `i` and `j`, seen from `o`. -/
def gromov (ρ : ι → ι → ℕ) (o i j : ι) : ℕ := ρ i o + ρ j o - ρ i j

section Gromov

variable {ρ : ι → ι → ℕ} {δ : ℕ}

theorem gromov_comm (h : IsFourPointMetric ρ δ) (o i j : ι) :
    gromov ρ o i j = gromov ρ o j i := by
  have h1 := h.comm i j
  simp only [gromov]
  omega

theorem gromov_le_left (h : IsFourPointMetric ρ δ) (o i j : ι) :
    gromov ρ o i j ≤ gromov ρ o i i := by
  have h1 := h.triangle j i o
  have h2 := h.comm i j
  have h3 := h.self i
  simp only [gromov]
  omega

theorem gromov_le_right (h : IsFourPointMetric ρ δ) (o i j : ι) :
    gromov ρ o i j ≤ gromov ρ o j j := by
  rw [gromov_comm h]
  exact gromov_le_left h o j i

theorem gromov_add_dist (h : IsFourPointMetric ρ δ) (o i j : ι) :
    gromov ρ o i j + ρ i j = ρ i o + ρ j o := by
  have h1 := h.triangle i o j
  have h2 := h.comm o j
  simp only [gromov]
  omega

theorem min_gromov_le (h : IsFourPointMetric ρ δ) (o i k j : ι) :
    min (gromov ρ o i k) (gromov ρ o k j) ≤ gromov ρ o i j + 2 * δ := by
  have h1 := h.four i j k o
  have h2 := gromov_add_dist h o i k
  have h3 := gromov_add_dist h o k j
  have h4 := gromov_add_dist h o i j
  have h5 := h.comm j k
  omega

/-- The graph of level `m`: `i` and `j` are joined if twice their Gromov product is at least
`m`. -/
def levelGraph (ρ : ι → ι → ℕ) (o : ι) (m : ℕ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => m ≤ gromov ρ o i j

theorem le_gromov_of_walk (h : IsFourPointMetric ρ δ) (o : ι) (m : ℕ) {i j : ι}
    (p : (levelGraph ρ o m).Walk i j) (hi : m ≤ gromov ρ o i i) :
    m ≤ gromov ρ o i j + 2 * δ * p.length := by
  induction p with
  | nil => exact hi.trans (Nat.le_add_right _ _)
  | @cons u v w huv p ih =>
    have h1 : m ≤ gromov ρ o u v := by
      have huv' := huv
      rw [levelGraph, SimpleGraph.fromRel_adj] at huv'
      rcases huv'.2 with h2 | h2
      · exact h2
      · rw [gromov_comm h]
        exact h2
    have h2 := ih (h1.trans (gromov_le_right h o u v))
    have h3 := min_gromov_le h o u v w
    have h4 : 2 * δ * (p.length + 1) = 2 * δ * p.length + 2 * δ := by ring
    rw [SimpleGraph.Walk.length_cons, h4]
    generalize 2 * δ * p.length = A at h2 ⊢
    omega

/-- `i` and `j` are in the same ball of level `m`. -/
def SameBall (ρ : ι → ι → ℕ) (o : ι) (m : ℕ) (i j : ι) : Prop :=
  (m ≤ gromov ρ o i i ∧ m ≤ gromov ρ o j j) ∧ (levelGraph ρ o m).Reachable i j

theorem sameBall_symm {o : ι} {m : ℕ} {i j : ι} (hij : SameBall ρ o m i j) :
    SameBall ρ o m j i :=
  ⟨hij.1.symm, hij.2.symm⟩

theorem sameBall_of_le (h : IsFourPointMetric ρ δ) {o : ι} {m : ℕ} {i j : ι}
    (hij : m ≤ gromov ρ o i j) : SameBall ρ o m i j := by
  refine ⟨⟨hij.trans (gromov_le_left h o i j), hij.trans (gromov_le_right h o i j)⟩, ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · exact SimpleGraph.Reachable.refl i
  · refine SimpleGraph.Adj.reachable ?_
    rw [levelGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl hij⟩

theorem le_gromov_of_sameBall [Fintype ι] (h : IsFourPointMetric ρ δ) {o : ι} {m : ℕ} {i j : ι}
    (hij : SameBall ρ o m i j) : m ≤ gromov ρ o i j + 2 * δ * Fintype.card ι := by
  classical
  obtain ⟨p, hp⟩ := hij.2.exists_isPath
  exact (le_gromov_of_walk h o m p hij.1.1).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp.length_lt.le) _)

end Gromov

/-! ## Sums of squares -/

/-- The kernel "`f i = f j`" is positive semidefinite. -/
theorem sum_sum_mul_ite_eq_nonneg [Fintype ι] {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (b : ι → ℝ) : 0 ≤ ∑ i, ∑ j, b i * b j * (if f i = f j then (1 : ℝ) else 0) := by
  have key : ∀ i j, b i * b j * (if f i = f j then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.univ.image f, (if f i = k then b i else 0) * (if f j = k then b j else 0) := by
    intro i j
    rw [Finset.sum_eq_single (f i)]
    · by_cases h : f i = f j
      · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h.symm, mul_one]
      · have h2 : ¬ f j = f i := fun h' => h h'.symm
        rw [ite_eq_right h, ite_eq_right h2, mul_zero, mul_zero]
    · intro k _ hk
      rw [ite_eq_right (Ne.symm hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ i)) h
  have h2 : ∑ i, ∑ j, b i * b j * (if f i = f j then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.univ.image f, (∑ i, if f i = k then b i else 0) ^ 2 := by
    calc ∑ i, ∑ j, b i * b j * (if f i = f j then (1 : ℝ) else 0)
        = ∑ i, ∑ j, ∑ k ∈ Finset.univ.image f,
            (if f i = k then b i else 0) * (if f j = k then b j else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
      _ = ∑ i, ∑ k ∈ Finset.univ.image f, ∑ j,
            (if f i = k then b i else 0) * (if f j = k then b j else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.univ.image f, ∑ i, ∑ j,
            (if f i = k then b i else 0) * (if f j = k then b j else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.univ.image f, (∑ i, if f i = k then b i else 0) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [sq, Finset.sum_mul_sum]
  rw [h2]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

section Kernel

variable [Fintype ι] {ρ : ι → ι → ℕ} {δ : ℕ}

open Classical in
/-- The indicator function of `SameBall`. -/
noncomputable def ballKernel (ρ : ι → ι → ℕ) (o : ι) (m : ℕ) (i j : ι) : ℝ :=
  if SameBall ρ o m i j then 1 else 0

omit [Fintype ι] in
theorem ballKernel_nonneg (o : ι) (m : ℕ) (i j : ι) : 0 ≤ ballKernel ρ o m i j := by
  unfold ballKernel
  split_ifs
  · exact zero_le_one
  · exact le_rfl

omit [Fintype ι] in
theorem ballKernel_comm (o : ι) (m : ℕ) (i j : ι) :
    ballKernel ρ o m i j = ballKernel ρ o m j i := by
  unfold ballKernel
  by_cases h : SameBall ρ o m i j
  · rw [ite_eq_left h, ite_eq_left (sameBall_symm h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (sameBall_symm h')]

theorem sum_sum_ballKernel_nonneg (o : ι) (m : ℕ) (b : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, b i * b j * ballKernel ρ o m i j := by
  classical
  let f : ι → (levelGraph ρ o m).ConnectedComponent := (levelGraph ρ o m).connectedComponentMk
  let b' : ι → ℝ := fun i => if m ≤ gromov ρ o i i then b i else 0
  have h1 : ∀ i j, b i * b j * ballKernel ρ o m i j =
      b' i * b' j * (if f i = f j then (1 : ℝ) else 0) := by
    intro i j
    have hf : f i = f j ↔ (levelGraph ρ o m).Reachable i j := SimpleGraph.ConnectedComponent.eq
    by_cases hi : m ≤ gromov ρ o i i
    · by_cases hj : m ≤ gromov ρ o j j
      · by_cases hr : (levelGraph ρ o m).Reachable i j
        · have h2 : SameBall ρ o m i j := ⟨⟨hi, hj⟩, hr⟩
          simp only [ballKernel, b', ite_eq_left h2, ite_eq_left hi, ite_eq_left hj,
            ite_eq_left (hf.2 hr)]
        · have h2 : ¬ SameBall ρ o m i j := fun h => hr h.2
          have h3 : ¬ f i = f j := fun h => hr (hf.1 h)
          simp only [ballKernel, ite_eq_right h2, ite_eq_right h3, mul_zero]
      · have h2 : ¬ SameBall ρ o m i j := fun h => hj h.1.2
        simp only [ballKernel, b', ite_eq_right h2, ite_eq_right hj, mul_zero, zero_mul]
    · have h2 : ¬ SameBall ρ o m i j := fun h => hi h.1.1
      simp only [ballKernel, b', ite_eq_right h2, ite_eq_right hi, mul_zero, zero_mul]
  simp only [h1]
  exact sum_sum_mul_ite_eq_nonneg f b'

/-- The sum over the levels. -/
noncomputable def levelSum (ρ : ι → ι → ℕ) (o : ι) (q : ℝ) (i j : ι) : ℝ :=
  ∑ m ∈ Finset.range (∑ k, gromov ρ o k k), (q ^ (m + 1) - q ^ m) * ballKernel ρ o (m + 1) i j

theorem pow_succ_sub_nonneg {q : ℝ} (hq : 1 ≤ q) (m : ℕ) : 0 ≤ q ^ (m + 1) - q ^ m :=
  sub_nonneg.2 (pow_le_pow_right₀ hq (Nat.le_succ m))

theorem le_levelSum (h : IsFourPointMetric ρ δ) (o : ι) {q : ℝ} (hq : 1 ≤ q) (i j : ι) :
    q ^ gromov ρ o i j - 1 ≤ levelSum ρ o q i j := by
  have hle : gromov ρ o i j ≤ ∑ k, gromov ρ o k k :=
    (gromov_le_left h o i j).trans
      (Finset.single_le_sum (f := fun k => gromov ρ o k k) (fun k _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have h1 : ∑ m ∈ Finset.range (gromov ρ o i j), (q ^ (m + 1) - q ^ m) =
      q ^ gromov ρ o i j - 1 := by
    rw [Finset.sum_range_sub (fun m => q ^ m), pow_zero]
  rw [← h1, levelSum]
  calc ∑ m ∈ Finset.range (gromov ρ o i j), (q ^ (m + 1) - q ^ m)
      = ∑ m ∈ Finset.range (gromov ρ o i j),
          (q ^ (m + 1) - q ^ m) * ballKernel ρ o (m + 1) i j := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have h2 : SameBall ρ o (m + 1) i j :=
          sameBall_of_le h (Nat.succ_le_of_lt (Finset.mem_range.1 hm))
        simp only [ballKernel, ite_eq_left h2, mul_one]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun m _ _ => ?_
        exact mul_nonneg (pow_succ_sub_nonneg hq m) (ballKernel_nonneg _ _ _ _)

theorem levelSum_le (h : IsFourPointMetric ρ δ) (o : ι) {q : ℝ} (hq : 1 ≤ q) (i j : ι) :
    levelSum ρ o q i j ≤ q ^ (gromov ρ o i j + 2 * δ * Fintype.card ι) - 1 := by
  set A : ℕ := gromov ρ o i j + 2 * δ * Fintype.card ι with hA
  have h1 : ∑ m ∈ Finset.range A, (q ^ (m + 1) - q ^ m) = q ^ A - 1 := by
    rw [Finset.sum_range_sub (fun m => q ^ m), pow_zero]
  rw [← h1, levelSum]
  set M : ℕ := ∑ k, gromov ρ o k k with hM
  calc ∑ m ∈ Finset.range M, (q ^ (m + 1) - q ^ m) * ballKernel ρ o (m + 1) i j
      ≤ ∑ m ∈ Finset.range M, if m ∈ Finset.range A then q ^ (m + 1) - q ^ m else 0 := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h0 := pow_succ_sub_nonneg hq m
        by_cases h2 : SameBall ρ o (m + 1) i j
        · have h3 : m ∈ Finset.range A :=
            Finset.mem_range.2 (Nat.lt_of_succ_le (le_gromov_of_sameBall h h2))
          simp only [ballKernel, ite_eq_left h2, ite_eq_left h3, mul_one, le_refl]
        · simp only [ballKernel, ite_eq_right h2, mul_zero]
          split_ifs
          · exact h0
          · exact le_rfl
    _ = ∑ m ∈ Finset.range M ∩ Finset.range A, (q ^ (m + 1) - q ^ m) :=
        Finset.sum_ite_mem _ _ _
    _ ≤ ∑ m ∈ Finset.range A, (q ^ (m + 1) - q ^ m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun m _ _ => pow_succ_sub_nonneg hq m

/-- **The exponential kernel of a hyperbolic metric on finitely many points is close to a positive
semidefinite kernel.** -/
theorem exists_posSemidef_kernel (h : IsFourPointMetric ρ δ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ K : ι → ι → ℝ, (∀ i j, K i j = K j i) ∧
      (∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * K i j) ∧
      ∀ i j, t ^ ρ i j ≤ K i j ∧
        K i j ≤ (t⁻¹) ^ (2 * δ * Fintype.card ι) * t ^ ρ i j := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨o⟩⟩
  · exact ⟨fun _ _ => 0, fun _ _ => rfl, fun a => by simp, fun i => isEmptyElim i⟩
  have hq : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht1
  have hprod : ∀ i j, t ^ ρ i o * t ^ ρ j o * (t⁻¹) ^ gromov ρ o i j = t ^ ρ i j := by
    intro i j
    rw [← pow_add, ← gromov_add_dist h o i j, pow_add, mul_right_comm, ← mul_pow,
      mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
  have hpos : ∀ i j, 0 ≤ t ^ ρ i o * t ^ ρ j o := fun i j =>
    mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg ht0.le _)
  refine ⟨fun i j => t ^ ρ i o * t ^ ρ j o * (1 + levelSum ρ o t⁻¹ i j), fun i j => ?_,
    fun a => ?_, fun i j => ⟨?_, ?_⟩⟩
  · have h1 : levelSum ρ o t⁻¹ i j = levelSum ρ o t⁻¹ j i :=
      Finset.sum_congr rfl fun m _ => by rw [ballKernel_comm]
    show t ^ ρ i o * t ^ ρ j o * (1 + levelSum ρ o t⁻¹ i j) =
      t ^ ρ j o * t ^ ρ i o * (1 + levelSum ρ o t⁻¹ j i)
    rw [h1, mul_comm (t ^ ρ i o)]
  · let b : ι → ℝ := fun i => a i * t ^ ρ i o
    have h1 : ∀ i j, a i * a j * (t ^ ρ i o * t ^ ρ j o * (1 + levelSum ρ o t⁻¹ i j)) =
        b i * b j + ∑ m ∈ Finset.range (∑ k, gromov ρ o k k),
          ((t⁻¹) ^ (m + 1) - (t⁻¹) ^ m) * (b i * b j * ballKernel ρ o (m + 1) i j) := by
      intro i j
      have h2 : ∑ m ∈ Finset.range (∑ k, gromov ρ o k k),
          ((t⁻¹) ^ (m + 1) - (t⁻¹) ^ m) * (b i * b j * ballKernel ρ o (m + 1) i j) =
          b i * b j * levelSum ρ o t⁻¹ i j := by
        rw [levelSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [h2]
      simp only [b]
      ring
    have h3 : ∑ i, ∑ j, a i * a j * (t ^ ρ i o * t ^ ρ j o * (1 + levelSum ρ o t⁻¹ i j)) =
        (∑ i, b i) ^ 2 + ∑ m ∈ Finset.range (∑ k, gromov ρ o k k),
          ((t⁻¹) ^ (m + 1) - (t⁻¹) ^ m) * ∑ i, ∑ j, b i * b j * ballKernel ρ o (m + 1) i j := by
      simp only [h1, Finset.sum_add_distrib]
      congr 1
      · rw [sq, Finset.sum_mul_sum]
      · simp only [Finset.mul_sum]
        calc ∑ i, ∑ j, ∑ m ∈ Finset.range (∑ k, gromov ρ o k k),
              ((t⁻¹) ^ (m + 1) - (t⁻¹) ^ m) * (b i * b j * ballKernel ρ o (m + 1) i j)
            = ∑ i, ∑ m ∈ Finset.range (∑ k, gromov ρ o k k), ∑ j,
              ((t⁻¹) ^ (m + 1) - (t⁻¹) ^ m) * (b i * b j * ballKernel ρ o (m + 1) i j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    rw [h3]
    refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun m _ => ?_)
    exact mul_nonneg (pow_succ_sub_nonneg hq m) (sum_sum_ballKernel_nonneg o (m + 1) b)
  · rw [← hprod i j]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i j)
    have h1 := le_levelSum h o hq i j
    linarith
  · have h1 := levelSum_le h o hq i j
    calc t ^ ρ i o * t ^ ρ j o * (1 + levelSum ρ o t⁻¹ i j)
        ≤ t ^ ρ i o * t ^ ρ j o *
            (t⁻¹) ^ (gromov ρ o i j + 2 * δ * Fintype.card ι) :=
          mul_le_mul_of_nonneg_left (by linarith) (hpos i j)
      _ = (t⁻¹) ^ (2 * δ * Fintype.card ι) *
            (t ^ ρ i o * t ^ ρ j o * (t⁻¹) ^ gromov ρ o i j) := by
          rw [pow_add]
          ring
      _ = (t⁻¹) ^ (2 * δ * Fintype.card ι) * t ^ ρ i j := by rw [hprod]

end Kernel

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
