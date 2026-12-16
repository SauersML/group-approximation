/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Hull

/-!
# Averaging over finitely many involutions

Let `a : κ → G` be a finite family of involutions and `M` the average of the operators `ρ (a i)`. For `p > 0` put
`S = (1 / p) * (1 + M + ... + M ^ (p - 1))`. Then `S` is a self-adjoint contraction, it commutes with everything
that commutes with all `a i`, it moves `x` inside a hull of bounded length, and `‖ρ (a i) (S x) - S x‖ ^ 2` is at most
`(4 * |κ| / p) * ‖x‖ ^ 2`. So for large `p` the vectors `S x` are nearly invariant under all `a i`, at a rate that
does not depend on the representation.

`exists_smoother` states this; nothing else of this file is used later.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (ρ : G →* (H ≃ₗᵢ[ℝ] H)) {κ : Type*} [Fintype κ]

/-- The average of the operators `ρ (a i)`. -/
noncomputable def meanOp (a : κ → G) : Module.End ℝ H where
  toFun x := ((Finset.univ : Finset κ).card : ℝ)⁻¹ • ∑ i, ρ (a i) x
  map_add' x y := by
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' r x := by
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The average of the first `p` powers of `meanOp ρ a`. -/
noncomputable def cesaro (a : κ → G) (p : ℕ) : Module.End ℝ H where
  toFun x := ((Finset.range p).card : ℝ)⁻¹ • ∑ k ∈ Finset.range p, (meanOp ρ a ^ k) x
  map_add' x y := by
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' r x := by
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

variable {ρ}

theorem meanOp_apply (a : κ → G) (x : H) :
    meanOp ρ a x = ((Finset.univ : Finset κ).card : ℝ)⁻¹ • ∑ i, ρ (a i) x := rfl

theorem cesaro_apply (a : κ → G) (p : ℕ) (x : H) :
    cesaro ρ a p x = ((Finset.range p).card : ℝ)⁻¹ • ∑ k ∈ Finset.range p, (meanOp ρ a ^ k) x := rfl

theorem end_pow_zero (M : Module.End ℝ H) (x : H) : (M ^ 0) x = x := by
  rw [pow_zero]
  rfl

theorem end_pow_succ (M : Module.End ℝ H) (k : ℕ) (x : H) : (M ^ (k + 1)) x = M ((M ^ k) x) := by
  rw [pow_succ']
  rfl

theorem end_pow_succ_inside (M : Module.End ℝ H) (k : ℕ) (x : H) :
    (M ^ (k + 1)) x = (M ^ k) (M x) := by
  rw [pow_succ]
  rfl

section Basic

variable [Nonempty κ] {a : κ → G}

theorem norm_meanOp_le (x : H) : ‖meanOp ρ a x‖ ≤ ‖x‖ := by
  rw [meanOp_apply]
  exact norm_average_le Finset.univ_nonempty fun i _ ↦ (norm_rep ρ (a i) x).le

theorem norm_meanOp_pow_le (k : ℕ) (x : H) : ‖(meanOp ρ a ^ k) x‖ ≤ ‖x‖ := by
  induction k with
  | zero => rw [end_pow_zero]
  | succ k ih =>
    rw [end_pow_succ]
    exact (norm_meanOp_le _).trans ih

theorem norm_cesaro_le {p : ℕ} (hp : 0 < p) (x : H) : ‖cesaro ρ a p x‖ ≤ ‖x‖ := by
  rw [cesaro_apply]
  exact norm_average_le (Finset.nonempty_range_iff.2 hp.ne') fun k _ ↦ norm_meanOp_pow_le k x

end Basic

section Symmetric

variable {a : κ → G}

theorem inner_meanOp (ha : ∀ i, a i * a i = 1) (x y : H) :
    inner ℝ (meanOp ρ a x) y = inner ℝ x (meanOp ρ a y) := by
  rw [meanOp_apply, meanOp_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ inner_rep_left ρ (ha i) x y

theorem inner_meanOp_pow (ha : ∀ i, a i * a i = 1) (k : ℕ) (x y : H) :
    inner ℝ ((meanOp ρ a ^ k) x) y = inner ℝ x ((meanOp ρ a ^ k) y) := by
  induction k generalizing y with
  | zero => rw [end_pow_zero, end_pow_zero]
  | succ k ih => rw [end_pow_succ, inner_meanOp ha, ih, ← end_pow_succ_inside]

theorem inner_cesaro (ha : ∀ i, a i * a i = 1) (p : ℕ) (x y : H) :
    inner ℝ (cesaro ρ a p x) y = inner ℝ x (cesaro ρ a p y) := by
  rw [cesaro_apply, cesaro_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ inner_meanOp_pow ha k x y

/-- The telescoping sum: `S x - M (S x) = (1 / p) (x - M ^ p x)`. -/
theorem cesaro_sub_meanOp (p : ℕ) (x : H) :
    cesaro ρ a p x - meanOp ρ a (cesaro ρ a p x) =
      ((Finset.range p).card : ℝ)⁻¹ • (x - (meanOp ρ a ^ p) x) := by
  have h : ∑ k ∈ Finset.range p, ((meanOp ρ a ^ k) x - (meanOp ρ a ^ (k + 1)) x) =
      x - (meanOp ρ a ^ p) x := by
    have h1 : ∑ k ∈ Finset.range p, ((meanOp ρ a ^ k) x - (meanOp ρ a ^ (k + 1)) x) =
        (meanOp ρ a ^ 0) x - (meanOp ρ a ^ p) x :=
      Finset.sum_range_sub' (fun k ↦ (meanOp ρ a ^ k) x) p
    rwa [end_pow_zero] at h1
  rw [← h, cesaro_apply, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [end_pow_succ]

/-- The sum of the squared displacements of `w` under the involutions. -/
theorem sum_norm_sq_eq [Nonempty κ] (ha : ∀ i, a i * a i = 1) (w : H) :
    ∑ i, ‖ρ (a i) w - w‖ ^ 2 =
      2 * (Finset.univ : Finset κ).card * inner ℝ (w - meanOp ρ a w) w := by
  have h0 : ((Finset.univ : Finset κ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 Finset.univ_nonempty)
  have h1 : ∀ i, ‖ρ (a i) w - w‖ ^ 2 = 2 * ‖w‖ ^ 2 - 2 * inner ℝ (ρ (a i) w) w := by
    intro i
    rw [norm_sub_sq_real, norm_rep]
    ring
  have h2 : inner ℝ (meanOp ρ a w) w =
      ((Finset.univ : Finset κ).card : ℝ)⁻¹ * ∑ i, inner ℝ (ρ (a i) w) w := by
    rw [meanOp_apply, real_inner_smul_left, sum_inner]
  have h3 : ((Finset.univ : Finset κ).card : ℝ) * inner ℝ (meanOp ρ a w) w =
      ∑ i, inner ℝ (ρ (a i) w) w := by
    rw [h2, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← h3, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

theorem norm_cesaro_sub_sq_le [Nonempty κ] (ha : ∀ i, a i * a i = 1) {p : ℕ} (hp : 0 < p) (i : κ)
    (x : H) : ‖ρ (a i) (cesaro ρ a p x) - cesaro ρ a p x‖ ^ 2 ≤
      4 * (Finset.univ : Finset κ).card / p * ‖x‖ ^ 2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h1 : ‖ρ (a i) (cesaro ρ a p x) - cesaro ρ a p x‖ ^ 2 ≤
      ∑ j, ‖ρ (a j) (cesaro ρ a p x) - cesaro ρ a p x‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖ρ (a j) (cesaro ρ a p x) - cesaro ρ a p x‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖cesaro ρ a p x - meanOp ρ a (cesaro ρ a p x)‖ ≤ (p : ℝ)⁻¹ * (2 * ‖x‖) := by
    rw [cesaro_sub_meanOp, norm_smul, Finset.card_range, Real.norm_of_nonneg (inv_nonneg.2 hp'.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hp'.le)
    have h3 := norm_sub_le x ((meanOp ρ a ^ p) x)
    have h4 := norm_meanOp_pow_le (ρ := ρ) (a := a) p x
    linarith
  have h5 : inner ℝ (cesaro ρ a p x - meanOp ρ a (cesaro ρ a p x)) (cesaro ρ a p x) ≤
      (p : ℝ)⁻¹ * (2 * ‖x‖) * ‖x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul h2 (norm_cesaro_le hp x) (norm_nonneg _)
      (mul_nonneg (inv_nonneg.2 hp'.le) (mul_nonneg zero_le_two (norm_nonneg _))))
  rw [sum_norm_sq_eq ha] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two (Nat.cast_nonneg _))).trans
    (le_of_eq ?_))
  rw [div_eq_mul_inv]
  ring

end Symmetric

theorem rep_meanOp {a : κ → G} {g : G} (hg : ∀ i, Commute g (a i)) (x : H) :
    ρ g (meanOp ρ a x) = meanOp ρ a (ρ g x) := by
  rw [meanOp_apply, meanOp_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← rep_mul, ← rep_mul, (hg i).eq]

theorem rep_meanOp_pow {a : κ → G} {g : G} (hg : ∀ i, Commute g (a i)) (k : ℕ) (x : H) :
    ρ g ((meanOp ρ a ^ k) x) = (meanOp ρ a ^ k) (ρ g x) := by
  induction k with
  | zero => rw [end_pow_zero, end_pow_zero]
  | succ k ih => rw [end_pow_succ, end_pow_succ, rep_meanOp hg, ih]

theorem rep_cesaro {a : κ → G} {g : G} (hg : ∀ i, Commute g (a i)) (p : ℕ) (x : H) :
    ρ g (cesaro ρ a p x) = cesaro ρ a p (ρ g x) := by
  rw [cesaro_apply, cesaro_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ rep_meanOp_pow hg k x

theorem meanOp_pow_mem_hull [Nonempty κ] {ι : Type*} {gen : ι → G} {a : κ → G} {c : ℕ}
    (hc : ∀ i, WordLE gen c (a i)) {n : ℕ} {v x : H} (hx : x ∈ hull ρ gen n v) (k : ℕ) :
    (meanOp ρ a ^ k) x ∈ hull ρ gen (k * c + n) v := by
  induction k with
  | zero =>
    rw [end_pow_zero, Nat.zero_mul, Nat.zero_add]
    exact hx
  | succ k ih =>
    rw [end_pow_succ, meanOp_apply]
    refine average_mem_hull Finset.univ_nonempty fun i _ ↦ ?_
    exact hull_mono (le_of_eq (by ring)) v (rep_mem_hull (hc i) ih)

theorem cesaro_mem_hull [Nonempty κ] {ι : Type*} {gen : ι → G} {a : κ → G} {c : ℕ}
    (hc : ∀ i, WordLE gen c (a i)) {p : ℕ} (hp : 0 < p) {n : ℕ} {v x : H}
    (hx : x ∈ hull ρ gen n v) : cesaro ρ a p x ∈ hull ρ gen (p * c + n) v := by
  rw [cesaro_apply]
  refine average_mem_hull (Finset.nonempty_range_iff.2 hp.ne') fun k hk ↦ ?_
  refine hull_mono (Nat.add_le_add_right (Nat.mul_le_mul_right c ?_) n) v
    (meanOp_pow_mem_hull hc hx k)
  exact (Finset.mem_range.1 hk).le

/-- **A bounded average which makes all vectors nearly invariant.** For every finite family of involutions `a`
and every `η > 0` there is a length `n` such that in each orthogonal representation some self-adjoint contraction
`S` commutes with the centralizer of the family, stays in hulls of length `n`, and has
`‖ρ (a i) (S x) - S x‖ ≤ η * ‖x‖` for all `i` and `x`. -/
theorem exists_smoother [Nonempty κ] {ι : Type*} {gen : ι → G} {a : κ → G}
    (ha : ∀ i, a i * a i = 1) {c : ℕ} (hc : ∀ i, WordLE gen c (a i)) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : G →* (H ≃ₗᵢ[ℝ] H)),
      ∃ S : Module.End ℝ H, (∀ x y, inner ℝ (S x) y = inner ℝ x (S y)) ∧ (∀ x, ‖S x‖ ≤ ‖x‖) ∧
        (∀ g, (∀ i, Commute g (a i)) → ∀ x, ρ g (S x) = S (ρ g x)) ∧
        (∀ i x, ‖ρ (a i) (S x) - S x‖ ≤ η * ‖x‖) ∧
        ∀ (k : ℕ) (v x : H), x ∈ hull ρ gen k v → S x ∈ hull ρ gen (n + k) v := by
  obtain ⟨p, hp⟩ := exists_nat_gt (4 * ((Finset.univ : Finset κ).card : ℝ) / η ^ 2)
  have hη2 : 0 < η ^ 2 := pow_pos hη 2
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt
    (div_nonneg (mul_nonneg zero_le_four (Nat.cast_nonneg _)) hη2.le) hp
  have hp1 : 0 < p := Nat.cast_pos.1 hp0
  have hp2 : 4 * ((Finset.univ : Finset κ).card : ℝ) / p ≤ η ^ 2 := by
    rw [div_lt_iff₀ hη2] at hp
    rw [div_le_iff₀ hp0]
    linarith
  refine ⟨p * c, fun H _ _ ρ ↦ ⟨cesaro ρ a p, inner_cesaro ha p, norm_cesaro_le hp1,
    fun g hg x ↦ rep_cesaro hg p x, fun i x ↦ ?_, fun k v x hx ↦ cesaro_mem_hull hc hp1 hx⟩⟩
  have h1 : ‖ρ (a i) (cesaro ρ a p x) - cesaro ρ a p x‖ ^ 2 ≤ (η * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact (norm_cesaro_sub_sq_le ha hp1 i x).trans (mul_le_mul_of_nonneg_right hp2 (sq_nonneg _))
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 (mul_nonneg hη.le (norm_nonneg _)))

end Brin2vKazhdan
