/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Sums of independent bounded terms, in finite form

`wt μ g = ∏ i, μ i (g i)` is the weight of the family `g` under the product of the laws `μ i`. The
file contains Chebyshev's inequality for sums `∑ i, c i (g i)` of centred terms.

* `second_moment_le`: the second moment of such a sum is at most the number of terms, if each term
  has second moment at most one.
* `sum_wt_le_of_far`: the weight of the families whose sum has absolute value at least `r` is at
  most `card ι / r ^ 2`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MixingDiameter

universe u v

section Law

variable {σ : Type v} [Fintype σ]

/-- A probability distribution on a finite set. -/
structure IsLaw (ν : σ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ ν s
  sum_eq : ∑ s, ν s = 1

/-- The difference to the mean has mean zero. -/
theorem IsLaw.centred {ν : σ → ℝ} (hν : IsLaw ν) (f : σ → ℝ) :
    ∑ s, ν s * (f s - ∑ s', ν s' * f s') = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hν.sum_eq, one_mul, sub_self]

/-- The variance of a function with values in `[-1, 1]` is at most one. -/
theorem IsLaw.centred_sq_le {ν : σ → ℝ} (hν : IsLaw ν) {f : σ → ℝ} (hf : ∀ s, |f s| ≤ 1) :
    ∑ s, ν s * (f s - ∑ s', ν s' * f s') ^ 2 ≤ 1 := by
  obtain ⟨e, he⟩ : ∃ e, ∑ s, ν s * f s = e := ⟨_, rfl⟩
  rw [he]
  have h : ∀ s, ν s * (f s - e) ^ 2 ≤ ν s - 2 * e * (ν s * f s) + e ^ 2 * ν s := by
    intro s
    have h1 : f s ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hf s)
    have h2 := mul_le_mul_of_nonneg_left h1 (hν.nonneg s)
    have h3 : ν s * (f s - e) ^ 2 = ν s * f s ^ 2 - 2 * e * (ν s * f s) + e ^ 2 * ν s := by ring
    rw [h3]
    linarith
  calc ∑ s, ν s * (f s - e) ^ 2 ≤ ∑ s, (ν s - 2 * e * (ν s * f s) + e ^ 2 * ν s) :=
        Finset.sum_le_sum fun s _ => h s
    _ = 1 - 2 * e * e + e ^ 2 * 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hν.sum_eq, he]
    _ ≤ 1 := by nlinarith [sq_nonneg e]

end Law

section Product

variable {ι : Type u} [Fintype ι] {σ : Type v}

/-- The weight of the family `g` under the product of the weights `μ i`. -/
def wt (μ : ι → σ → ℝ) (g : ι → σ) : ℝ := ∏ i, μ i (g i)

variable [Fintype σ] {μ : ι → σ → ℝ}

theorem wt_nonneg (hμ : ∀ i, IsLaw (μ i)) (g : ι → σ) : 0 ≤ wt μ g :=
  Finset.prod_nonneg fun i _ => (hμ i).nonneg (g i)

variable [DecidableEq ι]

/-- The mean of a product of functions of single coordinates. -/
theorem sum_wt_mul_prod (μ φ : ι → σ → ℝ) :
    ∑ g : ι → σ, wt μ g * ∏ i, φ i (g i) = ∏ i, ∑ s, μ i s * φ i s := by
  calc ∑ g : ι → σ, wt μ g * ∏ i, φ i (g i) = ∑ g : ι → σ, ∏ i, μ i (g i) * φ i (g i) :=
        Finset.sum_congr rfl fun g _ => Finset.prod_mul_distrib.symm
    _ = ∏ i, ∑ s, μ i s * φ i s := (Fintype.prod_sum fun i s => μ i s * φ i s).symm

theorem sum_wt (hμ : ∀ i, IsLaw (μ i)) : ∑ g : ι → σ, wt μ g = 1 := by
  have h := sum_wt_mul_prod μ fun _ _ => 1
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  exact Finset.prod_eq_one fun i _ => (hμ i).sum_eq

/-- The mean of a function of one coordinate. -/
theorem sum_wt_mul_coord (hμ : ∀ i, IsLaw (μ i)) (i : ι) (c : σ → ℝ) :
    ∑ g : ι → σ, wt μ g * c (g i) = ∑ s, μ i s * c s := by
  have h1 : ∀ g : ι → σ, ∏ j, (if j = i then c (g j) else 1) = c (g i) := fun g => by
    rw [Finset.prod_ite_eq' Finset.univ i fun j => c (g j), ite_eq_left (Finset.mem_univ i)]
  calc ∑ g : ι → σ, wt μ g * c (g i)
      = ∑ g : ι → σ, wt μ g * ∏ j, (if j = i then c (g j) else 1) :=
        Finset.sum_congr rfl fun g _ => by rw [h1 g]
    _ = ∏ j, ∑ s, μ j s * (if j = i then c s else 1) :=
        sum_wt_mul_prod μ fun j s => if j = i then c s else 1
    _ = ∑ s, μ i s * (if i = i then c s else 1) := by
        refine Finset.prod_eq_single i (fun j _ hj => ?_) fun hi =>
          absurd (Finset.mem_univ i) hi
        refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (hμ j).sum_eq
        rw [ite_eq_right hj, mul_one]
    _ = ∑ s, μ i s * c s := Finset.sum_congr rfl fun s _ => by rw [ite_eq_left rfl]

/-- Functions of two different coordinates are independent; here one of them has mean zero. -/
theorem sum_wt_mul_coord_mul_coord {i j : ι} (hij : i ≠ j) {c : σ → ℝ} (d : σ → ℝ)
    (h0 : ∑ s, μ i s * c s = 0) : ∑ g : ι → σ, wt μ g * (c (g i) * d (g j)) = 0 := by
  have h1 : ∀ g : ι → σ, ∏ k, ((if k = i then c (g k) else 1) * (if k = j then d (g k) else 1)) =
      c (g i) * d (g j) := fun g => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun k => c (g k),
      Finset.prod_ite_eq' Finset.univ j fun k => d (g k), ite_eq_left (Finset.mem_univ i),
      ite_eq_left (Finset.mem_univ j)]
  calc ∑ g : ι → σ, wt μ g * (c (g i) * d (g j))
      = ∑ g : ι → σ, wt μ g *
          ∏ k, ((if k = i then c (g k) else 1) * (if k = j then d (g k) else 1)) :=
        Finset.sum_congr rfl fun g _ => by rw [h1 g]
    _ = ∏ k, ∑ s, μ k s * ((if k = i then c s else 1) * (if k = j then d s else 1)) :=
        sum_wt_mul_prod μ fun k s => (if k = i then c s else 1) * (if k = j then d s else 1)
    _ = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) (Eq.trans ?_ h0)
        exact Finset.sum_congr rfl fun s _ => by rw [ite_eq_left rfl, ite_eq_right hij, mul_one]

/-- **The second moment** of a sum of independent centred terms. -/
theorem second_moment_le (hμ : ∀ i, IsLaw (μ i)) {c : ι → σ → ℝ}
    (h0 : ∀ i, ∑ s, μ i s * c i s = 0) (h1 : ∀ i, ∑ s, μ i s * c i s ^ 2 ≤ 1) :
    ∑ g : ι → σ, wt μ g * (∑ i, c i (g i)) ^ 2 ≤ Fintype.card ι := by
  have e : ∀ g : ι → σ, wt μ g * (∑ i, c i (g i)) ^ 2 =
      ∑ i, ∑ j, wt μ g * (c i (g i) * c j (g j)) := fun g => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  calc ∑ g : ι → σ, wt μ g * (∑ i, c i (g i)) ^ 2
      = ∑ g : ι → σ, ∑ i, ∑ j, wt μ g * (c i (g i) * c j (g j)) :=
        Finset.sum_congr rfl fun g _ => e g
    _ = ∑ i, ∑ g : ι → σ, ∑ j, wt μ g * (c i (g i) * c j (g j)) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ g : ι → σ, wt μ g * (c i (g i) * c j (g j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i : ι, ∑ j : ι, (if i = j then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          have h2 : ∑ g : ι → σ, wt μ g * c i (g i) ^ 2 = ∑ s, μ i s * c i s ^ 2 :=
            sum_wt_mul_coord hμ i fun s => c i s ^ 2
          refine le_of_eq_of_le ?_ (h1 i)
          rw [← h2]
          exact Finset.sum_congr rfl fun g _ => by rw [sq]
        · rw [ite_eq_right hij]
          exact (sum_wt_mul_coord_mul_coord hij (c j) (h0 i)).le
    _ = Fintype.card ι := by simp

/-- **Chebyshev's inequality** for a sum of independent centred terms. -/
theorem sum_wt_le_of_far (hμ : ∀ i, IsLaw (μ i)) {c : ι → σ → ℝ}
    (h0 : ∀ i, ∑ s, μ i s * c i s = 0) (h1 : ∀ i, ∑ s, μ i s * c i s ^ 2 ≤ 1)
    (B : Finset (ι → σ)) {r : ℝ} (hr : 0 < r) (hB : ∀ g ∈ B, r ≤ |∑ i, c i (g i)|) :
    ∑ g ∈ B, wt μ g ≤ Fintype.card ι / r ^ 2 := by
  rw [le_div_iff₀ (pow_pos hr 2), Finset.sum_mul]
  calc ∑ g ∈ B, wt μ g * r ^ 2 ≤ ∑ g ∈ B, wt μ g * (∑ i, c i (g i)) ^ 2 := by
        refine Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hμ g)
        rw [← sq_abs (∑ i, c i (g i))]
        exact pow_le_pow_left₀ hr.le (hB g hg) 2
    _ ≤ ∑ g : ι → σ, wt μ g * (∑ i, c i (g i)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun g => mul_nonneg (wt_nonneg hμ g) (sq_nonneg _)
    _ ≤ Fintype.card ι := second_moment_le hμ h0 h1

end Product

/-! ### Changing one coordinate -/

section Update

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Type v}

theorem wt_eq (μ : ι → σ → ℝ) (i : ι) (g : ι → σ) :
    wt μ g = μ i (g i) * ∏ j ∈ Finset.univ.erase i, μ j (g j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => μ j (g j)) (Finset.mem_univ i)).symm

theorem wt_update_law (μ : ι → σ → ℝ) (i : ι) (ν : σ → ℝ) (g : ι → σ) :
    wt (Function.update μ i ν) g = ν (g i) * ∏ j ∈ Finset.univ.erase i, μ j (g j) := by
  rw [wt_eq _ i, Function.update_self]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem wt_update_coord (μ : ι → σ → ℝ) (i : ι) (s : σ) (g : ι → σ) :
    wt μ (Function.update g i s) = μ i s * ∏ j ∈ Finset.univ.erase i, μ j (g j) := by
  rw [wt_eq _ i, Function.update_self]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Multiplying the coordinate `i` by an involution `c`, with a certain probability: this can be
done with the law of the coordinate, or with the function whose mean is taken. -/
theorem sum_wt_update [Fintype σ] [Group σ] {c : σ} (hc : c * c = 1) (μ : ι → σ → ℝ) (i : ι)
    (a b : ℝ) (H : (ι → σ) → ℝ) :
    ∑ g, wt (Function.update μ i fun s => a * μ i s + b * μ i (s * c)) g * H g =
      a * ∑ g, wt μ g * H g + b * ∑ g, wt μ g * H (Function.update g i (g i * c)) := by
  have hτ : Function.Involutive fun g : ι → σ => Function.update g i (g i * c) := fun g => by
    change Function.update (Function.update g i (g i * c)) i
      (Function.update g i (g i * c) i * c) = g
    rw [Function.update_self, Function.update_idem, mul_assoc, hc, mul_one,
      Function.update_eq_self]
  have h1 : ∑ g, wt μ (Function.update g i (g i * c)) * H g =
      ∑ g, wt μ g * H (Function.update g i (g i * c)) := by
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_)
      (Equiv.sum_comp (Function.Involutive.toPerm _ hτ) fun g =>
        wt μ g * H (Function.update g i (g i * c)))
    exact congrArg (fun k => wt μ (Function.update g i (g i * c)) * H k) (hτ g).symm
  rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [wt_update_law, wt_update_coord, wt_eq μ i g]
  ring

end Update

end MixingDiameter
