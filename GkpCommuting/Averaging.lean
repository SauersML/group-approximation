/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Energy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Approximate systems of permutations of a finite set

`System p m A` consists of permutations `σ i` of a finite set `A` with `σ i ^ p = 1`, any two of
which generate, away from a small set of bad points, a group in which their commutator is central.

* `mean p σ` is the average of a function on `A` over the powers of `σ`.
* `System.norm_gap_lower`: the lower bound for the norm of `gap f` by the energy of `f`, with an
  error that only sees the values of `f` near the bad points.
* `System.weight`: how strongly the bad points are felt after `K` averaging steps.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open scoped InnerProductSpace commutatorElement Finset

section Mean

variable {A : Type} [Fintype A]

/-- A permutation of `A` acts on the functions on `A`. -/
noncomputable def shiftOp (A : Type) [Fintype A] :
    Equiv.Perm A →* Module.End ℝ (EuclideanSpace ℝ A) where
  toFun σ :=
    { toFun := fun f => WithLp.toLp 2 fun a => f (σ⁻¹ a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    refine LinearMap.ext fun f => PiLp.ext fun a => ?_
    show f ((1 : Equiv.Perm A)⁻¹ a) = f a
    rw [inv_one]
    rfl
  map_mul' σ τ := by
    refine LinearMap.ext fun f => PiLp.ext fun a => ?_
    show f ((σ * τ)⁻¹ a) = f (τ⁻¹ (σ⁻¹ a))
    rw [mul_inv_rev]
    rfl

theorem shiftOp_apply (σ : Equiv.Perm A) (f : EuclideanSpace ℝ A) (a : A) :
    shiftOp A σ f a = f (σ⁻¹ a) := rfl

theorem inner_eq_sum (f g : EuclideanSpace ℝ A) : ⟪f, g⟫_ℝ = ∑ a, f a * g a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => Real.inner_apply _ _

theorem adj_shiftOp (σ : Equiv.Perm A) : Adj (shiftOp A σ) (shiftOp A σ⁻¹) := fun f g => by
  rw [inner_eq_sum, inner_eq_sum]
  refine (Equiv.sum_comp σ fun a => shiftOp A σ f a * g a).symm.trans
    (Finset.sum_congr rfl fun a _ => ?_)
  have e1 : σ⁻¹ (σ a) = a := σ.symm_apply_apply a
  rw [shiftOp_apply, shiftOp_apply, e1, inv_inv]

/-- The average of a function over the powers of a permutation. -/
noncomputable def mean (p : ℕ) (σ : Equiv.Perm A) : Module.End ℝ (EuclideanSpace ℝ A) :=
  avg p (shiftOp A σ)

variable {p : ℕ} (hp : p ≠ 0) {σ : Equiv.Perm A} (hσ : σ ^ p = 1)

include hσ in
theorem shiftOp_pow : shiftOp A σ ^ p = 1 := by rw [← map_pow, hσ, map_one]

include hp hσ in
theorem mean_eq_inv : mean p σ = avg p (shiftOp A σ⁻¹) := by
  refine avg_eq_of_mul_eq_one hp ?_ (shiftOp_pow hσ) ?_
  · exact shiftOp_pow (by rw [inv_pow, hσ, inv_one])
  · rw [← map_mul, mul_inv_cancel, map_one]

include hp hσ in
theorem adj_mean : Adj (mean p σ) (mean p σ) := by
  have h : Adj (avg p (shiftOp A σ)) (avg p (shiftOp A σ⁻¹)) :=
    (Adj.sum (Finset.range p) fun r => (adj_shiftOp σ).pow r).smul (p : ℝ)⁻¹
  rw [← mean_eq_inv hp hσ] at h
  exact h

include hp hσ in
theorem mean_idem : mean p σ * mean p σ = mean p σ := avg_idem hp (shiftOp_pow hσ)

include hp hσ in
theorem mean_apply (f : EuclideanSpace ℝ A) (a : A) :
    mean p σ f a = (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, f ((σ ^ r) a) := by
  have h : ∀ r : ℕ, ((shiftOp A σ⁻¹ ^ r) f) a = f ((σ ^ r) a) := by
    intro r
    rw [← map_pow, shiftOp_apply, inv_pow, inv_inv]
  rw [mean_eq_inv hp hσ, avg_def, LinearMap.smul_apply, PiLp.smul_apply, LinearMap.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.sum_congr rfl fun r _ => h r]

include hσ in
theorem mean_shift (f : EuclideanSpace ℝ A) (a : A) : mean p σ f (σ a) = mean p σ f a := by
  have h : shiftOp A σ (mean p σ f) = mean p σ f :=
    LinearMap.congr_fun (mul_avg (shiftOp_pow hσ)) f
  have e1 : σ⁻¹ (σ a) = a := σ.symm_apply_apply a
  have h2 : shiftOp A σ (mean p σ f) (σ a) = mean p σ f (σ a) := by rw [h]
  rw [shiftOp_apply, e1] at h2
  exact h2.symm

include hp hσ in
theorem mean_nonneg {f : EuclideanSpace ℝ A} (hf : ∀ a, 0 ≤ f a) (a : A) : 0 ≤ mean p σ f a := by
  rw [mean_apply hp hσ]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ => hf _)

include hp hσ in
theorem mean_le_one {f : EuclideanSpace ℝ A} (hf : ∀ a, f a ≤ 1) (a : A) : mean p σ f a ≤ 1 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  rw [mean_apply hp hσ, inv_mul_le_iff₀ hp', mul_one]
  calc ∑ r ∈ Finset.range p, f ((σ ^ r) a) ≤ ∑ _r ∈ Finset.range p, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ => hf _
    _ = p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

include hp in
/-- If a permutation fixes a point then so do the averages over it. -/
theorem mean_apply_of_eq {τ : Equiv.Perm A} (hσ : σ ^ p = 1) (hτ : τ ^ p = 1)
    (f : EuclideanSpace ℝ A) {a : A} (h : ∀ r : ℕ, (σ ^ r) a = (τ ^ r) a) :
    mean p σ f a = mean p τ f a := by
  rw [mean_apply hp hσ, mean_apply hp hτ, Finset.sum_congr rfl fun r _ => congrArg f (h r)]

include hp hσ in
theorem mean_apply_of_fixed (f : EuclideanSpace ℝ A) {a : A} (h : σ a = a) :
    mean p σ f a = f a := by
  have h1 : ∀ r : ℕ, (σ ^ r) a = ((1 : Equiv.Perm A) ^ r) a := by
    intro r
    rw [one_pow]
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ]
      show (σ ^ r) (σ a) = a
      rw [h, ih]
      rfl
  have h2 : mean p (1 : Equiv.Perm A) f a = f a := by
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have h3 : ∀ r ∈ Finset.range p, f (((1 : Equiv.Perm A) ^ r) a) = f a := by
      intro r _
      rw [one_pow]
      rfl
    rw [mean_apply hp (one_pow p), Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp', one_mul]
  rw [mean_apply_of_eq hp hσ (one_pow p) f h1, h2]

end Mean

/-! ### Systems -/

/-- Permutations `σ i` of order `p`, any two of which generate, off the set `bad`, an action of a
group in which their commutator is central. The permutations `α` and `β` are honest generators of
such a group: they agree with `σ i` and `σ j`, except that they may fix some bad points. -/
structure System (p m : ℕ) (A : Type) where
  /-- The permutations. -/
  σ : Fin m → Equiv.Perm A
  /-- The points near which the relations may fail. -/
  bad : Finset A
  /-- Every permutation has order dividing `p`. -/
  order : ∀ i, σ i ^ p = 1
  /-- The relations between two of the permutations. -/
  pair : ∀ i j, i ≠ j → ∃ α β : Equiv.Perm A, α ^ p = 1 ∧ β ^ p = 1 ∧
    Commute ⁅α, β⁆ α ∧ Commute ⁅α, β⁆ β ∧
    ∀ a, (∀ r : ℕ, (α ^ r) a = (σ i ^ r) a ∧ (β ^ r) a = (σ j ^ r) a) ∨
      (a ∈ bad ∧ α a = a ∧ β a = a)

/-- The number of ways to leave the set `U` by one of the permutations `σ i`. -/
def boundary {A : Type} [DecidableEq A] {m : ℕ} (σ : Fin m → Equiv.Perm A) (U : Finset A) : ℕ :=
  ∑ i, #{a ∈ U | σ i a ∉ U}

/-- The indicator function of a finite set. -/
noncomputable def ind {A : Type} [DecidableEq A] (U : Finset A) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 fun a => if a ∈ U then 1 else 0

section Indicator

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem ind_apply (U : Finset A) (a : A) : ind U a = if a ∈ U then (1 : ℝ) else 0 := rfl

omit [Fintype A] in
theorem ind_nonneg (U : Finset A) (a : A) : 0 ≤ ind U a := by
  rw [ind_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

omit [Fintype A] in
theorem ind_le_one (U : Finset A) (a : A) : ind U a ≤ 1 := by
  rw [ind_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem inner_ind (f : EuclideanSpace ℝ A) (U : Finset A) : ⟪f, ind U⟫_ℝ = ∑ a ∈ U, f a := by
  have h : ∀ a, f a * ind U a = if a ∈ U then f a else 0 := by
    intro a
    rw [ind_apply]
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  rw [inner_eq_sum, Finset.sum_congr rfl fun a _ => h a, Finset.sum_ite_mem, Finset.univ_inter]

/-- Leaving `U` by a power of `σ`. -/
theorem card_leave_pow (σ : Equiv.Perm A) (U : Finset A) (r : ℕ) :
    #{a ∈ U | (σ ^ r) a ∉ U} ≤ r * #{a ∈ U | σ a ∉ U} := by
  induction r with
  | zero =>
    rw [zero_mul, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha h
    exact h ha
  | succ r ih =>
    have h1 : ({a ∈ U | (σ ^ (r + 1)) a ∉ U} : Finset A) ⊆
        {a ∈ U | (σ ^ r) a ∉ U} ∪ ({a | (σ ^ r) a ∈ U ∧ σ ((σ ^ r) a) ∉ U} : Finset A) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : (σ ^ r) a ∈ U
      · refine Or.inr ⟨Finset.mem_univ a, h, ?_⟩
        have h2 := ha.2
        rw [pow_succ'] at h2
        exact h2
      · exact Or.inl ⟨ha.1, h⟩
    have h2 : #({a | (σ ^ r) a ∈ U ∧ σ ((σ ^ r) a) ∉ U} : Finset A) ≤ #{a ∈ U | σ a ∉ U} := by
      refine Finset.card_le_card_of_injOn (fun a => (σ ^ r) a) ?_ ((σ ^ r).injective.injOn)
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ha'
    calc #{a ∈ U | (σ ^ (r + 1)) a ∉ U}
        ≤ #{a ∈ U | (σ ^ r) a ∉ U} + #({a | (σ ^ r) a ∈ U ∧ σ ((σ ^ r) a) ∉ U} : Finset A) :=
          (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      _ ≤ r * #{a ∈ U | σ a ∉ U} + #{a ∈ U | σ a ∉ U} := Nat.add_le_add ih h2
      _ = (r + 1) * #{a ∈ U | σ a ∉ U} := by ring

/-- The energy of an indicator function is at most `p` times the boundary. -/
theorem norm_sub_mean_ind_le {p : ℕ} (hp : p ≠ 0) {σ : Equiv.Perm A} (hσ : σ ^ p = 1)
    (U : Finset A) :
    ‖ind U - mean p σ (ind U)‖ ^ 2 ≤ p * (#{a ∈ U | σ a ∉ U} : ℝ) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  rw [← (adj_mean hp hσ).inner_sub (mean_idem hp hσ), inner_ind]
  have h1 : ∀ a ∈ U, (ind U - mean p σ (ind U)) a =
      (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, if (σ ^ r) a ∉ U then (1 : ℝ) else 0 := by
    intro a ha
    have h2 : ∀ r ∈ Finset.range p, (if (σ ^ r) a ∉ U then (1 : ℝ) else 0) =
        1 - ind U ((σ ^ r) a) := by
      intro r _
      rw [ind_apply]
      by_cases h : (σ ^ r) a ∈ U
      · rw [if_neg (not_not.mpr h), if_pos h, sub_self]
      · rw [if_pos h, if_neg h, sub_zero]
    rw [PiLp.sub_apply, mean_apply hp hσ, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ hp'.ne', ind_apply U a, if_pos ha]
  have h3 : ∀ r ∈ Finset.range p, (∑ a ∈ U, if (σ ^ r) a ∉ U then (1 : ℝ) else 0) ≤
      p * (#{a ∈ U | σ a ∉ U} : ℝ) := by
    intro r hr
    rw [Finset.sum_boole]
    have h4 : #{a ∈ U | (σ ^ r) a ∉ U} ≤ p * #{a ∈ U | σ a ∉ U} :=
      (card_leave_pow σ U r).trans (Nat.mul_le_mul_right _ (Finset.mem_range.mp hr).le)
    exact_mod_cast h4
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm, inv_mul_le_iff₀ hp']
  calc ∑ r ∈ Finset.range p, (∑ a ∈ U, if (σ ^ r) a ∉ U then (1 : ℝ) else 0)
      ≤ ∑ _r ∈ Finset.range p, p * (#{a ∈ U | σ a ∉ U} : ℝ) := Finset.sum_le_sum h3
    _ = p * (p * (#{a ∈ U | σ a ∉ U} : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Indicator

namespace System

variable {p m : ℕ} {A : Type} [Fintype A] (D : System p m A)

/-- The averages over the permutations of the system. -/
noncomputable def proj (i : Fin m) : Module.End ℝ (EuclideanSpace ℝ A) := mean p (D.σ i)

variable (hp : p.Prime)

include hp in
theorem adj_proj (i : Fin m) : Adj (D.proj i) (D.proj i) := adj_mean hp.ne_zero (D.order i)

include hp in
theorem proj_idem (i : Fin m) : D.proj i * D.proj i = D.proj i := mean_idem hp.ne_zero (D.order i)

/-- The relation behind the angle inequality for two honest permutations. -/
theorem mean_pair_nonneg {α β : Equiv.Perm A} (hα : α ^ p = 1) (hβ : β ^ p = 1)
    (h1 : Commute ⁅α, β⁆ α) (h2 : Commute ⁅α, β⁆ β) (hp : p.Prime) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hq : q ^ 2 = (p : ℝ)⁻¹) (f : EuclideanSpace ℝ A) :
    0 ≤ 2 * ⟪f - mean p α f, f - mean p β f⟫_ℝ + q * ‖f - mean p α f‖ ^ 2 +
      q * ‖f - mean p β f‖ ^ 2 := by
  have hz : ⁅α, β⁆ ^ p = 1 := commutator_pow hα h1
  have hxy : shiftOp A α * shiftOp A β = shiftOp A ⁅α, β⁆ * (shiftOp A β * shiftOp A α) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [commutatorElement_def]
    group
  have hzx : Commute (shiftOp A ⁅α, β⁆) (shiftOp A α) := h1.map (shiftOp A)
  have hzy : Commute (shiftOp A ⁅α, β⁆) (shiftOp A β) := h2.map (shiftOp A)
  have iY : mean p β * mean p β = mean p β := mean_idem hp.ne_zero hβ
  have r1 : mean p ⁅α, β⁆ * (mean p β * mean p α) = mean p ⁅α, β⁆ * (mean p α * mean p β) :=
    avg_comm_on_center hxy (shiftOp_pow hz) hzx hzy
  have r2 : (1 - mean p ⁅α, β⁆) * (mean p β * (mean p α * mean p β)) =
      (p : ℝ)⁻¹ • ((1 - mean p ⁅α, β⁆) * mean p β) :=
    avg_compression hp hxy (shiftOp_pow hβ) (shiftOp_pow hz) hzx hzy
  have hXZ : mean p α * mean p ⁅α, β⁆ = mean p ⁅α, β⁆ * mean p α :=
    (commute_avg (commute_avg hzx p).symm p).eq
  have hYZ : mean p β * mean p ⁅α, β⁆ = mean p ⁅α, β⁆ * mean p β :=
    (commute_avg (commute_avg hzy p).symm p).eq
  have r3 : mean p β * (mean p α * mean p β) = mean p ⁅α, β⁆ * (mean p α * mean p β)
      + q ^ 2 • mean p β - q ^ 2 • (mean p ⁅α, β⁆ * mean p β) := by
    have e1 : mean p ⁅α, β⁆ * (mean p β * (mean p α * mean p β)) =
        mean p ⁅α, β⁆ * (mean p α * mean p β) := by
      calc mean p ⁅α, β⁆ * (mean p β * (mean p α * mean p β))
          = mean p ⁅α, β⁆ * (mean p β * mean p α) * mean p β := by simp only [mul_assoc]
        _ = mean p ⁅α, β⁆ * (mean p α * (mean p β * mean p β)) := by
            rw [r1]; simp only [mul_assoc]
        _ = mean p ⁅α, β⁆ * (mean p α * mean p β) := by rw [iY]
    rw [sub_mul, one_mul, sub_mul, one_mul, e1, ← hq, smul_sub, sub_eq_iff_eq_add] at r2
    rw [r2]
    abel
  have key := pair_nonneg hq0 hq1 (adj_mean hp.ne_zero hα) (adj_mean hp.ne_zero hβ)
    (adj_mean hp.ne_zero hz) (mean_idem hp.ne_zero hα) iY (mean_idem hp.ne_zero hz) hXZ hYZ r1 r3 f
  rw [(adj_mean hp.ne_zero hα).inner_sub (mean_idem hp.ne_zero hα),
    (adj_mean hp.ne_zero hβ).inner_sub iY] at key
  exact key

/-- The energy of `f` at the bad points. -/
noncomputable def loss (f : EuclideanSpace ℝ A) (i : Fin m) : ℝ :=
  ∑ a ∈ D.bad, (f a - D.proj i f a) ^ 2

include hp in
/-- The angle inequality for two permutations of a system, with an error at the bad points. -/
theorem inner_pair_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : q ^ 2 = (p : ℝ)⁻¹)
    {i j : Fin m} (hij : i ≠ j) (f : EuclideanSpace ℝ A) :
    -((q * (‖f - D.proj i f‖ ^ 2 + ‖f - D.proj j f‖ ^ 2) + (D.loss f i + D.loss f j)) / 2) ≤
      ⟪f - D.proj i f, f - D.proj j f⟫_ℝ := by
  classical
  obtain ⟨α, β, hα, hβ, h1, h2, h3⟩ := D.pair i j hij
  have key := mean_pair_nonneg hα hβ h1 h2 hp hq0 hq1 hq f
  have hloss : D.loss f i + D.loss f j = ∑ a, if a ∈ D.bad then
      (f a - D.proj i f a) ^ 2 + (f a - D.proj j f a) ^ 2 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib]
    rfl
  have hterm : ∀ a, 2 * ((f - mean p α f) a * (f - mean p β f) a) + q * (f - mean p α f) a ^ 2 +
      q * (f - mean p β f) a ^ 2 ≤
      2 * ((f - D.proj i f) a * (f - D.proj j f) a) + q * (f - D.proj i f) a ^ 2 +
      q * (f - D.proj j f) a ^ 2 + (if a ∈ D.bad then
      (f a - D.proj i f a) ^ 2 + (f a - D.proj j f a) ^ 2 else 0) := by
    intro a
    simp only [PiLp.sub_apply]
    rcases h3 a with h | ⟨h4, h5, h6⟩
    · have e1 : mean p α f a = D.proj i f a :=
        mean_apply_of_eq hp.ne_zero hα (D.order i) f fun r => (h r).1
      have e2 : mean p β f a = D.proj j f a :=
        mean_apply_of_eq hp.ne_zero hβ (D.order j) f fun r => (h r).2
      rw [e1, e2]
      refine le_add_of_nonneg_right ?_
      split_ifs
      · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact le_rfl
    · rw [mean_apply_of_fixed hp.ne_zero hα f h5, mean_apply_of_fixed hp.ne_zero hβ f h6, if_pos h4]
      have e1 := mul_nonneg hq0.le (sq_nonneg (f a - D.proj i f a))
      have e2 := mul_nonneg hq0.le (sq_nonneg (f a - D.proj j f a))
      have e3 := sq_nonneg ((f a - D.proj i f a) + (f a - D.proj j f a))
      nlinarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset A)) => hterm a
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [inner_eq_sum, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at key
  rw [inner_eq_sum, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hloss]
  simp only [Finset.sum_add_distrib] at hsum ⊢
  linarith

theorem double_sum (N B : Fin m → ℝ) (q : ℝ) :
    ∑ i, ∑ j, ((if i = j then (1 + q) * N i + B i else 0) -
      (q * (N i + N j) + (B i + B j)) / 2) =
    (1 + q - m * q) * ∑ i, N i + (1 - m) * ∑ i, B i := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

include hp in
/-- **The lower bound for the gap.** -/
theorem norm_gap_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : q ^ 2 = (p : ℝ)⁻¹)
    (f : EuclideanSpace ℝ A) :
    (1 + q - m * q) * energy D.proj f ≤ ‖gap D.proj f‖ ^ 2 + m * ∑ i, D.loss f i := by
  have h0 : ∀ i, 0 ≤ D.loss f i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖gap D.proj f‖ ^ 2 = ∑ i, ∑ j, ⟪f - D.proj i f, f - D.proj j f⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, gap_apply, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  have h2 : ∀ i j, (if i = j then (1 + q) * ‖f - D.proj i f‖ ^ 2 + D.loss f i else 0) -
      (q * (‖f - D.proj i f‖ ^ 2 + ‖f - D.proj j f‖ ^ 2) + (D.loss f i + D.loss f j)) / 2 ≤
      ⟪f - D.proj i f, f - D.proj j f⟫_ℝ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      apply le_of_eq
      ring
    · rw [if_neg hij, zero_sub]
      exact D.inner_pair_lower hp hq0 hq1 hq hij f
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => h2 i j
  rw [double_sum (fun i => ‖f - D.proj i f‖ ^ 2) (fun i => D.loss f i) q, ← h1] at h3
  have h4 : 0 ≤ ∑ i, D.loss f i := Finset.sum_nonneg fun i _ => h0 i
  have h5 : energy D.proj f = ∑ i, ‖f - D.proj i f‖ ^ 2 := rfl
  rw [h5]
  linarith

/-! ### The influence of the bad points -/

theorem card_mul_mix_apply (hm : 0 < m) (f : EuclideanSpace ℝ A) (a : A) :
    (m : ℝ) * mix D.proj f a = ∑ i, D.proj i f a := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : gap D.proj f a = ∑ i, (f a - D.proj i f a) := by
    rw [gap_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [mix_apply, PiLp.sub_apply, PiLp.smul_apply, h1, smul_eq_mul, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hm', one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_sub_cancel]

include hp in
theorem mix_bounds (hm : 0 < m) {f : EuclideanSpace ℝ A} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (a : A) :
    0 ≤ mix D.proj f a ∧ mix D.proj f a ≤ 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := D.card_mul_mix_apply hm f a
  have h2 : 0 ≤ ∑ i, D.proj i f a :=
    Finset.sum_nonneg fun i _ => mean_nonneg hp.ne_zero (D.order i) (fun b => (hf b).1) a
  have h3 : ∑ i, D.proj i f a ≤ ∑ _i : Fin m, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => mean_le_one hp.ne_zero (D.order i) (fun b => (hf b).2) a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
  rw [← h1] at h2 h3
  constructor
  · exact nonneg_of_mul_nonneg_right h2 hm'
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith

include hp in
/-- For functions with values in `[0, 1]` the loss is controlled by the values of the function and
of its mean at the bad points. -/
theorem sum_loss_le (hm : 0 < m) {f : EuclideanSpace ℝ A} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    ∑ i, D.loss f i ≤ m * (∑ a ∈ D.bad, f a + ∑ a ∈ D.bad, mix D.proj f a) := by
  have h1 : ∀ a i, (f a - D.proj i f a) ^ 2 ≤ f a + D.proj i f a := by
    intro a i
    have h2 : 0 ≤ D.proj i f a := mean_nonneg hp.ne_zero (D.order i) (fun b => (hf b).1) a
    have h3 : D.proj i f a ≤ 1 := mean_le_one hp.ne_zero (D.order i) (fun b => (hf b).2) a
    have h4 := hf a
    nlinarith [mul_nonneg h4.1 h2, mul_nonneg h4.1 (sub_nonneg.mpr h4.2),
      mul_nonneg h2 (sub_nonneg.mpr h3)]
  have h5 : ∀ a, ∑ i, (f a + D.proj i f a) = m * (f a + mix D.proj f a) := by
    intro a
    rw [Finset.sum_add_distrib, ← D.card_mul_mix_apply hm f a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add]
  calc ∑ i, D.loss f i = ∑ a ∈ D.bad, ∑ i, (f a - D.proj i f a) ^ 2 := Finset.sum_comm
    _ ≤ ∑ a ∈ D.bad, ∑ i, (f a + D.proj i f a) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => h1 a i
    _ = m * (∑ a ∈ D.bad, f a + ∑ a ∈ D.bad, mix D.proj f a) := by
        rw [Finset.sum_congr rfl fun a _ => h5 a, ← Finset.mul_sum, Finset.sum_add_distrib]

variable [DecidableEq A]

/-- How strongly the bad points are felt at `a` after at most `K` averaging steps. -/
noncomputable def weight (K : ℕ) (a : A) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (mix D.proj ^ k) (ind D.bad) a

include hp in
theorem pow_mix_bounds (hm : 0 < m) (U : Finset A) (k : ℕ) :
    ∀ a, 0 ≤ (mix D.proj ^ k) (ind U) a ∧ (mix D.proj ^ k) (ind U) a ≤ 1 := by
  induction k with
  | zero => exact fun a => ⟨ind_nonneg U a, ind_le_one U a⟩
  | succ k ih =>
    intro a
    rw [pow_succ']
    exact D.mix_bounds hp hm ih a

include hp in
theorem weight_nonneg (hm : 0 < m) (K : ℕ) (a : A) : 0 ≤ D.weight K a :=
  Finset.sum_nonneg fun k _ => (D.pow_mix_bounds hp hm D.bad k a).1

include hp in
/-- The mass of the iterates of an indicator function on a second set. -/
theorem sum_pow_mix (U V : Finset A) (k : ℕ) :
    ∑ a ∈ V, (mix D.proj ^ k) (ind U) a = ∑ a ∈ U, (mix D.proj ^ k) (ind V) a := by
  have h := (adj_mix (D.adj_proj hp)).pow k (ind U) (ind V)
  rw [inner_ind, real_inner_comm, inner_ind] at h
  exact h

include hp in
theorem sum_bad_le_weight (hm : 0 < m) (U : Finset A) {k K : ℕ} (hk : k ≤ K) :
    ∑ a ∈ D.bad, (mix D.proj ^ k) (ind U) a ≤ ∑ a ∈ U, D.weight K a := by
  rw [D.sum_pow_mix hp]
  refine Finset.sum_le_sum fun a _ => ?_
  exact Finset.single_le_sum (f := fun k => (mix D.proj ^ k) (ind D.bad) a)
    (fun k _ => (D.pow_mix_bounds hp hm D.bad k a).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

include hp in
theorem sum_weight_le (hm : 0 < m) (K : ℕ) : ∑ a, D.weight K a ≤ (K + 1) * (#D.bad : ℝ) := by
  have h1 : ∀ k ∈ Finset.range (K + 1),
      ∑ a, (mix D.proj ^ k) (ind D.bad) a ≤ (#D.bad : ℝ) := by
    intro k _
    rw [D.sum_pow_mix hp D.bad Finset.univ k]
    calc ∑ a ∈ D.bad, (mix D.proj ^ k) (ind Finset.univ) a ≤ ∑ _a ∈ D.bad, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => (D.pow_mix_bounds hp hm Finset.univ k a).2
      _ = (#D.bad : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  calc ∑ a, D.weight K a = ∑ k ∈ Finset.range (K + 1), ∑ a, (mix D.proj ^ k) (ind D.bad) a :=
        Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range (K + 1), (#D.bad : ℝ) := Finset.sum_le_sum h1
    _ = (K + 1) * (#D.bad : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]

include hp in
theorem energy_ind_le (U : Finset A) :
    energy D.proj (ind U) ≤ p * (boundary D.σ U : ℝ) := by
  rw [boundary, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => norm_sub_mean_ind_le hp.ne_zero (D.order i) U

end System

end GkpCommuting
