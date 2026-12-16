import GroupApproximation.PerfectOrGuessing.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Guessing: every group is imitated with errors `(D, t)` if `t + D² / 2 = 1`

One can imitate a finite piece of a group without knowing anything about the group.  The usual way is to take random
matrices.  Here is a way without randomness, and with permutations.

Let `S` be the finite piece, and let `V` be the group of all functions from `S` to the integers modulo `3`.  The *label*
of `x ≠ 1` is the function that is `1` at `x` and `0` elsewhere; the label of `1` is `0`.  The sum of two labels of
elements `≠ 1` is never a label, because the sum of its values is `2`.  Now take `n` rooms with a copy of `V` in each.
The permutation for `x` does nothing in the first `m` rooms and adds the label of `x` in the other rooms.

* `exists_perm_guess`: the permutations for `y` and `z` agree on exactly the share `m / n` of all points if `y ≠ z`,
  and so do the permutation for `y * z` and the product of those for `y` and `z` if `y, z ≠ 1`;
* `imitated_of_one_le`: every group is imitated with errors `(D, t)` if `t + D² / 2 ≥ 1`;
* `quality_le_guess`: `quality G ≤ √3 - 1` for every group `G`;
* `imitated_quality`: the number `quality G` is attained.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix

noncomputable section

/-! ### Labels -/

section Label

variable {G : Type*} [Group G] {S : Finset G}

open scoped Classical in
/-- The label of `x`: the function that is `1` at `x` and `0` elsewhere, and `0` if `x = 1`. -/
def label (S : Finset G) (x : G) : S → ZMod 3 := fun s => if x ≠ 1 ∧ (s : G) = x then 1 else 0

theorem label_one : label S 1 = 0 := funext fun _ => if_neg fun h => h.1 rfl

theorem label_self {x : G} (hS : x ∈ S) (hx : x ≠ 1) : label S x ⟨x, hS⟩ = 1 := if_pos ⟨hx, rfl⟩

theorem label_of_ne {x y : G} (hS : y ∈ S) (h : y ≠ x) : label S x ⟨y, hS⟩ = 0 := if_neg fun h1 => h h1.2

theorem sum_label {x : G} (hS : x ∈ S) (hx : x ≠ 1) : ∑ s, label S x s = 1 := by
  rw [Fintype.sum_eq_single (⟨x, hS⟩ : S), label_self hS hx]
  exact fun s hs => if_neg fun h => hs (Subtype.ext h.2)

/-- Different elements have different labels. -/
theorem label_ne {y z : G} (hy : y ∈ S) (hz : z ∈ S) (h : y ≠ z) : label S y ≠ label S z := by
  intro h1
  by_cases hy1 : y = 1
  · have h2 := congrFun h1 ⟨z, hz⟩
    rw [label_self hz fun h3 => h (hy1.trans h3.symm), label_of_ne hz h.symm] at h2
    exact absurd h2 (by decide)
  · have h2 := congrFun h1 ⟨y, hy⟩
    rw [label_self hy hy1, label_of_ne hy h] at h2
    exact absurd h2 (by decide)

/-- The sum of the labels of two elements `≠ 1` is not a label. -/
theorem label_ne_add {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hy1 : y ≠ 1) (hz1 : z ≠ 1) :
    label S x ≠ label S y + label S z := by
  intro h
  have h2 : ∑ s, label S x s = 1 + 1 := by
    have h3 : ∑ s, label S x s = ∑ s, (label S y s + label S z s) :=
      Finset.sum_congr rfl fun s _ => congrFun h s
    rw [h3, Finset.sum_add_distrib, sum_label hy hy1, sum_label hz hz1]
  by_cases hx1 : x = 1
  · rw [hx1, label_one] at h2
    have h3 : ∑ s : S, (0 : S → ZMod 3) s = 0 := Finset.sum_eq_zero fun _ _ => rfl
    exact absurd (h3.symm.trans h2) (by decide)
  · rw [sum_label hx hx1] at h2
    exact absurd h2 (by decide)

end Label

/-! ### Rooms -/

section Rooms

variable {V : Type*} [AddCommGroup V] {m n : ℕ}

/-- Do nothing in the first `m` rooms, add `w` in the others. -/
def shift (m n : ℕ) (w : V) : Equiv.Perm (V × Fin n) where
  toFun p := (if (p.2 : ℕ) < m then p.1 else p.1 + w, p.2)
  invFun p := (if (p.2 : ℕ) < m then p.1 else p.1 - w, p.2)
  left_inv p := by by_cases h : (p.2 : ℕ) < m <;> simp [h]
  right_inv p := by by_cases h : (p.2 : ℕ) < m <;> simp [h]

theorem shift_apply (w : V) (p : V × Fin n) :
    shift m n w p = (if (p.2 : ℕ) < m then p.1 else p.1 + w, p.2) := rfl

theorem shift_zero : shift m n (0 : V) = 1 := by
  refine Equiv.ext fun p => ?_
  simp [shift_apply]

theorem shift_mul (v w : V) : shift m n v * shift m n w = shift m n (v + w) := by
  refine Equiv.ext fun p => ?_
  simp only [Equiv.Perm.mul_apply, shift_apply]
  by_cases h : (p.2 : ℕ) < m
  · simp only [if_pos h]
  · simp only [if_neg h, add_assoc, add_comm w v]

theorem shift_eq_iff {v w : V} (h : v ≠ w) (p : V × Fin n) :
    shift m n v p = shift m n w p ↔ (p.2 : ℕ) < m := by
  rw [shift_apply, shift_apply]
  by_cases hp : (p.2 : ℕ) < m
  · rw [if_pos hp, if_pos hp]
    exact iff_of_true rfl hp
  · rw [if_neg hp, if_neg hp]
    exact iff_of_false (fun h1 => h (add_left_cancel (Prod.mk.inj h1).1)) hp

/-- Two different elements of `V` act in the same way exactly in the first `m` rooms. -/
theorem ncard_shift_eq [Fintype V] (hmn : m ≤ n) {v w : V} (h : v ≠ w) :
    {p : V × Fin n | shift m n v p = shift m n w p}.ncard = Fintype.card V * m := by
  have h1 : {p : V × Fin n | shift m n v p = shift m n w p}
      = ((Finset.univ ×ˢ (Finset.univ.filter fun i : Fin n => (i : ℕ) < m) : Finset (V × Fin n)) :
        Set (V × Fin n)) := by
    ext p
    simp only [Set.mem_setOf_eq, shift_eq_iff h, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and]
  rw [h1, Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fin.card_filter_val_lt, min_eq_right hmn]

end Rooms

/-! ### The permutations -/

/-- The share of the points on which two permutations agree. -/
def agree {d : ℕ} (σ τ : Equiv.Perm (Fin d)) : ℝ := ({i | σ i = τ i}.ncard : ℝ) / d

theorem agree_permCongr {Y : Type*} {d : ℕ} (e : Y ≃ Fin d) (σ τ : Equiv.Perm Y) :
    agree (e.permCongr σ) (e.permCongr τ) = ({y | σ y = τ y}.ncard : ℝ) / d := by
  have h : {i | e.permCongr σ i = e.permCongr τ i} = e '' {y | σ y = τ y} := by
    ext i
    rw [Set.mem_setOf_eq, Equiv.permCongr_apply, Equiv.permCongr_apply, e.apply_eq_iff_eq]
    constructor
    · exact fun h1 => ⟨e.symm i, h1, e.apply_symm_apply i⟩
    · rintro ⟨y, hy, rfl⟩
      rw [e.symm_apply_apply]
      exact hy
  rw [agree, h, Set.ncard_image_of_injective _ e.injective]

theorem agree_comm {d : ℕ} (σ τ : Equiv.Perm (Fin d)) : agree σ τ = agree τ σ :=
  congrArg (fun s : Set (Fin d) => (s.ncard : ℝ) / d) (Set.ext fun _ => eq_comm)

theorem agree_nonneg {d : ℕ} (σ τ : Equiv.Perm (Fin d)) : 0 ≤ agree σ τ := by
  rw [agree]
  positivity

variable {G : Type*} [Group G]

/-- **Guessing with permutations.**  For every finite piece `S` of a group and all `m ≤ n` there are permutations of
finitely many points, one for every element, such that all agreements that the group does not force are exactly
`m / n`. -/
theorem exists_perm_guess (S : Finset G) {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    ∃ (d : ℕ) (σ : G → Equiv.Perm (Fin d)), 0 < d ∧ σ 1 = 1 ∧
      (∀ y ∈ S, ∀ z ∈ S, y * z ∈ S → y ≠ 1 → z ≠ 1 → agree (σ y * σ z) (σ (y * z)) = m / n) ∧
      ∀ y ∈ S, ∀ z ∈ S, y ≠ z → agree (σ y) (σ z) = m / n := by
  classical
  have hV : 0 < Fintype.card (S → ZMod 3) := Fintype.card_pos
  have hd : Fintype.card ((S → ZMod 3) × Fin n) = Fintype.card (S → ZMod 3) * n := by
    rw [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty ((S → ZMod 3) × Fin n ≃ Fin (Fintype.card ((S → ZMod 3) × Fin n))) := ⟨Fintype.equivFin _⟩
  have key : ∀ v w : S → ZMod 3, v ≠ w →
      agree (e.permCongr (shift m n v)) (e.permCongr (shift m n w)) = (m : ℝ) / n := by
    intro v w h
    rw [agree_permCongr, ncard_shift_eq hmn h, hd, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hV.ne')
  obtain ⟨σ, hσ⟩ : ∃ σ : G → Equiv.Perm (Fin (Fintype.card ((S → ZMod 3) × Fin n))),
      ∀ x, σ x = e.permCongr (shift m n (label S x)) := ⟨_, fun _ => rfl⟩
  refine ⟨_, σ, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact Nat.mul_pos hV hn
  · rw [hσ, label_one, shift_zero]
    exact map_one e.permCongrHom
  · intro y hy z hz hyz hy1 hz1
    rw [hσ, hσ, hσ, ← Equiv.permCongr_mul, shift_mul]
    exact key _ _ (label_ne_add hyz hy hz hy1 hz1).symm
  · intro y hy z hz h
    rw [hσ, hσ]
    exact key _ _ (label_ne hy hz h)

/-! ### From permutations to matrices -/

/-- The unitary matrix of a permutation, such that products go to products. -/
def permU {d : ℕ} (σ : Equiv.Perm (Fin d)) : unitaryGroup (Fin d) ℂ :=
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul, _root_.mul_inv_cancel,
      permMatrix_one]⟩

theorem permU_val {d : ℕ} (σ : Equiv.Perm (Fin d)) : (permU σ).1 = σ⁻¹.permMatrix ℂ := rfl

theorem permU_one {d : ℕ} : permU (1 : Equiv.Perm (Fin d)) = 1 :=
  Subtype.ext (by rw [permU_val, _root_.inv_one, permMatrix_one, UnitaryGroup.one_val])

theorem permU_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) : (permU σ).1 * (permU τ).1 = (permU (σ * τ)).1 := by
  rw [permU_val, permU_val, permU_val, ← permMatrix_mul, _root_.mul_inv_rev]

theorem permU_unitary {d : ℕ} (σ : Equiv.Perm (Fin d)) : (permU σ).1ᴴ * (permU σ).1 = 1 := by
  rw [← star_eq_conjTranspose, UnitaryGroup.star_mul_self]

/-- The inner product of two permutation matrices is the share on which the permutations agree. -/
theorem ntr_permU {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    ntr ((permU σ).1ᴴ * (permU τ).1) = ((agree σ τ : ℝ) : ℂ) := by
  have h : Function.fixedPoints (τ⁻¹ * σ : Equiv.Perm (Fin d)) = {i | σ i = τ i} := by
    ext i
    exact Equiv.Perm.inv_eq_iff_eq (f := τ) (x := σ i) (y := i)
  rw [permU_val, permU_val, conjTranspose_permMatrix, _root_.inv_inv, ← permMatrix_mul, ntr, trace_permutation, h,
    agree, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]

/-- **Every group is imitated with errors `(D, t)` if `t + D² / 2 ≥ 1`.** -/
theorem imitated_of_one_le {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (h : 1 ≤ t + D ^ 2 / 2) : Imitated G D t := by
  intro S ε _ hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : (0 : ℝ) < n := (one_div_pos.2 hε).trans hn
  have hp0 : 0 ≤ min t 1 := le_min ht zero_le_one
  have hmn : ⌈min t 1 * n⌉₊ ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_left hn0.le (min_le_right _ _))
  have hlow : min t 1 ≤ (⌈min t 1 * n⌉₊ : ℝ) / n := (le_div_iff₀ hn0).2 (Nat.le_ceil _)
  have hup : (⌈min t 1 * n⌉₊ : ℝ) / n ≤ t + ε := by
    rw [div_le_iff₀ hn0]
    have h2 := (Nat.ceil_lt_add_one (mul_nonneg hp0 hn0.le)).le
    have h3 : 1 < n * ε := (div_lt_iff₀ hε).1 hn
    have h4 : min t 1 * n ≤ t * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
    rw [add_mul, mul_comm ε]
    linarith
  have hD2 : 1 ≤ min t 1 + D ^ 2 / 2 := by
    rcases le_total t 1 with h1 | h1
    · rwa [min_eq_left h1]
    · rw [min_eq_right h1]
      linarith [sq_nonneg D]
  obtain ⟨d, σ, hd, hσ, hmul, hsep⟩ := exists_perm_guess S hmn (Nat.cast_pos.1 hn0)
  obtain ⟨u, hu⟩ : ∃ u : G → unitaryGroup (Fin d) ℂ, ∀ x, u x = permU (σ x) := ⟨_, fun _ => rfl⟩
  refine ⟨d, u, hd, by rw [hu, hσ, permU_one], fun y hy z hz hyz => ?_, fun y hy z hz hyz => ?_⟩
  · rw [hu, hu, hu]
    by_cases hy1 : y = 1
    · rw [permU_mul, hy1, one_mul, hσ, one_mul, sub_self, nrm_zero]
      exact add_nonneg hD hε.le
    by_cases hz1 : z = 1
    · rw [permU_mul, hz1, mul_one, hσ, mul_one, sub_self, nrm_zero]
      exact add_nonneg hD hε.le
    have h1 := hmul y hy z hz hyz hy1 hz1
    rw [permU_mul, nrm_sub_eq hd (permU_unitary _) (permU_unitary _), ntr_permU, agree_comm, h1,
      Complex.ofReal_re]
    exact (Real.sqrt_le_iff.2 ⟨hD, by linarith⟩).trans (le_add_of_nonneg_right hε.le)
  · rw [hu, hu, ntr_permU, Complex.norm_real, Real.norm_of_nonneg (agree_nonneg _ _), hsep y hy z hz hyz]
    exact hup

/-! ### The number for products and traces at once -/

theorem guess_eq : (√3 - 1) + (√3 - 1) ^ 2 / 2 = 1 := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination h / 2

theorem guess_nonneg : 0 ≤ √3 - 1 := sub_nonneg.2 (Real.one_le_sqrt.2 (by norm_num))

variable (G)

/-- Guessing imitates every group with both errors `√3 - 1 = 0.732…`. -/
theorem imitated_guess : Imitated G (√3 - 1) (√3 - 1) :=
  imitated_of_one_le guess_nonneg guess_nonneg guess_eq.ge

/-- **No group is imitated worse than by guessing.** -/
theorem quality_le_guess : quality G ≤ √3 - 1 := quality_le guess_nonneg (imitated_guess G)

/-- The number `quality G` is attained. -/
theorem imitated_quality : Imitated G (quality G) (quality G) := by
  intro S ε h1 hε
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (s := {c : ℝ | 0 ≤ c ∧ Imitated G c c})
    ⟨_, guess_nonneg, imitated_guess G⟩ (lt_add_of_pos_right (quality G) (half_pos hε))
  obtain ⟨d, u, hd, hu, hmul, hsep⟩ := hc.2 S (ε / 2) h1 (half_pos hε)
  exact ⟨d, u, hd, hu, fun y hy z hz hyz => (hmul y hy z hz hyz).trans (by linarith),
    fun y hy z hz hyz => (hsep y hy z hz hyz).trans (by linarith)⟩

end

end GroupApproximation.PerfectOrGuessing
