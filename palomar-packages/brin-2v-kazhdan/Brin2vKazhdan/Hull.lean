/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Words
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel

/-!
# Short words and nearly invariant vectors

Throughout, `ρ` is an orthogonal representation of a group `G` on a real inner product space `H`, and
`gen : ι → G` is a family of elements.

* `Slow ρ gen ε v`: each `gen i` moves the vector `v` by at most `ε`;
* `hull ρ gen n v`: the convex hull of the vectors `ρ g v`, where `g` is a word of length at most `n`.

A vector of `hull ρ gen n v` is within `n * ε` of `v` when `v` is slow (`norm_sub_le_of_mem_hull`), and hulls
compose with added lengths (`hull_trans`). This is how bounded averages of group elements are handled.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (ρ : G →* (H ≃ₗᵢ[ℝ] H)) {ι : Type*} (gen : ι → G)

theorem rep_mul (g h : G) (x : H) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

theorem rep_one (x : H) : ρ 1 x = x := by
  rw [map_one]
  rfl

theorem rep_inv_apply (g : G) (x : H) : ρ g⁻¹ (ρ g x) = x := by
  rw [← rep_mul, inv_mul_cancel, rep_one]

theorem norm_rep (g : G) (x : H) : ‖ρ g x‖ = ‖x‖ := (ρ g).norm_map x

theorem norm_rep_sub_rep (g : G) (x y : H) : ‖ρ g x - ρ g y‖ = ‖x - y‖ := by
  rw [← map_sub]
  exact norm_rep ρ g _

/-- The inverse of `g` moves a vector as far as `g` does. -/
theorem norm_rep_inv_sub (g : G) (x : H) : ‖ρ g⁻¹ x - x‖ = ‖ρ g x - x‖ := by
  have h := norm_rep_sub_rep ρ g⁻¹ x (ρ g x)
  rw [rep_inv_apply ρ g x] at h
  rw [h]
  exact norm_sub_rev x (ρ g x)

/-- An involution is a self-adjoint operator. -/
theorem inner_rep_left {g : G} (hg : g * g = 1) (x y : H) :
    inner ℝ (ρ g x) y = inner ℝ x (ρ g y) := by
  have h : ρ g (ρ g y) = y := by rw [← rep_mul, hg, rep_one]
  calc inner ℝ (ρ g x) y = inner ℝ (ρ g x) (ρ g (ρ g y)) := by rw [h]
    _ = inner ℝ x (ρ g y) := (ρ g).inner_map_map x (ρ g y)

/-- Every generator moves `v` by at most `ε`. -/
def Slow (ε : ℝ) (v : H) : Prop := ∀ i, ‖ρ (gen i) v - v‖ ≤ ε

variable {ρ gen}

theorem Slow.nonneg [Nonempty ι] {ε : ℝ} {v : H} (hv : Slow ρ gen ε v) : 0 ≤ ε :=
  (norm_nonneg _).trans (hv (Classical.arbitrary ι))

theorem Slow.norm_list_prod {ε : ℝ} {v : H} (hv : Slow ρ gen ε v) (w : List ι) :
    ‖ρ (w.map gen).prod v - v‖ ≤ w.length * ε := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, rep_one, sub_self, norm_zero, List.length_nil, Nat.cast_zero,
      zero_mul]
  | cons i w ih =>
    have h1 : ρ ((i :: w).map gen).prod v - v =
        ρ (gen i) (ρ (w.map gen).prod v - v) + (ρ (gen i) v - v) := by
      rw [List.map_cons, List.prod_cons, rep_mul, map_sub]
      abel
    have h2 : (((i :: w).length : ℕ) : ℝ) * ε = w.length * ε + ε := by
      rw [List.length_cons]
      push_cast
      ring
    rw [h1, h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hv i))
    rw [norm_rep]
    exact ih

theorem Slow.norm_word {ε : ℝ} {v : H} (hv : Slow ρ gen ε v) (hε : 0 ≤ ε) {n : ℕ} {g : G}
    (hg : WordLE gen n g) : ‖ρ g v - v‖ ≤ n * ε := by
  obtain ⟨w, hw, rfl⟩ := hg
  exact (hv.norm_list_prod w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hw) hε)

variable (ρ gen)

/-- The convex hull of the translates of `v` by the words of length at most `n`. -/
def hull (n : ℕ) (v : H) : Set H := convexHull ℝ {x | ∃ g, WordLE gen n g ∧ ρ g v = x}

variable {ρ gen}

theorem rep_self_mem_hull {n : ℕ} {g : G} (hg : WordLE gen n g) (v : H) : ρ g v ∈ hull ρ gen n v :=
  subset_convexHull ℝ _ ⟨g, hg, rfl⟩

theorem self_mem_hull (n : ℕ) (v : H) : v ∈ hull ρ gen n v := by
  have h := rep_self_mem_hull (ρ := ρ) (wordLE_one gen n) v
  rwa [rep_one] at h

theorem convex_hull (n : ℕ) (v : H) : Convex ℝ (hull ρ gen n v) := convex_convexHull ℝ _

/-- To show that a hull lies in a convex set it is enough to look at the translates. -/
theorem hull_subset {n : ℕ} {v : H} {C : Set H} (hC : Convex ℝ C)
    (h : ∀ g, WordLE gen n g → ρ g v ∈ C) : hull ρ gen n v ⊆ C := by
  refine convexHull_min ?_ hC
  rintro _ ⟨g, hg, rfl⟩
  exact h g hg

theorem hull_mono {n k : ℕ} (h : n ≤ k) (v : H) : hull ρ gen n v ⊆ hull ρ gen k v :=
  hull_subset (convex_hull k v) fun _ hg ↦ rep_self_mem_hull (hg.mono h) v

theorem rep_mem_hull {n k : ℕ} {g : G} {v x : H} (hg : WordLE gen k g) (hx : x ∈ hull ρ gen n v) :
    ρ g x ∈ hull ρ gen (k + n) v := by
  have hC : Convex ℝ ((ρ g).toLinearEquiv.toLinearMap ⁻¹' hull ρ gen (k + n) v) :=
    (convex_hull (k + n) v).linear_preimage _
  have h : hull ρ gen n v ⊆ (ρ g).toLinearEquiv.toLinearMap ⁻¹' hull ρ gen (k + n) v := by
    refine hull_subset hC fun g' hg' ↦ ?_
    show ρ g (ρ g' v) ∈ hull ρ gen (k + n) v
    rw [← rep_mul]
    exact rep_self_mem_hull (hg.mul hg') v
  exact h hx

theorem hull_trans {n k : ℕ} {v x y : H} (hx : x ∈ hull ρ gen n v) (hy : y ∈ hull ρ gen k x) :
    y ∈ hull ρ gen (k + n) v :=
  hull_subset (convex_hull (k + n) v) (fun _ hg ↦ rep_mem_hull hg hx) hy

/-- A hull contains the averages of its elements. -/
theorem average_mem_hull {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {n : ℕ} {v : H} {f : κ → H}
    (hf : ∀ i ∈ s, f i ∈ hull ρ gen n v) :
    ((s.card : ℝ)⁻¹ • ∑ i ∈ s, f i) ∈ hull ρ gen n v := by
  have h0 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs)
  rw [Finset.smul_sum]
  refine (convex_hull n v).sum_mem (fun i _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) ?_ hf
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0]

theorem norm_sub_le_of_mem_hull {ε : ℝ} {v x : H} (hv : Slow ρ gen ε v) (hε : 0 ≤ ε) {n : ℕ}
    (hx : x ∈ hull ρ gen n v) : ‖x - v‖ ≤ n * ε := by
  have h : hull ρ gen n v ⊆ Metric.closedBall v (n * ε) := by
    refine hull_subset (convex_closedBall _ _) fun g hg ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hv.norm_word hε hg
  have h1 := h hx
  rwa [Metric.mem_closedBall, dist_eq_norm] at h1

/-! ### Norms of averages -/

/-- The square of the norm of an average is at most the average of the squares. -/
theorem norm_average_sq_le {κ : Type*} {s : Finset κ} (hs : s.Nonempty) (f : κ → H) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h0 : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans sq_sum_le_card_mul_sum_sq
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le), mul_pow]
  calc ((s.card : ℝ)⁻¹) ^ 2 * ‖∑ i ∈ s, f i‖ ^ 2
      ≤ ((s.card : ℝ)⁻¹) ^ 2 * (s.card * ∑ i ∈ s, ‖f i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2 := by
        rw [sq ((s.card : ℝ)⁻¹), mul_assoc, ← mul_assoc ((s.card : ℝ)⁻¹) (s.card : ℝ),
          inv_mul_cancel₀ h0.ne', one_mul]

/-- An average of vectors of norm at most `a` has norm at most `a`. -/
theorem norm_average_le {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {f : κ → H} {a : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ a) : ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, f i‖ ≤ a := by
  have h0 : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  have h1 : ‖∑ i ∈ s, f i‖ ≤ s.card * a := by
    refine (norm_sum_le_of_le s hf).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
  calc (s.card : ℝ)⁻¹ * ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ)⁻¹ * (s.card * a) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h0.le)
    _ = a := by rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

/-- How far an average is moved, in terms of its members. -/
theorem rep_average_sub {κ : Type*} (s : Finset κ) (f : κ → H) (g : G) :
    ρ g ((s.card : ℝ)⁻¹ • ∑ i ∈ s, f i) - (s.card : ℝ)⁻¹ • ∑ i ∈ s, f i =
      (s.card : ℝ)⁻¹ • ∑ i ∈ s, (ρ g (f i) - f i) := by
  rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]

end Brin2vKazhdan
