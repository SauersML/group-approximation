/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# A Bessel inequality with errors for commuting involutions

Let `a : κ → G` be finitely many involutions, `B` their product in some order, and `v` a vector moved by at most `c`
by each of them. For each `i` let `S i` be a self-adjoint contraction which commutes with `ρ (a i)` and has nearly
invariant values under the other `a j`. Then the vectors `x i = S i (S i (ρ (a i) v - v))` are nearly orthogonal, and
each has nearly the inner product `‖x i‖ ^ 2` or more with `ρ B v - v`. Hence

`∑ i, ‖x i‖ ^ 2 ≤ ‖ρ B v - v‖ ^ 2 + (small error)`,

which is `sum_norm_sq_smoothed_le`. If moving `v` by the product `B` is cheap, then the single displacements are
small on average, after smoothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ρ : G →* (H ≃ₗᵢ[ℝ] H)} {κ : Type*} {a : κ → G}

/-- For an involution `g`, twice `⟪x, g v - v⟫` is minus `⟪g x - x, g v - v⟫`. -/
theorem two_mul_inner_rep_sub {g : G} (hg : g * g = 1) (x v : H) :
    2 * inner ℝ x (ρ g v - v) = - inner ℝ (ρ g x - x) (ρ g v - v) := by
  have h1 : inner ℝ (ρ g x) (ρ g v) = inner ℝ x v := (ρ g).inner_map_map x v
  have h2 : inner ℝ (ρ g x) v = inner ℝ x (ρ g v) := inner_rep_left ρ hg x v
  simp only [inner_sub_left, inner_sub_right]
  rw [h1, h2]
  ring

theorem abs_inner_rep_sub_le {g : G} (hg : g * g = 1) {x v : H} {δ c : ℝ} (hx : ‖ρ g x - x‖ ≤ δ)
    (hv : ‖ρ g v - v‖ ≤ c) : |inner ℝ x (ρ g v - v)| ≤ δ * c := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hx
  have h1 := two_mul_inner_rep_sub (ρ := ρ) hg x v
  have h2 : |inner ℝ (ρ g x - x) (ρ g v - v)| ≤ δ * c :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hv (norm_nonneg _) hδ)
  have h3 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith [h3.1, h3.2, abs_nonneg (inner ℝ (ρ g x - x) (ρ g v - v))],
    by linarith [h3.1, h3.2, abs_nonneg (inner ℝ (ρ g x - x) (ρ g v - v))]⟩

/-- Moving the first letter of a product over to the other side costs little. -/
theorem abs_inner_rep_sub_inner_le {g : G} (hg : g * g = 1) {x y : H} {δ b : ℝ}
    (hx : ‖ρ g x - x‖ ≤ δ) (hy : ‖y‖ ≤ b) : |inner ℝ x (ρ g y) - inner ℝ x y| ≤ δ * b := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hx
  rw [← inner_rep_left ρ hg x y, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hy (norm_nonneg _) hδ)

theorem rep_cons_sub (i : κ) (l : List κ) (v : H) :
    ρ ((i :: l).map a).prod v - v =
      ρ (a i) (ρ (l.map a).prod v - v) + (ρ (a i) v - v) := by
  rw [List.map_cons, List.prod_cons, rep_mul, map_sub]
  abel

/-- A vector nearly invariant under all letters is nearly orthogonal to the displacement by a word. -/
theorem abs_inner_list_le (ha : ∀ i, a i * a i = 1) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) {v x : H}
    (hv : Slow ρ a c v) (l : List κ) (hx : ∀ j ∈ l, ‖ρ (a j) x - x‖ ≤ δ) :
    |inner ℝ x (ρ (l.map a).prod v - v)| ≤ (l.length : ℝ) ^ 2 * (δ * c) := by
  have hδc : 0 ≤ δ * c := mul_nonneg hδ hc
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, rep_one, sub_self, inner_zero_right, abs_zero]
    exact mul_nonneg (sq_nonneg _) hδc
  | cons i l ih =>
    have h1 := ih fun j hj ↦ hx j (List.mem_cons_of_mem i hj)
    have h2 := abs_inner_rep_sub_inner_le (ρ := ρ) (ha i) (hx i List.mem_cons_self)
      (hv.norm_list_prod l)
    have h3 := abs_inner_rep_sub_le (ρ := ρ) (ha i) (hx i List.mem_cons_self) (hv i)
    have h4 : (((i :: l).length : ℕ) : ℝ) = l.length + 1 := by simp
    have h5 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h6 : 0 ≤ (l.length : ℝ) * (δ * c) := mul_nonneg h5 hδc
    have h7 : δ * (l.length * c) = (l.length : ℝ) * (δ * c) := by ring
    have h8 : ((l.length : ℝ) + 1) ^ 2 * (δ * c) =
        (l.length : ℝ) ^ 2 * (δ * c) + 2 * ((l.length : ℝ) * (δ * c)) + δ * c := by ring
    rw [h7] at h2
    rw [h4, h8, rep_cons_sub, inner_add_right]
    have k1 := abs_le.1 h1
    have k2 := abs_le.1 h2
    have k3 := abs_le.1 h3
    exact abs_le.2 ⟨by linarith [k1.1, k2.1, k3.1], by linarith [k1.2, k2.2, k3.2]⟩

/-- If `x` is reversed by the letter `a i` and nearly invariant under the others, then its inner product with
the displacement by a word containing `i` once is nearly that with the displacement by `a i` alone. -/
theorem inner_list_ge (ha : ∀ i, a i * a i = 1) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) {v x : H}
    (hv : Slow ρ a c v) {i : κ} (hi : ρ (a i) x = -x) (l : List κ) (hnd : l.Nodup) (hil : i ∈ l)
    (hx : ∀ j ∈ l, j ≠ i → ‖ρ (a j) x - x‖ ≤ δ) :
    inner ℝ x (ρ (a i) v - v) - (l.length : ℝ) ^ 2 * (δ * c) ≤
      inner ℝ x (ρ (l.map a).prod v - v) := by
  have hδc : 0 ≤ δ * c := mul_nonneg hδ hc
  induction l with
  | nil => exact absurd hil List.not_mem_nil
  | cons j l ih =>
    obtain ⟨hjl, hnd'⟩ := List.nodup_cons.1 hnd
    have h4 : (((j :: l).length : ℕ) : ℝ) = l.length + 1 := by simp
    have h5 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h6 : 0 ≤ (l.length : ℝ) * (δ * c) := mul_nonneg h5 hδc
    have h8 : ((l.length : ℝ) + 1) ^ 2 * (δ * c) =
        (l.length : ℝ) ^ 2 * (δ * c) + 2 * ((l.length : ℝ) * (δ * c)) + δ * c := by ring
    rw [h4, h8, rep_cons_sub, inner_add_right]
    by_cases hji : j = i
    · subst hji
      have h1 : inner ℝ x (ρ (a j) (ρ (l.map a).prod v - v)) =
          - inner ℝ x (ρ (l.map a).prod v - v) := by
        rw [← inner_rep_left ρ (ha j), hi, inner_neg_left]
      have h2 := abs_le.1 (abs_inner_list_le ha hc hδ hv l fun k hk ↦
        hx k (List.mem_cons_of_mem j hk) fun h ↦ hjl (h ▸ hk))
      rw [h1]
      linarith [h2.1, h2.2]
    · have hil' : i ∈ l := (List.mem_cons.1 hil).resolve_left fun h ↦ hji h.symm
      have h1 := ih hnd' hil' fun k hk ↦ hx k (List.mem_cons_of_mem j hk)
      have hxj := hx j List.mem_cons_self hji
      have h2 := abs_inner_rep_sub_inner_le (ρ := ρ) (ha j) hxj (hv.norm_list_prod l)
      have h3 := abs_le.1 (abs_inner_rep_sub_le (ρ := ρ) (ha j) hxj (hv j))
      have h7 : δ * (l.length * c) = (l.length : ℝ) * (δ * c) := by ring
      rw [h7] at h2
      have k2 := abs_le.1 h2
      linarith [k2.1, h3.1]

/-- The sum of nearly orthogonal vectors. -/
theorem norm_sum_sq_le [Fintype κ] {x : κ → H} {e₂ : ℝ} (he₂ : 0 ≤ e₂)
    (h2 : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ e₂) :
    ‖∑ i, x i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 + Fintype.card κ * (Fintype.card κ * e₂) := by
  classical
  have h3 : ∀ i, ∑ j, inner ℝ (x i) (x j) ≤ ‖x i‖ ^ 2 + Fintype.card κ * e₂ := by
    intro i
    have h4 : ∀ j ∈ (Finset.univ : Finset κ),
        inner ℝ (x i) (x j) ≤ (if i = j then ‖x i‖ ^ 2 else 0) + e₂ := by
      intro j _
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
        linarith
      · rw [ite_eq_right hij, zero_add]
        exact h2 i j hij
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have h6 : ∀ i ∈ (Finset.univ : Finset κ),
      inner ℝ (x i) (∑ j, x j) ≤ ‖x i‖ ^ 2 + Fintype.card κ * e₂ := by
    intro i _
    rw [inner_sum]
    exact h3 i
  refine (Finset.sum_le_sum h6).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **Bessel's inequality with errors.** -/
theorem sum_norm_sq_le_of_nearly_orthogonal [Fintype κ] {x : κ → H} {y : H} {e₁ e₂ : ℝ}
    (he₂ : 0 ≤ e₂) (h1 : ∀ i, ‖x i‖ ^ 2 - e₁ ≤ inner ℝ (x i) y)
    (h2 : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ e₂) :
    ∑ i, ‖x i‖ ^ 2 ≤
      ‖y‖ ^ 2 + 2 * (Fintype.card κ * e₁) + Fintype.card κ * (Fintype.card κ * e₂) := by
  have h5 := norm_sum_sq_le he₂ h2
  have h7 : ∑ i, ‖x i‖ ^ 2 - Fintype.card κ * e₁ ≤ inner ℝ (∑ i, x i) y := by
    rw [sum_inner]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ h1 i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h8 := norm_sub_sq_real (∑ i, x i) y
  have h9 := sq_nonneg ‖∑ i, x i - y‖
  linarith

/-- **The displacements by single commuting involutions, after smoothing, are controlled by the displacement by
their product.** -/
theorem sum_norm_sq_smoothed_le [Fintype κ] (ha : ∀ i, a i * a i = 1) {c η : ℝ} (hc : 0 ≤ c)
    (hη : 0 ≤ η) {v : H} (hv : Slow ρ a c v) {S : κ → Module.End ℝ H}
    (hsymm : ∀ i x y, inner ℝ (S i x) y = inner ℝ x (S i y)) (hnorm : ∀ i x, ‖S i x‖ ≤ ‖x‖)
    (hcomm : ∀ i x, ρ (a i) (S i x) = S i (ρ (a i) x))
    (hslow : ∀ i j x, j ≠ i → ‖ρ (a j) (S i x) - S i x‖ ≤ η * ‖x‖)
    (l : List κ) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∑ i, ‖S i (S i (ρ (a i) v - v))‖ ^ 2 ≤ ‖ρ (l.map a).prod v - v‖ ^ 2 +
      2 * (Fintype.card κ * ((l.length : ℝ) ^ 2 * (η * c * c))) +
        Fintype.card κ * (Fintype.card κ * (η * c * c)) := by
  have hηc : 0 ≤ η * c := mul_nonneg hη hc
  have hηcc : 0 ≤ η * c * c := mul_nonneg hηc hc
  -- the displacement by `a i`, and what the smoothing makes of it
  have hz : ∀ i, ρ (a i) (ρ (a i) v - v) = -(ρ (a i) v - v) := by
    intro i
    rw [map_sub, ← rep_mul, ha i, rep_one, neg_sub]
  have hxi : ∀ i, ρ (a i) (S i (S i (ρ (a i) v - v))) = -S i (S i (ρ (a i) v - v)) := by
    intro i
    rw [hcomm, hcomm, hz, map_neg, map_neg]
  have hzc : ∀ i, ‖S i (ρ (a i) v - v)‖ ≤ c := fun i ↦ (hnorm i _).trans (hv i)
  have hxc : ∀ i, ‖S i (S i (ρ (a i) v - v))‖ ≤ c := fun i ↦ (hnorm i _).trans (hzc i)
  have hxj : ∀ i j, j ≠ i →
      ‖ρ (a j) (S i (S i (ρ (a i) v - v))) - S i (S i (ρ (a i) v - v))‖ ≤ η * c := fun i j hj ↦
    (hslow i j _ hj).trans (mul_le_mul_of_nonneg_left (hzc i) hη)
  have k1 : ∀ i, ‖S i (S i (ρ (a i) v - v))‖ ^ 2 - (l.length : ℝ) ^ 2 * (η * c * c) ≤
      inner ℝ (S i (S i (ρ (a i) v - v))) (ρ (l.map a).prod v - v) := by
    intro i
    have h1 := inner_list_ge ha hc hηc hv (hxi i) l hnd (hall i) fun j _ hj ↦ hxj i j hj
    have h2 : ‖S i (S i (ρ (a i) v - v))‖ ^ 2 ≤
        inner ℝ (S i (S i (ρ (a i) v - v))) (ρ (a i) v - v) := by
      rw [hsymm, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm i _) 2
    linarith
  have k2 : ∀ i j, i ≠ j →
      inner ℝ (S i (S i (ρ (a i) v - v))) (S j (S j (ρ (a j) v - v))) ≤ η * c * c := by
    intro i j hij
    have h1 := two_mul_inner_rep_sub (ρ := ρ) (ha j) (S i (S i (ρ (a i) v - v)))
      (S j (S j (ρ (a j) v - v)))
    have h2 : ρ (a j) (S j (S j (ρ (a j) v - v))) - S j (S j (ρ (a j) v - v)) =
        (-2 : ℝ) • S j (S j (ρ (a j) v - v)) := by
      rw [hxi j, neg_smul, two_smul]
      abel
    rw [h2, real_inner_smul_right, real_inner_smul_right] at h1
    have h3 : |inner ℝ (ρ (a j) (S i (S i (ρ (a i) v - v))) - S i (S i (ρ (a i) v - v)))
        (S j (S j (ρ (a j) v - v)))| ≤ η * c * c :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hxj i j (Ne.symm hij)) (hxc j) (norm_nonneg _) hηc)
    have h4 := abs_le.1 h3
    linarith [h4.1, h4.2]
  exact sum_norm_sq_le_of_nearly_orthogonal hηcc k1 k2

end Brin2vKazhdan
