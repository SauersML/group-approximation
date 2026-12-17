/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.Quad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Large return probabilities

Let `t` be an element of a group and let `H` be a finite subgroup. If each step of a walk is `t` or
`t⁻¹`, or has all its conjugates by `1, t, …, t^(r-1)` in `H`, then the function which counts the
`i < r` with `t^i x ∈ H` is almost invariant, and the return probabilities are large.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

variable {G : Type*} [Group G]

open Classical in
/-- The indicator function of a subgroup. -/
noncomputable def ind (H : Subgroup G) (x : G) : ℝ := if x ∈ H then 1 else 0

theorem ind_nonneg (H : Subgroup G) (x : G) : 0 ≤ ind H x := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mul_left (H : Subgroup G) {h : G} (hh : h ∈ H) (x : G) : ind H (h * x) = ind H x := by
  have h1 : h * x ∈ H ↔ x ∈ H := H.mul_mem_cancel_left hh
  unfold ind
  by_cases hx : x ∈ H
  · rw [ite_eq_left hx, ite_eq_left (h1.2 hx)]
  · rw [ite_eq_right hx, ite_eq_right fun h2 => hx (h1.1 h2)]

theorem Fin0.ind {H : Subgroup G} (hH : (H : Set G).Finite) : Fin0 (ind H) := by
  refine ⟨hH.toFinset, fun x hx => ?_⟩
  have h : x ∉ H := by simpa using hx
  simp [RatioLimit.ind, h]

/-- The number of `i < r` with `t^i x ∈ H`. -/
noncomputable def count (H : Subgroup G) (t : G) (r : ℕ) : G → ℝ :=
  ∑ i ∈ range r, shift (t ^ i)⁻¹ (ind H)

variable {H : Subgroup G} {t : G} {r : ℕ}

theorem Fin0.count (hH : (H : Set G).Finite) (t : G) (r : ℕ) : Fin0 (count H t r) :=
  Fin0.sum _ fun _ _ => (Fin0.ind hH).shift _

theorem ip_ind_pos (hH : (H : Set G).Finite) : 0 < ip (ind H) (ind H) := by
  have h1 : ind H (1 : G) = 1 := by simp [ind, H.one_mem]
  have h2 : ip dirac (ind H) = 1 := by rw [ip_dirac, h1]
  have h3 := ip_sq_le (Fin0.dirac (G := G)) (Fin0.ind hH)
  rw [h2, ip_dirac, dirac_one] at h3
  linarith

theorem ip_count_ge (hH : (H : Set G).Finite) (t : G) (r : ℕ) :
    r * ip (ind H) (ind H) ≤ ip (count H t r) (count H t r) := by
  have h1 : (r : ℝ) * ip (ind H) (ind H) =
      ∑ i ∈ range r, ip (shift (t ^ i)⁻¹ (ind H)) (shift (t ^ i)⁻¹ (ind H)) := by
    simp [ip_shift_shift]
  have hF : ∀ i ∈ range r, Fin0 (shift (t ^ i)⁻¹ (ind H)) := fun i _ => (Fin0.ind hH).shift _
  rw [h1, count, ip_sum_left _ hF]
  refine sum_le_sum fun i hi => ?_
  rw [ip_comm _ (∑ i ∈ range r, shift (t ^ i)⁻¹ (ind H)), ip_sum_left _ hF]
  refine single_le_sum (f := fun j => ip (shift (t ^ j)⁻¹ (ind H)) (shift (t ^ i)⁻¹ (ind H)))
    (fun j _ => ?_) hi
  exact tsum_nonneg fun x => mul_nonneg (ind_nonneg H _) (ind_nonneg H _)

/-- A step whose conjugates lie in `H` does not move the counting function. -/
theorem shift_count_of_conj {a : G} (ha : ∀ i < r, t ^ i * a * (t ^ i)⁻¹ ∈ H) :
    shift a (count H t r) = count H t r := by
  funext x
  simp only [shift, count, Finset.sum_apply, inv_inv]
  refine sum_congr rfl fun i hi => ?_
  have h := H.inv_mem (ha i (mem_range.1 hi))
  have h2 : t ^ i * (a⁻¹ * x) = (t ^ i * a * (t ^ i)⁻¹)⁻¹ * (t ^ i * x) := by
    simp [mul_assoc]
  rw [h2, ind_mul_left H h]

theorem shift_count_sub (H : Subgroup G) (t : G) (r : ℕ) :
    shift t (count H t (r + 1)) - count H t (r + 1) =
      shift t (ind H) - shift (t ^ r)⁻¹ (ind H) := by
  have h1 : shift t (count H t (r + 1)) = shift t (ind H) + count H t r := by
    funext x
    simp only [shift, count, Finset.sum_apply, inv_inv, Pi.add_apply]
    rw [sum_range_succ', add_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun i _ => ?_
      congr 1
      rw [pow_succ, mul_assoc, mul_inv_cancel_left]
  have h2 : count H t (r + 1) = count H t r + shift (t ^ r)⁻¹ (ind H) := by
    unfold count; rw [sum_range_succ]
  rw [h1, h2]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem displacement_count (hH : (H : Set G).Finite) (t : G) (r : ℕ) :
    ip (shift t (count H t (r + 1)) - count H t (r + 1))
      (shift t (count H t (r + 1)) - count H t (r + 1)) ≤ 4 * ip (ind H) (ind H) := by
  have h1 := (Fin0.ind hH).shift t
  have h2 := (Fin0.ind hH).shift (t ^ r)⁻¹
  rw [shift_count_sub, ip_sub_self h1 h2, ip_shift_shift, ip_shift_shift]
  have h3 : 0 ≤ ip (shift t (ind H)) (shift (t ^ r)⁻¹ (ind H)) :=
    tsum_nonneg fun x => mul_nonneg (ind_nonneg H _) (ind_nonneg H _)
  linarith [ip_ind_pos hH]

/-- The displacement by `h⁻¹` is the displacement by `h`. -/
theorem displacement_inv {f : G → ℝ} (hf : Fin0 f) (h : G) :
    ip (shift h⁻¹ f - f) (shift h⁻¹ f - f) = ip (shift h f - f) (shift h f - f) := by
  rw [ip_sub_self (hf.shift _) hf, ip_sub_self (hf.shift _) hf, ip_shift_shift, ip_shift_shift,
    ip_shift_left, inv_inv, ip_comm f (shift h f)]

/-- If for each `r` there is a finite subgroup as above, then the return probabilities decay more slowly
than any exponential. -/
theorem Law.Symm.le_prob_of_finite {L : Law G} (hL : L.Symm) (t : G)
    (h : ∀ r : ℕ, ∃ H : Subgroup G, (H : Set G).Finite ∧ ∀ s, L.g s = t ∨ L.g s = t⁻¹ ∨
      ∀ i < r, t ^ i * L.g s * (t ^ i)⁻¹ ∈ H)
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, C * q ^ 2 ^ (k + 1) ≤ L.prob (2 ^ (k + 1)) 1 := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / (1 - q))
  have hq : 0 < 1 - q := by linarith
  obtain ⟨H, hH, hs⟩ := h (r + 1)
  have hpos := ip_ind_pos hH
  have hf := Fin0.count hH t (r + 1)
  have hge := ip_count_ge hH t (r + 1)
  have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hfpos : 0 < ip (count H t (r + 1)) (count H t (r + 1)) :=
    lt_of_lt_of_le (mul_pos hr1 hpos) hge
  refine hL.le_prob h0 hf hfpos ?_
  have h2 : ∀ s, ip (shift (L.g s) (count H t (r + 1)) - count H t (r + 1))
      (shift (L.g s) (count H t (r + 1)) - count H t (r + 1)) ≤ 4 * ip (ind H) (ind H) := by
    intro s
    rcases hs s with h | h | h
    · rw [h]; exact displacement_count hH t r
    · rw [h, displacement_inv hf]; exact displacement_count hH t r
    · rw [shift_count_of_conj h, sub_self]
      have h5 : ip (0 : G → ℝ) 0 = 0 := by simp [ip]
      rw [h5]; linarith
  have h3 := L.sum_displacement hf
  have h4 : 2 * (ip (count H t (r + 1)) (count H t (r + 1)) -
      ip (L.T (count H t (r + 1))) (count H t (r + 1))) ≤ 4 * ip (ind H) (ind H) := by
    rw [← h3]
    calc _ ≤ ∑ s, L.w s * (4 * ip (ind H) (ind H)) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h2 s) (L.w_pos s).le
      _ = _ := by rw [← sum_mul, L.w_sum, one_mul]
  have h5 : 2 < (1 - q) * ((r + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hq] at hr
    push_cast; nlinarith
  have h6 : 2 * ip (ind H) (ind H) ≤ (1 - q) * ip (count H t (r + 1)) (count H t (r + 1)) := by
    calc 2 * ip (ind H) (ind H) ≤ (1 - q) * ((r + 1 : ℕ) : ℝ) * ip (ind H) (ind H) :=
          mul_le_mul_of_nonneg_right h5.le hpos.le
      _ = (1 - q) * (((r + 1 : ℕ) : ℝ) * ip (ind H) (ind H)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hge hq.le
  linarith

end RatioLimit
