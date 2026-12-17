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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set

/-!
# Small return probabilities

If the steps of a walk generate two elements `a`, `b` that play ping-pong on the group itself
(`a` maps the complement of a set `X` into `X`, and `b`, `b⁻¹` map `X` to disjoint sets outside `X`),
then the return probabilities decay exponentially.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

variable {G : Type*} [Group G]

/-- The displacement of functions by `h` is controlled by the energy of the walk. -/
def Controlled (L : Law G) (h : G) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ f, Fin0 f →
    ip (shift h f - f) (shift h f - f) ≤ K * (ip f f - ip (L.T f) f)

namespace Controlled

variable {L : Law G} {a b : G}

theorem step (L : Law G) (s : L.ι) : Controlled L (L.g s) :=
  ⟨2 / L.w s, div_pos two_pos (L.w_pos s), fun _ hf => L.displacement_le hf s⟩

theorem inv (ha : Controlled L a) : Controlled L a⁻¹ := by
  obtain ⟨K, hK, h⟩ := ha
  refine ⟨K, hK, fun f hf => ?_⟩
  have h1 : shift a⁻¹ f - f = -shift a⁻¹ (shift a f - f) := by
    rw [shift_sub, shift_shift, inv_mul_cancel, shift_one, neg_sub]
  rw [h1, ip_neg_self, ip_shift_shift]
  exact h f hf

theorem mul (ha : Controlled L a) (hb : Controlled L b) : Controlled L (a * b) := by
  obtain ⟨K, hK, h⟩ := ha
  obtain ⟨K', hK', h'⟩ := hb
  refine ⟨2 * K' + 2 * K, by positivity, fun f hf => ?_⟩
  have h1 : shift (a * b) f - f = shift a (shift b f - f) + (shift a f - f) := by
    rw [shift_sub, shift_shift]; abel
  rw [h1]
  have h2 := ip_add_self_le (((hf.shift b).sub hf).shift a) ((hf.shift a).sub hf)
  rw [ip_shift_shift] at h2
  linarith [h f hf, h' f hf]

theorem one (L : Law G) : Controlled L 1 := by
  refine ⟨1, one_pos, fun f hf => ?_⟩
  have h0 : ip (0 : G → ℝ) 0 = 0 := by simp [ip]
  have h1 := L.sum_displacement hf
  have h2 : 0 ≤ ∑ s, L.w s * ip (shift (L.g s) f - f) (shift (L.g s) f - f) :=
    sum_nonneg fun s _ => mul_nonneg (L.w_pos s).le (ip_self_nonneg _)
  rw [shift_one, sub_self, h0]
  linarith

theorem pow (ha : Controlled L a) (n : ℕ) : Controlled L (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one L
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end Controlled

/-- The weighted mass of a function moves little under a small displacement. -/
theorem mass_le {f φ : G → ℝ} (hf : Fin0 f) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) (h : G) :
    ∑' x, φ x * f x ^ 2 ≤ 6 / 5 * ∑' x, φ (h⁻¹ * x) * f x ^ 2 +
      6 * ip (shift h⁻¹ f - f) (shift h⁻¹ f - f) := by
  have h2 : ∑' x, φ (h⁻¹ * x) * f x ^ 2 = ∑' x, φ x * shift h⁻¹ f x ^ 2 := by
    rw [← (Equiv.mulLeft h).tsum_eq fun x => φ (h⁻¹ * x) * f x ^ 2]
    exact tsum_congr fun x => by simp [shift]
  have hs := hf.shift h⁻¹
  have hd := (hs.sub hf).summable (shift h⁻¹ f - f)
  rw [h2, ip, ← tsum_mul_left, ← tsum_mul_left,
    ← ((hs.summable' φ).mul_left _).tsum_add (hd.mul_left _)]
  refine Summable.tsum_le_tsum (fun x => ?_) (hf.summable' φ)
    (((hs.summable' φ).mul_left _).add (hd.mul_left _))
  simp only [Pi.sub_apply]
  have h3 := h0 x
  have h4 := h1 x
  generalize shift h⁻¹ f x = u
  generalize f x = v
  generalize φ x = c at h3 h4
  have h5 : v ^ 2 ≤ 6 / 5 * u ^ 2 + 6 * ((u - v) * (u - v)) := by nlinarith [sq_nonneg (6 * u - 5 * v)]
  have h6 : 0 ≤ (u - v) * (u - v) := mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h5 h3, mul_nonneg (sub_nonneg.2 h4) h6]

/-- Ping-pong gives a gap in the quadratic form. -/
theorem gap_of_pingPong {L : Law G} {a b : G} (ha : Controlled L a) (hb : Controlled L b)
    (X : Set G) (h1 : ∀ x ∉ X, a * x ∈ X) (h2 : ∀ x ∈ X, b * x ∉ X) (h3 : ∀ x ∈ X, b⁻¹ * x ∉ X)
    (h4 : ∀ x ∈ X, ∀ y ∈ X, b * x ≠ b⁻¹ * y) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ f, Fin0 f → ip (L.T f) f ≤ r * ip f f := by
  classical
  obtain ⟨K₁, hK₁, h₁⟩ := ha.inv
  obtain ⟨K₂, hK₂, h₂⟩ := hb
  obtain ⟨K₃, hK₃, h₃⟩ := Controlled.inv ⟨K₂, hK₂, h₂⟩
  set K : ℝ := 100 * (K₁ + K₂ + K₃) + 1 with hK
  have hKpos : 1 < K := by rw [hK]; linarith
  refine ⟨1 - 1 / K, ?_, ?_, fun f hf => ?_⟩
  · rw [sub_nonneg, div_le_one (by linarith)]; exact hKpos.le
  · have : 0 < 1 / K := by positivity
    linarith
  let χ : G → ℝ := fun x => if x ∈ X then 1 else 0
  let χ' : G → ℝ := fun x => if x ∈ X then 0 else 1
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχ0' : ∀ x, 0 ≤ χ' x := fun x => by simp only [χ']; split_ifs <;> norm_num
  have hχ1' : ∀ x, χ' x ≤ 1 := fun x => by simp only [χ']; split_ifs <;> norm_num
  have hs := fun φ : G → ℝ => hf.summable' φ
  have e1 := mass_le hf hχ0' hχ1' a
  have e2 := mass_le hf hχ0 hχ1 b
  have e3 := mass_le hf hχ0 hχ1 b⁻¹
  rw [inv_inv] at e3
  have e4 : ∑' x, χ' (a⁻¹ * x) * f x ^ 2 ≤ ∑' x, χ x * f x ^ 2 := by
    refine Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (hs fun x => χ' (a⁻¹ * x)) (hs χ)
    by_cases hx : a⁻¹ * x ∈ X
    · simpa [χ', hx] using hχ0 x
    · have h5 := h1 _ hx
      rw [mul_inv_cancel_left] at h5
      simp [χ, χ', hx, h5]
  have e5 : ∑' x, χ (b⁻¹ * x) * f x ^ 2 + ∑' x, χ (b * x) * f x ^ 2 ≤ ∑' x, χ' x * f x ^ 2 := by
    rw [← (hs fun x => χ (b⁻¹ * x)).tsum_add (hs fun x => χ (b * x))]
    refine Summable.tsum_le_tsum (fun x => ?_)
      ((hs fun x => χ (b⁻¹ * x)).add (hs fun x => χ (b * x))) (hs χ')
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hx : b⁻¹ * x ∈ X
    · have h5 := h2 _ hx
      rw [mul_inv_cancel_left] at h5
      by_cases hy : b * x ∈ X
      · exfalso
        refine h4 _ hx _ hy ?_
        rw [mul_inv_cancel_left, inv_mul_cancel_left]
      · simp [χ, χ', hx, hy, h5]
    · by_cases hy : b * x ∈ X
      · have h5 := h3 _ hy
        rw [inv_mul_cancel_left] at h5
        simp [χ, χ', hx, hy, h5]
      · simpa [χ, hx, hy] using hχ0' x
  have e6 : ∑' x, χ x * f x ^ 2 + ∑' x, χ' x * f x ^ 2 = ip f f := by
    rw [ip_self, ← (hs χ).tsum_add (hs χ')]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ X <;> simp [χ, χ', hx]
  have d1 := h₁ f hf
  have d2 := h₂ f hf
  have d3 := h₃ f hf
  have hE : 0 ≤ ip f f - ip (L.T f) f := by
    have h5 : 0 ≤ K₁ * (ip f f - ip (L.T f) f) := (ip_self_nonneg _).trans d1
    exact nonneg_of_mul_nonneg_right h5 hK₁
  have hN : ip f f ≤ K * (ip f f - ip (L.T f) f) := by
    rw [hK]
    have k1 := mul_nonneg hK₁.le hE
    have k2 := mul_nonneg hK₂.le hE
    have k3 := mul_nonneg hK₃.le hE
    linarith
  have h6 : ip f f / K ≤ ip f f - ip (L.T f) f := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h7 : (1 - 1 / K) * ip f f = ip f f - ip f f / K := by ring
  rw [h7]; linarith

/-- The lazy walk of a symmetric step law decays exponentially if two elements that are controlled by it
play ping-pong. -/
theorem Law.Symm.prob_le_of_pingPong {L : Law G} (hL : L.Symm) {a b : G}
    (ha : Controlled L.lazy a) (hb : Controlled L.lazy b)
    (X : Set G) (h1 : ∀ x ∉ X, a * x ∈ X) (h2 : ∀ x ∈ X, b * x ∉ X) (h3 : ∀ x ∈ X, b⁻¹ * x ∉ X)
    (h4 : ∀ x ∈ X, ∀ y ∈ X, b * x ≠ b⁻¹ * y) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, L.lazy.prob n 1 ≤ ρ ^ n := by
  obtain ⟨r, h0, hr, h⟩ := gap_of_pingPong ha hb X h1 h2 h3 h4
  refine ⟨√r, Real.sqrt_nonneg r, ?_, fun n =>
    hL.lazy.prob_le h0 hr.le (fun f hf => L.lazy_ip_T_T_le hf) h n⟩
  rw [Real.sqrt_lt' one_pos, one_pow]; exact hr

end RatioLimit
