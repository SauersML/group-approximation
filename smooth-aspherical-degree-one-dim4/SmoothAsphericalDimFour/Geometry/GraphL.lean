/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Graph
public import SmoothAsphericalDimFour.Geometry.Lsharp

/-!
# `lem:graph` for the planes of the squared lattice

Over a point `a` of `L_#` (a combination of points of simplices with a common vertex `v`) there is
exactly one point `(a, z)` near the direction of `omega v a` where the sum of the `τ u` is `1` and
`h = 0` (`exists_unique_over`).
-/

@[expose] public section

open Set
open scoped BigOperators Real

noncomputable section

namespace SmoothAsphericalDimFour.Planes

open SmoothAsphericalDimFour.Geometry

/-- A number with `|im| ≤ C re` has an argument of at most `2 C`. -/
theorem abs_arg_le_of_abs_im_le {z : ℂ} {C : ℝ} (hC : 0 ≤ C) (hre : 0 ≤ z.re)
    (him : |z.im| ≤ C * z.re) : |z.arg| ≤ 2 * C := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.arg_zero, abs_zero]
    positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : |z.arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hre
  have h2 : 2 / π * |z.arg| ≤ Real.sin |z.arg| := Real.mul_le_sin (abs_nonneg _) h1
  have h3 : Real.sin |z.arg| ≤ |Real.sin z.arg| := by
    rcases abs_cases z.arg with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]
      exact le_abs_self _
    · rw [e, Real.sin_neg]
      exact neg_le_abs _
  have h4 : |Real.sin z.arg| ≤ C := by
    rw [Complex.sin_arg, abs_div, abs_norm, div_le_iff₀ hn]
    exact him.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hC)
  have h5 : 2 / π * |z.arg| ≤ C := h2.trans (h3.trans h4)
  have h6 : 2 * |z.arg| ≤ C * π := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h5
    exact h5
  have h7 := mul_le_mul_of_nonneg_left Real.pi_le_four hC
  linarith

/-- The point over `a` with polar coordinates `(m, θ)` around `omega v a`. -/
def overPt (κ η : ℝ) (v : Fin 4 → ℤ) (a : Fin 4 → ℝ) (p : ℝ × ℝ) : (Fin 4 → ℝ) × ℂ :=
  (a, omega κ η v a - ⟨∑ l, a l ^ 2, G η a⟩ - (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I))

theorem w_overPt (κ η : ℝ) (u v : Fin 4 → ℤ) (a : Fin 4 → ℝ) (p : ℝ × ℝ) :
    w κ η u (overPt κ η v a p)
      = -(delta κ η u v a + (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)) := by
  simp only [w, overPt, delta]
  ring

/-- **Exactly one point of `W` over a point of `L_#`.** -/
theorem exists_unique_over {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 < μ) (X : Finset (Fin 4 → ℤ))
    (hX : ∀ n ∈ X, IsVertex n) :
    ∃ θ₁ η₀ : ℝ, 0 < θ₁ ∧ 0 < η₀ ∧ θ₁ ≤ 1 / 20 ∧ ∀ η : ℝ, |η| ≤ η₀ →
      ∀ (ι : Type) (s : Finset ι) (c : ι → ℝ) (a : ι → Fin 4 → ℝ) (S : ι → Finset (Fin 4 → ℤ)),
        (∀ i ∈ s, 0 ≤ c i) → ∑ i ∈ s, c i = 1 → (∀ i ∈ s, IsPointOf κ η μ (S i) (a i)) →
          ∀ v ∈ X, (∀ i ∈ s, v ∈ S i) → ∀ r : ℝ, 0 < r →
            ∃! p : ℝ × ℝ, |p.1| ≤ θ₁ ∧ 0 ≤ p.2 ∧
              ∑ u : X, 2 * bump r (Complex.normSq (w κ η u.1
                (overPt κ η v (∑ i ∈ s, c i • a i) p))) = 1 ∧
              ∑ u : X, chi r (-w κ η u.1 (overPt κ η v (∑ i ∈ s, c i • a i) p))
                * (-w κ η u.1 (overPt κ η v (∑ i ∈ s, c i • a i) p)).arg = 0 := by
  obtain ⟨θ₁, κ', hθ, hκ', -, hθ20, H⟩ := exists_unique_graph X.card
  have hμ' : 0 < 1 + 2 / μ := by positivity
  set η₀ : ℝ := κ' / (32 * (1 + 2 / μ)) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  refine ⟨θ₁, η₀, hθ, hη₀0, hθ20, fun η hη ι s c a S hc0 hc ha v hv hvS r hr => ?_⟩
  set b := ∑ i ∈ s, c i • a i with hb
  have hδ0 : delta κ η v v b = 0 := sub_self _
  have hδ : ∀ u : X, delta κ η u.1 v b = 0 ∨ |(delta κ η u.1 v b).arg| ≤ κ' := by
    intro u
    right
    obtain ⟨h1, -, -, h4⟩ := delta_subdivision hκ hμ s c a S hc0 hc ha hvS u.1 (hX _ u.2)
    rw [← hb] at h1 h4
    have hC : 0 ≤ 16 * |η| * (1 + 2 / μ) := by positivity
    refine (abs_arg_le_of_abs_im_le hC h1 h4).trans ?_
    have h5 := mul_le_mul_of_nonneg_right hη (show 0 ≤ 32 * (1 + 2 / μ) by positivity)
    have h6 : η₀ * (32 * (1 + 2 / μ)) = κ' := by
      rw [hη₀]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  have hcard : Fintype.card X ≤ X.card := (Fintype.card_coe X).le
  obtain ⟨h1, -⟩ := H X hcard (fun u => delta κ η u.1 v b) ⟨v, hv⟩ hδ0 hδ r hr
  have e1 : ∀ p : ℝ × ℝ, ∑ u : X, 2 * bump r (Complex.normSq (w κ η u.1 (overPt κ η v b p)))
      = gsum r (fun u : X => delta κ η u.1 v b) p := fun p => by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [w_overPt, Complex.normSq_neg]
    rfl
  have e2 : ∀ p : ℝ × ℝ, ∑ u : X, chi r (-w κ η u.1 (overPt κ η v b p))
      * (-w κ η u.1 (overPt κ η v b p)).arg = gang r (fun u : X => delta κ η u.1 v b) p := fun p => by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [w_overPt, neg_neg]
    rfl
  simpa only [e1, e2] using h1

end SmoothAsphericalDimFour.Planes
