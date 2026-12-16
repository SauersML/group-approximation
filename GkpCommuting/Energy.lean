/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Core
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-!
# Decay of the energy under averaging

`P i` are self-adjoint idempotents on a real inner product space, `gap P = ∑ i, (1 - P i)` and
`mix P = 1 - m⁻¹ • gap P` is their mean. The energy of a vector `f` is `∑ i, ‖f - P i f‖ ^ 2`.

* `pair_nonneg`: the angle inequality for two averages over elements of order `p` with central
  commutator.
* `iterate_bounds`: if along the iterates of `mix P` the energy is bounded by the square of the norm
  of `gap P f` up to a small error, then the energy decays geometrically and the iterates stay close
  to the first vector, at a distance that does not depend on the number of steps.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `S'` is an adjoint of `S`. -/
def Adj (S S' : Module.End ℝ H) : Prop := ∀ f g : H, ⟪S f, g⟫_ℝ = ⟪f, S' g⟫_ℝ

theorem Adj.one : Adj (1 : Module.End ℝ H) 1 := fun _ _ => rfl

theorem Adj.mul {S S' T T' : Module.End ℝ H} (h1 : Adj S S') (h2 : Adj T T') :
    Adj (S * T) (T' * S') :=
  fun f g => (h1 (T f) g).trans (h2 f (S' g))

theorem Adj.sub {S S' T T' : Module.End ℝ H} (h1 : Adj S S') (h2 : Adj T T') :
    Adj (S - T) (S' - T') := fun f g => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h1 f g, h2 f g]

theorem Adj.smul {S S' : Module.End ℝ H} (c : ℝ) (h : Adj S S') : Adj (c • S) (c • S') :=
  fun f g => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      h f g]

/-- A product `S' S` with `S'` adjoint to `S` is nonnegative. -/
theorem Adj.nonneg {S S' : Module.End ℝ H} (h : Adj S S') (f : H) : 0 ≤ ⟪(S' * S) f, f⟫_ℝ := by
  have h1 : ⟪(S' * S) f, f⟫_ℝ = ⟪S f, S f⟫_ℝ := by
    rw [real_inner_comm]
    exact (h f (S f)).symm
  rw [h1]
  exact real_inner_self_nonneg

/-- For a self-adjoint idempotent `S` the vectors `f - S f` and `S f` are orthogonal. -/
theorem Adj.inner_sub {S : Module.End ℝ H} (h : Adj S S) (hS : S * S = S) (f : H) :
    ⟪f - S f, f⟫_ℝ = ‖f - S f‖ ^ 2 := by
  have h1 : S (S f) = S f := LinearMap.congr_fun hS f
  have h2 : ⟪f - S f, S f⟫_ℝ = 0 := by
    rw [← h (f - S f) f, map_sub, h1, sub_self, inner_zero_left]
  have h3 : ⟪f - S f, f - S f⟫_ℝ = ⟪f - S f, f⟫_ℝ - ⟪f - S f, S f⟫_ℝ := inner_sub_right _ _ _
  rw [← real_inner_self_eq_norm_sq, h3, h2, sub_zero]

theorem Adj.pow {S S' : Module.End ℝ H} (h : Adj S S') (r : ℕ) : Adj (S ^ r) (S' ^ r) := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact Adj.one
  | succ r ih => rw [pow_succ, pow_succ']; exact ih.mul h

theorem Adj.sum {ι : Type*} (s : Finset ι) {S S' : ι → Module.End ℝ H}
    (h : ∀ i, Adj (S i) (S' i)) : Adj (∑ i ∈ s, S i) (∑ i ∈ s, S' i) := fun f g => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => h i f g

/-- **The angle inequality.** `X`, `Y`, `Z` are the averages of two elements of order `p` and of
their central commutator, seen as self-adjoint operators. -/
theorem pair_nonneg {X Y Z : Module.End ℝ H} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (aX : Adj X X) (aY : Adj Y Y) (aZ : Adj Z Z)
    (hX : X * X = X) (hY : Y * Y = Y) (hZ : Z * Z = Z)
    (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y) (h1 : Z * (Y * X) = Z * (X * Y))
    (h2 : Y * (X * Y) = Z * (X * Y) + q ^ 2 • Y - q ^ 2 • (Z * Y)) (f : H) :
    0 ≤ 2 * ⟪f - X f, f - Y f⟫_ℝ + q * ⟪f - X f, f⟫_ℝ + q * ⟪f - Y f, f⟫_ℝ := by
  have a1 : Adj (1 - X) (1 - X) := Adj.one.sub aX
  have a2 : Adj (1 - Y) (1 - Y) := Adj.one.sub aY
  have a3 : Adj (1 - Z) (1 - Z) := Adj.one.sub aZ
  have a4 : Adj ((1 + q) • (1 : Module.End ℝ H) - X - Y) ((1 + q) • (1 : Module.End ℝ H) - X - Y) :=
    ((Adj.one.smul (1 + q)).sub aX).sub aY
  have t1 := ((aZ.mul a1).mul a2).nonneg f
  have t2 := (aZ.mul a1).nonneg f
  have t3 := (aZ.mul a2).nonneg f
  have t4 := (a3.mul a4).nonneg f
  have t5 := (a3.mul ((aX.smul q).sub (aX.mul aY))).nonneg f
  have key := congrArg (fun S : Module.End ℝ H => ⟪S f, f⟫_ℝ)
    (pair_identity q hX hY hZ hXZ hYZ h1 h2)
  have e1 : ⟪((1 - X) * (1 - Y) + (1 - Y) * (1 - X) + q • (1 - X) + q • (1 - Y)) f, f⟫_ℝ =
      2 * ⟪f - X f, f - Y f⟫_ℝ + q * ⟪f - X f, f⟫_ℝ + q * ⟪f - Y f, f⟫_ℝ := by
    have e2 : ⟪((1 - X) * (1 - Y)) f, f⟫_ℝ = ⟪f - X f, f - Y f⟫_ℝ := by
      rw [real_inner_comm (f - Y f) (f - X f)]
      exact a1 ((1 - Y) f) f
    have e3 : ⟪((1 - Y) * (1 - X)) f, f⟫_ℝ = ⟪f - X f, f - Y f⟫_ℝ := a2 ((1 - X) f) f
    have e4 : (1 - X) f = f - X f := rfl
    have e5 : (1 - Y) f = f - Y f := rfl
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, e2, e3, e4, e5]
    ring
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left]
    at key t1 t2 t3 t4 t5
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left]
    at e1
  rw [e1] at key
  simp only [mul_assoc] at key t1 t2 t3 t4 t5
  have n0 : 0 < (1 + q) * q := by positivity
  have n1 : 0 ≤ 2 * q * (1 + q) := by positivity
  have n2 : 0 ≤ q ^ 2 * (1 + q) := by positivity
  have n3 : 0 ≤ 2 * q := by positivity
  have n4 : 0 ≤ 1 - q := by linarith
  have s1 := mul_nonneg n1 t1
  have s2 := mul_nonneg n2 t2
  have s3 := mul_nonneg n2 t3
  have s4 := mul_nonneg n3 t4
  have s5 := mul_nonneg n4 t5
  refine nonneg_of_mul_nonneg_right (a := (1 + q) * q) ?_ n0
  linarith

/-! ### Averages of several projections -/

section Several

variable {m : ℕ} (P : Fin m → Module.End ℝ H)

/-- The sum of the complementary projections. -/
def gap : Module.End ℝ H := ∑ i, (1 - P i)

/-- The mean of the projections. -/
noncomputable def mix : Module.End ℝ H := 1 - (m : ℝ)⁻¹ • gap P

/-- The energy of a vector. -/
def energy (f : H) : ℝ := ∑ i, ‖f - P i f‖ ^ 2

theorem gap_apply (f : H) : gap P f = ∑ i, (f - P i f) := by
  rw [gap, LinearMap.sum_apply]
  rfl

theorem mix_apply (f : H) : mix P f = f - (m : ℝ)⁻¹ • gap P f := rfl

theorem energy_nonneg (f : H) : 0 ≤ energy P f := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {P} (hs : ∀ i, Adj (P i) (P i)) (hi : ∀ i, P i * P i = P i)

include hs hi in
theorem inner_sub_proj (i : Fin m) (f : H) : ⟪f - P i f, f⟫_ℝ = ‖f - P i f‖ ^ 2 :=
  (hs i).inner_sub (hi i) f

include hs hi in
theorem norm_sub_proj_le (i : Fin m) (f : H) : ‖f - P i f‖ ≤ ‖f‖ := by
  have h1 := inner_sub_proj hs hi i f
  have h2 := real_inner_le_norm (f - P i f) f
  rw [h1] at h2
  by_contra hcon
  rw [not_le] at hcon
  have h3 : 0 < ‖f - P i f‖ := (norm_nonneg f).trans_lt hcon
  nlinarith

include hs hi in
theorem inner_gap (f : H) : ⟪gap P f, f⟫_ℝ = energy P f := by
  rw [gap_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ => inner_sub_proj hs hi i f

include hs in
theorem adj_gap : Adj (gap P) (gap P) := by
  intro f g
  rw [gap_apply, gap_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (Adj.one.sub (hs i)) f g

include hs in
theorem adj_mix : Adj (mix P) (mix P) := Adj.one.sub ((adj_gap hs).smul _)

include hs hi in
theorem energy_le (f : H) : energy P f ≤ m * ‖f‖ ^ 2 := by
  calc energy P f ≤ ∑ _i : Fin m, ‖f‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_proj_le hs hi i f) 2
    _ = m * ‖f‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem norm_gap_sq_le (f : H) : ‖gap P f‖ ^ 2 ≤ m * energy P f := by
  rw [gap_apply]
  calc ‖∑ i, (f - P i f)‖ ^ 2 ≤ (∑ i, ‖f - P i f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ m * energy P f := by
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
          (f := fun i => ‖f - P i f‖)
        rwa [Finset.card_univ, Fintype.card_fin] at h

include hs hi in
/-- One averaging step lowers the energy by a multiple of the square of the norm of `gap P f`. -/
theorem energy_mix_le (hm : 0 < m) (f : H) :
    energy P (mix P f) ≤ energy P f - (m : ℝ)⁻¹ * ‖gap P f‖ ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := energy_le hs hi (gap P f)
  have h2 : ⟪gap P (gap P f), f⟫_ℝ = ‖gap P f‖ ^ 2 := by
    rw [adj_gap hs (gap P f) f, real_inner_self_eq_norm_sq]
  have h3 : ⟪gap P f, gap P f⟫_ℝ = ‖gap P f‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [← inner_gap hs hi] at h1
  rw [← inner_gap hs hi, ← inner_gap hs hi, mix_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, h2, h3]
  have h4 : (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ⟪gap P (gap P f), gap P f⟫_ℝ) ≤
      (m : ℝ)⁻¹ * ‖gap P f‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm'.le)
    calc (m : ℝ)⁻¹ * ⟪gap P (gap P f), gap P f⟫_ℝ ≤ (m : ℝ)⁻¹ * (m * ‖gap P f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm'.le)
      _ = ‖gap P f‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul]
  linarith

include hs hi in
/-- **Decay of the energy.** -/
theorem iterate_bounds (hm : 0 < m) {c e : ℝ} (hc0 : 0 < c) (hcm : c ≤ m) (he : 0 ≤ e) (f : ℕ → H)
    (hf : ∀ k, f (k + 1) = mix P (f k)) (K : ℕ)
    (hgap : ∀ k < K, c * energy P (f k) ≤ ‖gap P (f k)‖ ^ 2 + e) :
    energy P (f K) ≤ (1 - c / m) ^ K * energy P (f 0) + K * e ∧
      ‖f K - f 0‖ ≤ (√(energy P (f 0)) + K * √e) / (1 - √(1 - c / m)) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm' : (0 : ℝ) < m := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - c / m := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one hm']
    exact hcm
  have hθ1 : θ < 1 := by
    rw [hθ]
    have := div_pos hc0 hm'
    linarith
  have hstep : ∀ k < K, energy P (f (k + 1)) ≤ θ * energy P (f k) + e := by
    intro k hk
    have h1 := energy_mix_le hs hi hm (f k)
    have h2 := hgap k hk
    rw [hf k]
    have h3 : (m : ℝ)⁻¹ * (c * energy P (f k)) ≤ (m : ℝ)⁻¹ * (‖gap P (f k)‖ ^ 2 + e) :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hm'.le)
    have h4 : (m : ℝ)⁻¹ * e ≤ e := by
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hm1) he
      rwa [one_mul] at this
    have h5 : θ * energy P (f k) = energy P (f k) - (m : ℝ)⁻¹ * (c * energy P (f k)) := by
      rw [hθ]
      ring
    rw [mul_add] at h3
    linarith
  rw [← hθ]
  constructor
  · have h1 : ∀ k ≤ K, energy P (f k) ≤ θ ^ k * energy P (f 0) + k * e := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h2 := ih (Nat.le_of_succ_le hk)
        have h3 := hstep k hk
        have h4 : θ * energy P (f k) ≤ θ * (θ ^ k * energy P (f 0) + k * e) :=
          mul_le_mul_of_nonneg_left h2 hθ0
        have h5 : θ * (k * e) ≤ k * e := by
          have : 0 ≤ (k : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he
          nlinarith
        rw [pow_succ, Nat.cast_succ]
        nlinarith
    exact h1 K le_rfl
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = √θ := ⟨_, rfl⟩
    have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
    have hρ1 : 0 < 1 - ρ := by
      rw [hρ, sub_pos, Real.sqrt_lt' one_pos, one_pow]
      exact hθ1
    have hsq : ∀ k < K, √(energy P (f (k + 1))) ≤ ρ * √(energy P (f k)) + √e := by
      intro k hk
      have h0 := mul_nonneg hρ0 (Real.sqrt_nonneg (energy P (f k)))
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg h0 (Real.sqrt_nonneg _), (hstep k hk).trans ?_⟩
      have h1 := Real.sq_sqrt (energy_nonneg P (f k))
      have h2 := Real.sq_sqrt he
      have h3 : ρ ^ 2 = θ := by rw [hρ, Real.sq_sqrt hθ0]
      have h4 := mul_nonneg h0 (Real.sqrt_nonneg e)
      have h5 : (ρ * √(energy P (f k)) + √e) ^ 2 = ρ ^ 2 * √(energy P (f k)) ^ 2 +
          2 * (ρ * √(energy P (f k)) * √e) + √e ^ 2 := by ring
      rw [h5, h1, h2, h3]
      linarith
    have hmove : ∀ k, ‖f (k + 1) - f k‖ ≤ √(energy P (f k)) := by
      intro k
      have h1 : f (k + 1) - f k = -((m : ℝ)⁻¹ • gap P (f k)) := by
        rw [hf k, mix_apply]
        abel
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm'.le)]
      refine Real.le_sqrt_of_sq_le ?_
      have h2 := norm_gap_sq_le (P := P) (f k)
      have h3 : ((m : ℝ)⁻¹ * ‖gap P (f k)‖) ^ 2 = (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ‖gap P (f k)‖ ^ 2) := by
        ring
      have h4 : (m : ℝ)⁻¹ * ‖gap P (f k)‖ ^ 2 ≤ energy P (f k) := by
        rw [inv_mul_le_iff₀ hm']
        exact h2
      rw [h3]
      have h5 := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hm1)
        (by positivity : 0 ≤ (m : ℝ)⁻¹ * ‖gap P (f k)‖ ^ 2)
      rw [one_mul] at h5
      exact h5.trans h4
    have hpot : ∀ k ≤ K, (1 - ρ) * ‖f k - f 0‖ + √(energy P (f k)) ≤
        √(energy P (f 0)) + k * √e := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hsq k hk
        have h3 : ‖f (k + 1) - f 0‖ ≤ ‖f (k + 1) - f k‖ + ‖f k - f 0‖ := by
          have := norm_add_le (f (k + 1) - f k) (f k - f 0)
          rwa [sub_add_sub_cancel] at this
        have h4 : (1 - ρ) * ‖f (k + 1) - f 0‖ ≤ (1 - ρ) * (√(energy P (f k)) + ‖f k - f 0‖) :=
          mul_le_mul_of_nonneg_left (h3.trans (add_le_add (hmove k) le_rfl)) hρ1.le
        rw [Nat.cast_succ]
        linarith
    rw [← hρ, le_div_iff₀ hρ1]
    have h1 := hpot K le_rfl
    have h2 := Real.sqrt_nonneg (energy P (f K))
    linarith

end Several

end GkpCommuting
