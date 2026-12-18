/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColdIsingPlusStart.Ising.Flat.T2
public import ColdIsingPlusStart.Ising.PlusStartPower
public import ColdIsingPlusStart.Ising.Torus.Theorem
public import ColdIsingPlusStart.Link

/-!
# Proofs of the theorems in `ColdIsingPlusStart/Challenge.lean`

The definitions are in `Defs.lean`, and in `Link.lean` they are compared with those of the other
files.

* `torus_random_start` is `ColdIsing.Torus.randomStart`, from `Ising/Torus/Theorem.lean`.
* `plus_start` is `ColdIsing.PlusStart.tv_plus_start_pow`, from `Ising/PlusStartPower.lean`.
* `flat_interface` is `ColdIsing.Flat.t2`, from `Ising/Flat/T2.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsingPlusStart

/-- **The torus, started from all plus or all minus.** Let `d ≥ 2`. There are `b₁` and an exponent
`c` such that the following holds for each `b ≥ b₁`, for all large `n` and for each `ε` between
`exp (-a * n)` and `1`, where `a > 0` may depend on `b`. Start the Glauber dynamics on the torus
`(ℤ/n)^d` from all plus or from all minus, with probability `1/2` each. Then at all times
`t ≥ (n / ε) ^ c` its law is within `ε` of the equilibrium in total variation. -/
theorem torus_random_start (d : ℕ) (hd : 2 ≤ d) :
    ∃ b₁ c : ℝ, ∀ b : ℝ, b₁ ≤ b → ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ ε : ℝ, Real.exp (-(a * n)) ≤ ε → ε ≤ 1 → ∀ t : ℝ, ((n : ℝ) / ε) ^ c ≤ t →
        tvDist (fun τ : TorusSite d n → Bool ↦
            (lawAt (torusWeight b) plus t τ + lawAt (torusWeight b) minus t τ) / 2)
          (gibbs (torusWeight b)) ≤ ε := by
  obtain ⟨b₁, c, h⟩ := ColdIsing.Torus.randomStart hd
  refine ⟨b₁, c, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, n₀, h'⟩ := h b hb
  refine ⟨a, ha, n₀, ?_⟩
  intro n hne hn ε hε hε1 t ht
  rw [torusLaw_eq, torusGibbs_eq, tvDist_eq]
  exact h' n hn ε hε hε1 t ht

/-- **The box with plus outside, started from all plus.** Let `d ≥ 2`, and let the temperature be
low: `b` is at least `2 * log (128 * d ^ 2)`. Then for each `K ≥ 0` and all large `L` the Glauber
dynamics in the box of side `L` with plus outside, started from all plus, is within `L ^ (-K)` of
its equilibrium in total variation, at all times from `L ^ (33 * d + 12 * K + 14)` on. The exponent
does not depend on `b`. -/
theorem plus_start (d : ℕ) (hd : 2 ≤ d) (b K : ℝ) (hb : 2 * Real.log (128 * (d : ℝ) ^ 2) ≤ b)
    (hK : 0 ≤ K) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, (L : ℝ) ^ (33 * (d : ℝ) + 12 * K + 14) ≤ t →
      tvDist (lawAt (weight b plus (cube d L)) plus t) (gibbs (weight b plus (cube d L))) ≤
        (L : ℝ) ^ (-K) := by
  obtain ⟨L₀, h⟩ := ColdIsing.PlusStart.tv_plus_start_pow hd hb hK
  refine ⟨L₀, fun L hL t ht ↦ ?_⟩
  have h1 := h L hL t ht
  rw [boxGlauber_eq, boxGibbs_eq, cube_eq] at h1
  exact h1

/-- **A flat interface in dimension three.** There are numbers `C`, `b₀` and `c` such that for each
`b ≥ b₀` and all large `L` the following holds in the box with a square base of side `L` that ends
at two heights with distances `p` and `q` from the level, both between `C * log L` and `2 * L`. With
the flat boundary condition, the variance of a function with values in `[m, M]` is at most
`L ^ (c * b)` times its energy for the Glauber dynamics, plus `L ^ (-60) * (M - m) ^ 2`. -/
theorem flat_interface :
    ∃ C b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ p q : ℕ,
      C * Real.log L ≤ p → C * Real.log L ≤ q → p ≤ 2 * L → q ≤ 2 * L →
        ∀ (f : (tower L p q → Bool) → ℝ) (m M : ℝ), (∀ σ, m ≤ f σ ∧ f σ ≤ M) →
          variance (gibbs (weight b flat (tower L p q))) f ≤
            (L : ℝ) ^ (c * b) * energy (gibbs (weight b flat (tower L p q)))
                (glauber (weight b flat (tower L p q))) f +
              (L : ℝ) ^ (-60 : ℝ) * (M - m) ^ 2 := by
  obtain ⟨C, b₀, c, h⟩ := ColdIsing.Flat.t2
  refine ⟨C, b₀, c, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h'⟩ := h b hb
  refine ⟨L₀, fun L hL p q hp hq hp' hq' f m M hf ↦ ?_⟩
  have h1 := h' L hL p q hp hq hp' hq'
  rw [boxGlauber_eq, boxGibbs_eq, flat_eq] at h1
  revert f
  rw [← tower_eq]
  intro f hf
  exact h1 f m M hf

end ColdIsingPlusStart
