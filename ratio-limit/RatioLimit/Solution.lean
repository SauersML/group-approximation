/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.Main

/-!
# The two compared theorems

The statements are those of `RatioLimit/Challenge.lean`, and the definitions are those of
`RatioLimit/Defs.lean`. The proof is in the other files, in this order: `Walk.lean`, `TwoDoors.lean`,
`FreeProduct.lean` (random walks and free products), `Quad.lean`, `Amenable.lean`, `PingPong.lean`
(large and small return probabilities), `Lamp.lean`, `Family.lean`, `Lattice.lean`, `Bridge.lean`
(the groups), `Door.lean`, `Continuity.lean`, `Swing.lean`, `Main.lean` (one of the two doors is used
seldom, Baire's theorem, and the quotients that swing).
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace RatioLimit

/-- **The quotients of an aperiodic random walk can swing by the factor 2 for ever.** There is a
group with a symmetric, aperiodic random walk with finitely many kinds of steps and with `0 < μ 1`, and
there are an element `x` and a number `a > 0`, such that `P^m_{x,1} / P^m_{1,1}` is less than `a` for
infinitely many `m` and greater than `2 * a` for infinitely many `m`. -/
theorem exists_swinging_quotient :
    ∃ (G : Type) (_ : Group G) (μ : G → ℝ),
      IsStepLaw μ ∧ (∀ g, μ g⁻¹ = μ g) ∧ 0 < μ 1 ∧ IsAperiodic μ ∧
        ∃ (x : G) (a : ℝ), 0 < a ∧
          (∃ᶠ m in atTop, stepProb μ m x 1 / stepProb μ m 1 1 < a) ∧
          (∃ᶠ m in atTop, 2 * a < stepProb μ m x 1 / stepProb μ m 1 1) := by
  obtain ⟨y, hy⟩ := exists_pair
  have hF : (W y).Full := FreeProduct.mix_full _ _ fun i => fac_full (y i)
  have hS : (W y).Symm := FreeProduct.mix_symm _ _ fun i => fac_symm (y i)
  obtain ⟨s, hs⟩ := hF.one
  obtain ⟨x, a, ha, h1, h2⟩ := exists_swings y hF hS hy
  have h3 : ∀ m, stepProb ((W y).prob 1) m x⁻¹ 1 / stepProb ((W y).prob 1) m 1 1 =
      (W y).prob m x / (W y).prob m 1 := fun m => by
    rw [Law.stepProb_eq, Law.stepProb_eq, inv_inv, mul_one, inv_one, one_mul]
  refine ⟨Fp y, inferInstance, (W y).prob 1, hF.isStepLaw, hS.prob_one_inv,
    (W y).prob_one_pos hs 1, hF.isAperiodic, x⁻¹, a, ha, ?_, ?_⟩
  · simp only [h3]
    exact h1
  · simp only [h3]
    exact h2

/-- **Aperiodic random walks need not satisfy SRLP.** There is a group with a symmetric, aperiodic
random walk with finitely many kinds of steps and with `0 < μ 1` that does not have the strong ratio
limit property. -/
theorem exists_not_strongRatioLimitProperty :
    ∃ (G : Type) (_ : Group G) (μ : G → ℝ),
      IsStepLaw μ ∧ (∀ g, μ g⁻¹ = μ g) ∧ 0 < μ 1 ∧ IsAperiodic μ ∧
        ¬ StrongRatioLimitProperty μ := by
  obtain ⟨G, _, μ, h₁, h₂, h₃, h₄, x, a, ha, h₅, h₆⟩ := exists_swinging_quotient
  refine ⟨G, inferInstance, μ, h₁, h₂, h₃, h₄, fun h => ?_⟩
  obtain ⟨L, hL⟩ := h x 1 1
  have h₇ : L ≤ a := le_of_tendsto_of_frequently hL (h₅.mono fun _ h => h.le)
  have h₈ : L ∈ Set.Ici (2 * a) :=
    isClosed_Ici.mem_of_frequently_of_tendsto (h₆.mono fun _ h => Set.mem_Ici.2 h.le) hL
  linarith [Set.mem_Ici.1 h₈]

/-- The answer to the question in the form in which it was asked. -/
theorem not_forall_aperiodic_strongRatioLimitProperty :
    ¬ ∀ (G : Type) [Group G] (μ : G → ℝ),
      IsStepLaw μ → IsAperiodic μ → StrongRatioLimitProperty μ := by
  intro h
  obtain ⟨G, _, μ, h₁, -, -, h₂, h₃⟩ := exists_not_strongRatioLimitProperty
  exact h₃ (h G μ h₁ h₂)

end RatioLimit
