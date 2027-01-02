/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.DecoLocal

/-!
# `Θ♭` against `Θ` in the box of the field (P7 L10)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {Q₀ Q Q₁ : Finset (Site 2)} {H L M Rm : ℕ}
  {β : ℝ} {R : Finset (Cell 2)}

/-- **`Θ♭` is `Θ` in a translate of the reference box**, over any heights. -/
theorem thRaw_eq_box (good : Good s σ a) {g : Cell 2 → ℤ}
    (env : Env g Q₁ H L M Rm (rest a) (family a)) (room : Room H (Rm + 1))
    (hQ : Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀)
    (ha : HasEnv Q₀ H L M fun x ↦ a (x + pin Q₀ R)) :
    thRaw Q₀ H L M β a R = Thetas g Q₁ H L M β (rest a) (family a) R := by
  obtain ⟨v, hv⟩ : ∃ v, v = pin Q₀ R := ⟨_, rfl⟩
  rw [← hv] at hQ ha
  have e : (fun x ↦ a (x + v)) = (tr (-v)).map a := by
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have im : (R.image fun x ↦ x - v) = R.image fun x ↦ x + -v :=
    image_congr fun x _ ↦ sub_eq_add_neg x (v)
  obtain ⟨g', Rm', env', room', eq⟩ := thAt_eq (β := β) ha (R.image fun x ↦ x - v)
  obtain ⟨cls1, cls2⟩ := family_tr (w := -v) good.near good.few
  rw [← e] at cls1 cls2
  rw [cls1, cls2] at env' eq
  have R1 : Room H (max Rm Rm' + 1) := by
    rcases le_total Rm Rm' with c | c
    · rwa [max_eq_right c]
    · rwa [max_eq_left c]
  have R0 : Room H (max Rm Rm') := by
    rcases le_total Rm Rm' with c | c
    · rw [max_eq_right c]
      exact env'.room
    · rw [max_eq_left c]
      exact env.room
  have one := env.raise (le_max_left Rm Rm') R0
  have two := env'.raise (le_max_right Rm Rm') R0
  rw [← hQ] at two
  have main := thetas_shift (β := β) (-v) (le_refl 2) one two R1 R
  rw [hQ] at main
  unfold thRaw
  rw [← hv, eq, im]
  exact main

/-- **`Θ♭` against `Θ` in the box of the field**: they differ only by what is far from the set. -/
theorem abs_thetas_sub_thRaw_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q Q₁ : Finset (Site 2)) (H L M Rm Rm' r N₀ : ℕ) (s : ℤ) (σ : ℤ → ℤ)
      (a : Cell 2 → Col) (g : Cell 2 → ℤ) (R : Finset (Cell 2)) (d : ℕ),
      Good s σ a → Env g Q H L M Rm (rest a) (family a) → Room H (Rm + 1) →
      Env g Q₁ H L M Rm' (rest a) (family a) → Room H (Rm' + 1) → Q ⊆ Q₁ →
      Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀ →
      HasEnv Q₀ H L M (fun x ↦ a (x + pin Q₀ R)) → Nat.sqrt N₀ + 1 ≤ r → 1 ≤ d →
      (∀ y ∈ R, ∀ z ∉ Q, d ≤ Groups.gap y z) →
      |Thetas g Q H L M β (rest a) (family a) R - thRaw Q₀ H L M β a R| ≤
        Real.exp (-(c / 8) * R.card) * relevance r N₀ (rest a) (family a) R *
          Real.exp (-(β * d / 32)) := by
  obtain ⟨β₀, h⟩ := abs_thetas_two_le hc
  refine ⟨β₀, fun β hβ Q₀ Q Q₁ H L M Rm Rm' r N₀ s σ a g R d good env room env' room' sub hQ
    ha hr hd far ↦ ?_⟩
  rw [thRaw_eq_box good env' room' hQ ha]
  exact h β hβ g Q Q₁ H L M Rm Rm' _ _ env env' sub room room' r N₀ hr R d hd far

end ColdIsing.Stepped
