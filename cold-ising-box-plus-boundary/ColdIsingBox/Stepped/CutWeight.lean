/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.WordCut
public import ColdIsingBox.Stepped.WordRef
public import ColdIsingBox.Stepped.Window

/-!
# The weight of the word of a decorated field (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ rm ρ₀ : ℕ}
  {D : Finset (Finset (Cell 2))} {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ}
  {l : List (Block r N₀ s × Finset (Finset (Cell 2)))}

/-- The part of the reference weight which does not see the decorations. -/
noncomputable def baseField (rm ρ₀ N₀ : ℕ) (β c : ℝ) (s j k : ℤ) (a : Cell 2 → Col) : ℝ :=
  Real.exp (-(β * ∑ t ∈ Ico j k, texc s a t) - (∑ t ∈ Ico j k, xT rm ρ₀ N₀ c s a t) +
    psiV c rm ρ₀ * (k - j : ℤ))

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- **The weight of the word of a decorated field** is the base weight of the field times the
weights of the decorations. -/
theorem prod_wt_of_cut (wide : 2 * rm + 8 ≤ r)
    (large : ∀ (B : Block r N₀ s) (u : Cell 2), N₀ < Groups.plaqs B.b u →
      0 ≤ tm s u → tm s u < B.n → u ∈ B.large)
    (hj : Front r N₀ s j y σ a) (cut : IsCut r N₀ s j k y z a D l)
    (eb : ∀ p ∈ l, ∀ R ∈ p.2, Envs Q₀ H L M p.1.b R)
    (ea : ∀ R ∈ D, Envs Q₀ H L M (cutL s k z a) R) :
    (l.map fun p ↦ p.1.wt p.2 Q₀ H L M rm ρ₀ β c).prod =
      baseField rm ρ₀ N₀ β c s j k (cutL s k z a) *
        ∏ R ∈ D, qF Q₀ H L M rm N₀ β c (cutL s k z a) R := by
  obtain ⟨τ, f⟩ := front_cutL hj room load big
  have ea' : ∀ R ∈ wordSet j y l,
      Envs Q₀ H L M (chain j y (cutL s j y a) (l.map Prod.fst)) R := by
    rw [cut.deco, cut.field]
    exact ea
  have deco := prod_wordSet (β := β) (c := c) room load big wide id l j y τ _ f cut.fine eb ea'
  rw [cut.deco, cut.field] at deco
  have exc := sum_texc_chain room load big (l.map Prod.fst) j y τ _ f
  have xs := sum_xT_chain (rm := rm) (ρ₀ := ρ₀) (c := c) room load big large
    (l.map Prod.fst) j y τ _ f
  have e : j + chainTime (l.map Prod.fst) = k := by
    rw [cut.time]
    ring
  rw [cut.field, e] at exc xs
  have time : chainTime (l.map Prod.fst) = k - j := cut.time
  rw [prod_wt]
  unfold baseField
  rw [exc, xs, time]
  exact congrArg₂ _ rfl deco.symm

end ColdIsing.Stepped
