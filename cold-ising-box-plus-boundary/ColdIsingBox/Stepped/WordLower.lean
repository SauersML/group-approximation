/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Allowed
public import ColdIsingBox.Stepped.Weight

/-!
# The words of a field carry the weight of its special group (P7 L13)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col} {r rm N₀ ρ₀ ℓ E D₀ : ℕ}
  {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ} {S : Finset (Finset (Cell 2))}

/-- Every large load of a block is among its large cells. -/
theorem mem_large_block (room : 7 ≤ r) (load : 27 ≤ N₀) (B : Block r N₀ s) {u : Cell 2}
    (h : N₀ < Groups.plaqs B.b u) :
    u ∈ B.large := by
  have window : ((r : ℤ) - 3) < tm s u ∧ tm s u < B.n - r + 3 := by
    by_contra c
    have few : Groups.plaqs B.b u ≤ 27 := by
      refine straight_plaqs_le B.good.near fun t t1 t2 ↦ ?_
      by_cases a : t < r
      · by_cases z : t < 0
        · exact B.straight t (Or.inl z)
        · exact B.clear_start.straight t (by omega) (by omega)
      · by_cases z : (B.n : ℤ) ≤ t
        · exact B.straight t (Or.inr z)
        · exact B.clear_end.straight t (by omega) (by omega)
    omega
  have ne : Groups.plaqs B.b u ≠ 0 := by omega
  unfold Groups.plaqs at ne
  obtain ⟨q, -, qb, near⟩ := Set.nonempty_of_ncard_ne_zero ne
  have t := ptime_near (s := s) near
  unfold Block.large
  rw [mem_filter, mem_biUnion]
  refine ⟨⟨q.under, mem_winP.2 ⟨qb, by omega, by omega⟩, mem_pcells.2 near⟩,
    h, by omega, by omega⟩

/-- **L4** for the symmetric `Θ♭` of a field. -/
theorem abs_thMean_le (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ : Finset (Site 2)) (H L M : ℕ) (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col),
      Good s σ a → ∀ (rm N₀ : ℕ), Nat.sqrt N₀ + 1 ≤ rm → ∀ R : Finset (Cell 2),
        |thMean Q₀ H L M β a R| ≤ Real.exp (-(c / 2) * R.card) * nR rm N₀ a R := by
  obtain ⟨β₀, h⟩ := abs_thRaw_le hc
  refine ⟨β₀, fun β hβ Q₀ H L M s σ a good rm N₀ hr R ↦ ?_⟩
  have one := h β hβ Q₀ H L M s σ a good rm N₀ hr R
  have two := h β hβ Q₀ H L M s _ _ (good_mir good) rm N₀ hr (R.image mirrorCell)
  have n : nR rm N₀ (mir.map a) (R.image mirrorCell) = nR rm N₀ a R :=
    nR_map mir rm N₀ a R
  rw [n, card_mirrorSet] at two
  unfold thMean
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ((add_le_add one two).trans (le_of_eq ?_))
  ring

theorem one_add_qF (R : Finset (Cell 2)) :
    1 + qF Q₀ H L M rm N₀ β c a R =
      Real.exp (thMean Q₀ H L M β a R + Real.exp (-(c / 2) * R.card) * nR rm N₀ a R) := by
  unfold qF
  ring

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- **The lower bound of L13.**  The words of the field `a` with short and small blocks carry at
least the base weight times the weight `exp (∑ Θ♭ + x_R)` of the decorations, up to a loss which
is exponentially small in the window. -/
theorem exists_words_ge {X : ℕ} (hN : 108 ≤ N₀) (hc : 20 ≤ c) (wide : 2 * rm + 8 ≤ r)
    (hj : Front r N₀ s j y σ a) (hk : Front r N₀ s k z σ' a) (le : j + ℓ ≤ k)
    (straight : cutL s k z a = a)
    (hS : ∀ R ∈ S, FootLinked R ∧ R.Nonempty ∧ R.card ≤ N₀ ∧
      ∀ w ∈ R, j + r < tm s w ∧ tm s w < k - r)
    (hn : ∀ R ∈ S, 0 < nR rm N₀ a R)
    (theta : ∀ R ∈ S, |thMean Q₀ H L M β a R| ≤
      Real.exp (-(c / 2) * R.card) * nR rm N₀ a R)
    (window : ∀ t, wexc s a t ℓ ≤ E) (hD₀ : D₀ = r + 2 * N₀ + 2 * rm + 4)
    (hX : X = (2 * D₀ + 1) * (3 * E) + (2 * D₀ + 10) * (72 * E))
    (reach : D₀ + 8 * E + 4 ≤ ℓ) (len : 2 * (X + 1) ≤ ℓ) (seven : 7 ≤ ℓ)
    (cold : 48 * Real.exp (8 * D₀) * Real.exp (-(c / 4)) * (2 * rm + 5) ^ 2 + 1 ≤
      c / (8 * (2 * r + 1)))
    (eb : ∀ D l, IsCut r N₀ s j k y z a D l → ∀ p ∈ l, p.1.n ≤ ℓ → ∀ R : Finset (Cell 2),
      FootLinked R → R.card ≤ N₀ → Envs Q₀ H L M p.1.b R)
    (ea : ∀ R ∈ S, Envs Q₀ H L M a R) :
    ∃ G ⊆ S.powerset,
      ∃ word : Finset (Finset (Cell 2)) → List (Block r N₀ s × Finset (Finset (Cell 2))),
        (∀ D ∈ G, IsCut r N₀ s j k y z a D (word D) ∧ ∀ p ∈ word D, p.1.n ≤ ℓ ∧
          p.1.exc ≤ E ∧ ((∑ R ∈ p.2, R.card : ℕ) : ℝ) ≤ ℓ / (2 * (2 * r + 1)) +
            N₀ * (Real.exp (5 * N₀) * (2 * (2 * rm + 5) ^ 2 *
              (2 * (3 * E + X * (4 * N₀ + 4 * rm + 7))) + 98 * (72 * E)))) ∧
        Set.InjOn word G ∧
        baseField rm ρ₀ N₀ β c s j k a * ((1 - (k - j : ℤ) * Real.exp (-ℓ)) *
            Real.exp (∑ R ∈ S, (thMean Q₀ H L M β a R +
              Real.exp (-(c / 2) * R.card) * nR rm N₀ a R))) ≤
          ∑ D ∈ G, ((word D).map fun p ↦ p.1.wt p.2 Q₀ H L M rm ρ₀ β c).prod := by
  have weight : ∀ R ∈ S, 0 ≤ qF Q₀ H L M rm N₀ β c a R ∧
      qF Q₀ H L M rm N₀ β c a R ≤ 2 * (Real.exp (-(c / 2) * R.card) * nR rm N₀ a R) *
        Real.exp (2 * (Real.exp (-(c / 2) * R.card) * nR rm N₀ a R)) :=
    fun R hR ↦ exp_weight_le (theta R hR)
  obtain ⟨G, sub, mass, cuts⟩ := exists_allowed_cuts room load big (c := c) (rm := rm)
    (q := qF Q₀ H L M rm N₀ β c a) hN hc hj hk le hS hn (fun R hR ↦ (weight R hR).1)
    (fun R hR ↦ (weight R hR).2) window hD₀ hX reach len seven cold
  choose! word cut using cuts
  refine ⟨G, sub, word, cut, ?_, ?_⟩
  · intro D hD D' hD' e
    have one := (cut D hD).1.deco
    have two := (cut D' hD').1.deco
    rw [← one, ← two, e]
  have prod : ∏ R ∈ S, (1 + qF Q₀ H L M rm N₀ β c a R) =
      Real.exp (∑ R ∈ S, (thMean Q₀ H L M β a R +
        Real.exp (-(c / 2) * R.card) * nR rm N₀ a R)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun R _ ↦ one_add_qF R
  rw [prod] at mass
  have each : ∀ D ∈ G, ((word D).map fun p ↦ p.1.wt p.2 Q₀ H L M rm ρ₀ β c).prod =
      baseField rm ρ₀ N₀ β c s j k a * ∏ R ∈ D, qF Q₀ H L M rm N₀ β c a R := by
    intro D hD
    obtain ⟨c1, c2⟩ := cut D hD
    have DS := mem_powerset.1 (sub hD)
    have main := prod_wt_of_cut (rm := rm) (ρ₀ := ρ₀) (Q₀ := Q₀) (H := H) (L := L) (M := M)
      (β := β) (c := c) room load big wide
      (fun B u h _ _ ↦ mem_large_block room load B h) hj c1
      (fun p hp R hR ↦ by
        refine eb D _ c1 p hp (c2 p hp).1 R (c1.linked p hp R hR) ?_
        exact (c1.fine p hp R hR).2.1)
      (fun R hR ↦ by
        rw [straight]
        exact ea R (DS hR))
    rw [straight] at main
    exact main
  rw [sum_congr rfl each, ← mul_sum]
  exact mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le

end ColdIsing.Stepped
