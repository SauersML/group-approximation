/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ChainDeco
public import ColdIsingBox.Stepped.LargeDeco
public import ColdIsingBox.Stepped.Signs

/-!
# The reference weight of a word (P7 L12 and L13)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)

variable {s : ℤ} {r N₀ rm ρ₀ : ℕ} {Q₀ : Finset (Site 2)} {H L M : ℕ} {β c : ℝ}

/-- The part of the weight of a block which does not see the decorations. -/
noncomputable def Block.base (B : Block r N₀ s) (rm ρ₀ : ℕ) (β c : ℝ) : ℝ :=
  Real.exp (-(β * B.exc) - B.xB rm ρ₀ c + psiV c rm ρ₀ * B.n)

theorem Block.wt_eq_base (B : Block r N₀ s) (D : Finset (Finset (Cell 2))) :
    B.wt D Q₀ H L M rm ρ₀ β c = B.base rm ρ₀ β c * ∏ R ∈ D, B.qR Q₀ H L M rm β c R := rfl

/-- The product of the base weights of a word. -/
theorem prod_base (l : List (Block r N₀ s × Finset (Finset (Cell 2)))) :
    (l.map fun p ↦ p.1.base rm ρ₀ β c).prod =
      Real.exp (-(β * chainExc (l.map Prod.fst)) - chainX rm ρ₀ c (l.map Prod.fst) +
        psiV c rm ρ₀ * chainTime (l.map Prod.fst)) := by
  induction l with
  | nil => simp [chainExc, chainX, chainTime]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, chainExc_cons, chainTime_cons]
    have x : chainX rm ρ₀ c (p.1 :: l.map Prod.fst) =
        p.1.xB rm ρ₀ c + chainX rm ρ₀ c (l.map Prod.fst) := by
      simp [chainX]
    rw [x]
    unfold Block.base
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    push_cast
    ring

/-- The decorations of a block with total size below `m`. -/
noncomputable def allowed (S : Finset (Finset (Cell 2))) (m : ℝ) :
    Finset (Finset (Finset (Cell 2))) :=
  S.powerset.filter fun D ↦ ∑ R ∈ D, (R.card : ℝ) < m

/-- The sum of the weights of a word over the allowed decorations. -/
noncomputable def wordSum (Q₀ : Finset (Site 2)) (H L M rm ρ₀ : ℕ) (β c : ℝ)
    (l : List (Block r N₀ s × Finset (Finset (Cell 2))))
    (m : Block r N₀ s × Finset (Finset (Cell 2)) → ℝ) : ℝ :=
  (l.map fun p ↦ ∑ D ∈ allowed p.2 (m p), p.1.wt D Q₀ H L M rm ρ₀ β c).prod

variable {T Y : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col}
  {l : List (Block r N₀ s × Finset (Finset (Cell 2)))}
  {m : Block r N₀ s × Finset (Finset (Cell 2)) → ℝ}

theorem wordSum_eq : wordSum Q₀ H L M rm ρ₀ β c l m =
    (l.map fun p ↦ p.1.base rm ρ₀ β c).prod *
      (l.map fun p ↦ ∑ D ∈ allowed p.2 (m p), ∏ R ∈ D, p.1.qR Q₀ H L M rm β c R).prod := by
  unfold wordSum
  rw [← List.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left fun p _ ↦ ?_)
  rw [mul_sum]
  exact sum_congr rfl fun D _ ↦ p.1.wt_eq_base D

section
variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
  (wide : 2 * rm + 8 ≤ r)
include room load big wide

/-- **The reference weight, from above.** -/
theorem wordSum_le (h : Front r N₀ s T Y σ a) (fine : ∀ p ∈ l, Fine p)
    (eb : ∀ p ∈ l, ∀ R ∈ p.2, Envs Q₀ H L M p.1.b R)
    (ea : ∀ R ∈ wordSet T Y l, Envs Q₀ H L M (chain T Y a (l.map Prod.fst)) R)
    (pos : ∀ p ∈ l, ∀ R ∈ p.2, 0 ≤ p.1.qR Q₀ H L M rm β c R) :
    wordSum Q₀ H L M rm ρ₀ β c l m ≤
      (l.map fun p ↦ p.1.base rm ρ₀ β c).prod *
        ∏ R ∈ wordSet T Y l, (1 + qF Q₀ H L M rm N₀ β c (chain T Y a (l.map Prod.fst)) R) := by
  rw [wordSum_eq, prod_wordSet room load big wide (1 + ·) l T Y σ a h fine eb ea]
  refine mul_le_mul_of_nonneg_left (List.prod_map_le_prod_map₀ _ _ (fun p hp ↦ ?_)
    fun p hp ↦ ?_) (List.prod_nonneg fun x hx ↦ ?_)
  · refine sum_nonneg fun D hD ↦ prod_nonneg fun R hR ↦ pos p hp R ?_
    exact mem_powerset.1 (mem_filter.1 hD).1 hR
  · rw [prod_one_add]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D hD _ ↦ ?_
    exact prod_nonneg fun R hR ↦ pos p hp R (mem_powerset.1 hD hR)
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact (Real.exp_pos _).le

/-- **The reference weight, from below.**  The loss is the sum over the blocks of the
probabilities that the decorations of a block are too large. -/
theorem le_wordSum (h : Front r N₀ s T Y σ a) (fine : ∀ p ∈ l, Fine p)
    (eb : ∀ p ∈ l, ∀ R ∈ p.2, Envs Q₀ H L M p.1.b R)
    (ea : ∀ R ∈ wordSet T Y l, Envs Q₀ H L M (chain T Y a (l.map Prod.fst)) R)
    (pos : ∀ p ∈ l, ∀ R ∈ p.2, 0 ≤ p.1.qR Q₀ H L M rm β c R) {t : ℝ} (ht : 0 ≤ t) :
    (1 - (l.map fun p ↦ Real.exp (∑ R ∈ p.2, p.1.qR Q₀ H L M rm β c R *
          (Real.exp (t * R.card) - 1) - t * m p)).sum) *
        ((l.map fun p ↦ p.1.base rm ρ₀ β c).prod *
          ∏ R ∈ wordSet T Y l, (1 + qF Q₀ H L M rm N₀ β c (chain T Y a (l.map Prod.fst)) R)) ≤
      wordSum Q₀ H L M rm ρ₀ β c l m := by
  rw [wordSum_eq, prod_wordSet room load big wide (1 + ·) l T Y σ a h fine eb ea, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (List.prod_nonneg fun x hx ↦ ?_)
  swap
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact (Real.exp_pos _).le
  refine le_prod_of_losses l _ _ _ (fun p _ ↦ (Real.exp_pos _).le) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_) fun p hp ↦ ?_
  · exact prod_nonneg fun R hR ↦ add_nonneg zero_le_one (pos p hp R hR)
  · refine sum_nonneg fun D hD ↦ prod_nonneg fun R hR ↦ pos p hp R ?_
    exact mem_powerset.1 (mem_filter.1 hD).1 hR
  · exact le_sum_small (pos p hp) (fun R _ ↦ Nat.cast_nonneg _) ht (m p)

end

end ColdIsing.Stepped
