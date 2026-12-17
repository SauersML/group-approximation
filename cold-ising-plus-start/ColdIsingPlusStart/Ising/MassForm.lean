/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Frame.Surface
public import ColdIsingPlusStart.Ising.InterfaceWeight

/-!
# The law of a flat interface in a long cylinder does not see the ends of the cylinder

The statement is `ColdIsing.Frame.MassForm`: in the cylinder over the base `Q` with the heights
from `-H` to `H - 1`, the probability of an interface is a constant times its `surfaceWeight`, up
to a factor between `exp (-exp (-β * H / 8))` and `exp (exp (-β * H / 8))`.  The weight leaves out
the clusters of contours with more than `H / 4` plaquettes.  All these clusters together have a
weight of at most a constant times `H ^ 2 * exp (-(β - 24 * (k + 1)) * H / 4)`, since the cylinder
has at most `2 * H ^ 2` sites.

* `mem_cylinder`, `escapes_cylinder`, `card_cylinder_le`: the sites of a cylinder; from each site
  outside a vertical line leads to infinity outside; the number of sites.
* `massForm`: the statement, for every base of dimension `k ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours Bubbles InterfaceWeight

variable {k : ℕ}

/-! ## 1. Cylinders -/

private theorem mem_cylinder {Q : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ cylinder Q p q ↔ (-(p : ℤ) ≤ x 0 ∧ x 0 < q) ∧ Fin.tail x ∈ Q := by
  unfold cylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨z, u⟩, hy, e⟩
    have h := Finset.mem_product.1 hy
    have h₀ : x 0 = z := by
      rw [← e]
      exact Fin.cons_zero (α := fun _ ↦ ℤ) z u
    have h₁ : Fin.tail x = u := by
      rw [← e]
      exact Fin.tail_cons (α := fun _ ↦ ℤ) z u
    rw [h₀, h₁]
    exact ⟨Finset.mem_Ico.1 h.1, h.2⟩
  · intro h
    exact ⟨(x 0, Fin.tail x), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h.1, h.2⟩,
      Fin.cons_self_tail x⟩

/-- A vertical shift does not change the place in the base. -/
private theorem tail_add_single (x : Site (k + 1)) (m : ℤ) :
    (Fin.tail (x + (Pi.single 0 m : Site (k + 1))) : Site k) = Fin.tail x :=
  funext fun i ↦ add_single_ne x (Fin.succ_ne_zero i) m

/-- **From each site outside a cylinder a vertical line leads to infinity outside**, and the flat
ground state does not change on it. -/
private theorem escapes_cylinder (Q : Finset (Site k)) (p q : ℕ) :
    Escapes (ground k) (cylinder Q p q) := by
  intro x hx
  refine ⟨0, ?_⟩
  rcases le_or_gt 0 (x 0) with h₀ | h₀
  · refine Or.inl fun n ↦ ⟨fun hmem ↦ hx ?_, ?_⟩
    · have h := mem_cylinder.1 hmem
      rw [add_single_same, tail_add_single] at h
      have h₁ := h.1.2
      exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, h.2⟩
    · have h₁ : ¬ x 0 + (n : ℤ) < 0 := by omega
      unfold ground
      rw [add_single_same, ite_eq_right h₁, ite_eq_right (not_lt.2 h₀)]
  · refine Or.inr fun n ↦ ⟨fun hmem ↦ hx ?_, ?_⟩
    · have h := mem_cylinder.1 hmem
      rw [add_single_same, tail_add_single] at h
      have h₁ := h.1.1
      exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, h.2⟩
    · have h₁ : x 0 + -(n : ℤ) < 0 := by omega
      unfold ground
      rw [add_single_same, ite_eq_left h₁, ite_eq_left h₀]

private theorem card_cylinder_le (Q : Finset (Site k)) (p q : ℕ) :
    (cylinder Q p q).card ≤ (p + q) * Q.card := by
  unfold cylinder
  refine Finset.card_image_le.trans (le_of_eq ?_)
  have h : ((q : ℤ) - -(p : ℤ)).toNat = p + q := by omega
  rw [Finset.card_product, Int.card_Ico, h]

private theorem card_base_le {L H M : ℕ} {Q : Finset (Site k)} (h : Sizes k L H M Q) :
    Q.card ≤ H := by
  refine (Finset.card_le_card h.base).trans (le_trans (le_of_eq ?_) h.long)
  have e : ((L : ℤ) + 1 - 1).toNat = L := by omega
  unfold cube
  rw [Fintype.card_piFinset_const, Int.card_Icc, e]

/-! ## 2. The large clusters are negligible -/

private theorem tail_small {D β H m : ℝ} (hD : 1 ≤ D) (hH : 1 ≤ H) (hβ : 312 * D ≤ β)
    (hm : H / 4 ≤ m) :
    4 * D * (2 * H * H) * Real.exp (-(β - 24 * D) * m) ≤ Real.exp (-(β * H / 8)) := by
  have h₁ : H * H ≤ 4 * Real.exp H := by
    have h := Real.add_one_le_exp (H / 2)
    have h' : H / 2 ≤ Real.exp (H / 2) := by linarith
    have h'' : H / 2 * (H / 2) ≤ Real.exp (H / 2) * Real.exp (H / 2) :=
      mul_le_mul h' h' (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, add_halves] at h''
    calc H * H = 4 * (H / 2 * (H / 2)) := by ring
      _ ≤ 4 * Real.exp H := mul_le_mul_of_nonneg_left h'' (by norm_num)
  have h₂ : 32 * D ≤ Real.exp (32 * D * H) := by
    have h := Real.add_one_le_exp (32 * D * H)
    have h' : 32 * D * 1 ≤ 32 * D * H := mul_le_mul_of_nonneg_left hH (by linarith)
    linarith
  have h₃ : Real.exp (-(β - 24 * D) * m) ≤ Real.exp (-(β - 24 * D) * (H / 4)) := by
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ β - 24 * D by linarith)
    linarith
  have h₄ : 4 * D * (2 * H * H) ≤ Real.exp (32 * D * H) * Real.exp H := by
    calc 4 * D * (2 * H * H) = 8 * D * (H * H) := by ring
      _ ≤ 8 * D * (4 * Real.exp H) := mul_le_mul_of_nonneg_left h₁ (by linarith)
      _ = 32 * D * Real.exp H := by ring
      _ ≤ Real.exp (32 * D * H) * Real.exp H := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  calc 4 * D * (2 * H * H) * Real.exp (-(β - 24 * D) * m)
      ≤ Real.exp (32 * D * H) * Real.exp H * Real.exp (-(β - 24 * D) * (H / 4)) :=
        mul_le_mul h₄ h₃ (Real.exp_pos _).le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = Real.exp (32 * D * H + H + -(β - 24 * D) * (H / 4)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(β * H / 8)) := by
        refine Real.exp_le_exp.2 ?_
        have h := mul_le_mul_of_nonneg_right (show 304 * D + 8 ≤ β by linarith)
          (show 0 ≤ H by linarith)
        linarith

/-! ## 3. The two laws agree -/

private theorem clusterSum_eq (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (U : Finset (Site (k + 1))) :
    clusterSum β Λ n U = nearSum β Λ n (bd (spins (ground k) U)) := by
  classical
  unfold clusterSum nearSum
  exact Finset.sum_congr (Finset.ext fun K ↦ by simp only [Finset.mem_filter]) fun _ _ ↦ rfl

private theorem surfaceWeight_eq (β : ℝ) (Q : Finset (Site k)) (H : ℕ)
    (U : Finset (Site (k + 1))) :
    surfaceWeight β Q H U = Real.exp (-(β * ((cost (ground k) (cylinder Q H H) U : ℝ) -
      cost (ground k) (cylinder Q H H) ∅) +
        nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground k) U)))) := by
  unfold surfaceWeight surfaceEnergy gain
  rw [clusterSum_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- **`MassForm` holds for every base of dimension `k ≥ 1`**: in the long cylinder the probability
of an interface is a constant times its `surfaceWeight`, up to a very small error.  The proof does
not use that the interface is near its level and has no bubbles. -/
theorem massForm (hk : 1 ≤ k) : MassForm k := by
  unfold MassForm
  refine ⟨312 * ((k + 1 : ℕ) : ℝ), fun β hβ L H M Q hs ↦ ?_⟩
  have hβ' : 312 * ((k + 1 : ℕ) : ℝ) ≤ β := hβ
  have hD : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.le_add_left 1 k)
  have hL : 0 < L := hs.side
  have hLk : 1 ≤ L ^ k := Nat.succ_le_of_lt (pow_pos hL k)
  have hH : 1 ≤ H := hLk.trans hs.long
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hcard : ((cylinder Q H H).card : ℝ) ≤ 2 * H * H := by
    have h₁ : (cylinder Q H H).card ≤ 2 * H * H := by
      refine (card_cylinder_le Q H H).trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_left _ (card_base_le hs)
    exact_mod_cast h₁
  have hm : (H : ℝ) / 4 ≤ ((H / 4 : ℕ) : ℝ) + 1 := by
    have h₁ : H ≤ 4 * (H / 4 + 1) := by omega
    have h₂ : (H : ℝ) ≤ 4 * (((H / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast h₁
    linarith
  refine ⟨scale β (ground k) (cylinder Q H H), scale_pos, fun U _ _ ↦ ?_⟩
  obtain ⟨t, ht, e⟩ := massOf_near (d := k + 1) (β := β) (by omega) (by linarith)
    (escapes_cylinder Q H H) U (H / 4)
  have ht' : |t| ≤ Real.exp (-(β * H / 8)) := by
    refine ht.trans (le_trans ?_ (tail_small hD hH' hβ' hm))
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hcard (by linarith)
  have h := abs_le.1 ht'
  rw [e, ← surfaceWeight_eq β Q H U]
  have h₀ : 0 ≤ scale β (ground k) (cylinder Q H H) * surfaceWeight β Q H U :=
    (mul_pos scale_pos (Real.exp_pos _)).le
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h.1) h₀,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h.2) h₀⟩

end ColdIsing.Frame
