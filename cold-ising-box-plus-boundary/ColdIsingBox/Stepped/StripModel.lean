/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Letters
public import ColdIsingBox.Stepped.WordModel

/-!
# A word model from strip sequences

What the geometry of the special group has to supply is stated here in terms of strip sequences:
a map `key` from strip sequences onto the classes and a density `rho`, such that the mass of a class
is at most `b` times the sum of `weight * rho` over a set of strip sequences in the class, each of
which is the sequence of a word.  The words are then those of the strip model
(`Words/Letters.lean`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset ColdIsing.Words

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {ι : Type*}

/-- **A word model from strip sequences.** -/
theorem exists_wordModel_of_strips (S : Strips τ) (hS : S.Good) (r l T : ℕ) (Y : ℤ) (l₁ : ℕ)
    (keys : Finset ι) (mass : ι → ℝ) (key : List (Bool ⊕ τ) → ι)
    (rho : List (Bool ⊕ τ) → ℝ) (b : ℝ) (b0 : 0 ≤ b) (X : Finset (List (Bool ⊕ τ)))
    (parse : ∀ x ∈ X, ∃ w : List (Bool ⊕ S.Letter r l), S.expand r l w = x)
    (dur : ∀ x ∈ X, x.length = T) (disp : ∀ x ∈ X, S.bdisp x = Y)
    (key_mem : ∀ w ∈ (S.kinds r l T Y l₁).full, key (S.expand r l w) ∈ keys)
    (rho0 : ∀ w ∈ (S.kinds r l T Y l₁).full, 0 ≤ rho (S.expand r l w))
    (mass_le : ∀ κ ∈ keys, mass κ ≤ b * ∑ x ∈ X, (if key x = κ then S.W x * rho x else 0))
    (good : (S.kinds r l T Y l₁).Good) :
    ∃ M : WordModel (S.kinds r l T Y l₁) keys mass,
      M.key = (fun w ↦ key (S.expand r l w)) ∧ M.rho = (fun w ↦ rho (S.expand r l w)) ∧
        M.b = b / S.lam r l ^ T := by
  set K := S.kinds r l T Y l₁ with hK
  have lam0 := (Strips.lam_spec hS r l).1
  have lamT : 0 < S.lam r l ^ T := pow_pos lam0 _
  refine ⟨⟨fun w ↦ key (S.expand r l w), fun w ↦ rho (S.expand r l w), b / S.lam r l ^ T,
    div_nonneg b0 lamT.le, key_mem, rho0, fun κ hκ ↦ (mass_le κ hκ).trans ?_⟩, rfl, rfl, rfl⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ lamT, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ b0
  -- the sequences of `X` are among those of the words
  set F := K.full.filter fun w ↦ S.expand r l w ∈ X with hF
  have img : F.image (S.expand r l) = X := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (mem_filter.1 hw).2
    · intro hx
      obtain ⟨w, e⟩ := parse x hx
      refine ⟨w, mem_filter.2 ⟨Kinds.mem_full good |>.2 ⟨?_, ?_⟩, e ▸ hx⟩, e⟩
      · rw [hK, Strips.wdur_kinds, e]
        exact dur x hx
      · rw [hK, Strips.wdisp_kinds, e]
        exact disp x hx
  have term : ∀ w ∈ K.full, 0 ≤
      (if key (S.expand r l w) = κ then K.wwt w * rho (S.expand r l w) else 0) := by
    intro w hw
    split_ifs
    · exact mul_nonneg (Kinds.wwt_nonneg good w) (rho0 w hw)
    · exact le_rfl
  have e : (∑ x ∈ X, if key x = κ then S.W x * rho x else 0) * S.lam r l ^ T =
      ∑ w ∈ F, (if key (S.expand r l w) = κ then K.wwt w * rho (S.expand r l w) else 0) := by
    rw [← img, sum_image fun _ _ _ _ h ↦ Strips.expand_inj hS h, sum_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    have d := dur _ (mem_filter.1 hw).2
    rw [ite_mul, zero_mul, hK, Strips.wwt_kinds hS, d]
    exact if_congr Iff.rfl (by ring) rfl
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w hw _ ↦ term w hw).trans
    (le_of_eq ?_)
  exact (sum_coe_sort K.full fun w ↦
    if key (S.expand r l w) = κ then K.wwt w * rho (S.expand r l w) else 0).symm

end ColdIsing.Stepped
